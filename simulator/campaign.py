#!/usr/bin/env python3
"""Durable, bounded parallel campaigns for the exact one-bit simulator.

Only the coordinator writes SQLite. Workers hold an inherited per-case lock
through the native child lifetime; resume cannot duplicate an orphaned child.
Python 3.10+, Unix (Linux and macOS), standard library only.
"""
from __future__ import annotations

import argparse
import concurrent.futures as futures
import datetime as dt
import fcntl
import hashlib
import json
import math
import multiprocessing
import os
from pathlib import Path
import platform
import random
import resource
import signal
import socket
import sqlite3
import subprocess
import sys
import time
import uuid

VERSION = 1
SPEC_FIELDS = ("n", "seed", "graph", "inputs", "q", "bits", "u_mult",
               "leaders", "mode", "audit", "task")
TERMINAL = ("passed", "failed", "timeout")
THREAD_ENV = ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
              "BLIS_NUM_THREADS", "NUMEXPR_NUM_THREADS", "VECLIB_MAXIMUM_THREADS")


def utc():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False)


def digest(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def atomic_json(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp." + str(os.getpid()))
    with temporary.open("w") as f:
        f.write(canonical(value) + "\n")
        f.flush()
        os.fsync(f.fileno())
    os.replace(temporary, path)
    directory = os.open(str(path.parent), os.O_RDONLY)
    try:
        os.fsync(directory)
    finally:
        os.close(directory)


def read_json(path, default=None):
    try:
        return json.loads(Path(path).read_text())
    except FileNotFoundError:
        return default


def fingerprint(pid):
    """An incarnation identifier, not merely a reusable numeric PID."""
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return None
    except PermissionError:
        return {"pid": pid, "identity": "unknown-permission"}
    proc = Path(f"/proc/{pid}/stat")
    if proc.exists():
        try:
            tail = proc.read_text().rsplit(")", 1)[1].split()
            if tail[0] == "Z":
                return None
            boot = Path("/proc/sys/kernel/random/boot_id").read_text().strip()
            return {"pid": pid, "identity": boot + ":" + tail[19]}
        except (OSError, IndexError):
            pass
    try:
        value = subprocess.check_output(
            ["ps", "-p", str(pid), "-o", "lstart=", "-o", "stat="], text=True
        ).strip()
        if not value or value.split()[-1].startswith("Z"):
            return None
        # The process status (running/sleeping) changes; only its start time is identity.
        return {"pid": pid, "identity": value.rsplit(None, 1)[0]}
    except (OSError, subprocess.CalledProcessError):
        return {"pid": pid, "identity": "unknown"}


def still_alive(identity):
    if not identity:
        return False
    current = fingerprint(identity["pid"])
    if current is None:
        return False
    if current["identity"].startswith("unknown"):
        return True  # An observation failure is never evidence of death.
    return current == identity


def host_info():
    info = {"hostname": socket.gethostname(), "platform": platform.platform(),
            "python": sys.version, "cpu_count": os.cpu_count()}
    if hasattr(os, "sched_getaffinity"):
        info["available_cpus"] = len(os.sched_getaffinity(0))
    else:
        info["available_cpus"] = os.cpu_count()
    try:
        info["physical_memory_bytes"] = os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES")
    except (ValueError, OSError):
        pass
    for name in ("memory.max", "cpu.max"):
        p = Path("/sys/fs/cgroup") / name
        if p.exists():
            info["cgroup_" + name.replace(".", "_")] = p.read_text().strip()
    return info


def connect(directory, readonly=False):
    path = Path(directory) / "campaign.sqlite3"
    if readonly:
        db = sqlite3.connect("file:" + str(path.resolve()) + "?mode=ro", uri=True, timeout=30)
    else:
        db = sqlite3.connect(path, timeout=30)
        db.execute("PRAGMA journal_mode=WAL")
        db.execute("PRAGMA synchronous=FULL")
        db.executescript("""
          CREATE TABLE IF NOT EXISTS cases (
            case_id TEXT PRIMARY KEY, ordinal INTEGER UNIQUE NOT NULL,
            spec TEXT NOT NULL, status TEXT NOT NULL DEFAULT 'queued',
            attempt INTEGER NOT NULL DEFAULT 0, run_id TEXT, started TEXT,
            ended TEXT, result_path TEXT, worker_pid INTEGER, child_pid INTEGER,
            elapsed REAL, error TEXT);
          CREATE TABLE IF NOT EXISTS metadata (key TEXT PRIMARY KEY, value TEXT NOT NULL);
          CREATE INDEX IF NOT EXISTS cases_status ON cases(status, ordinal);
        """)
    db.row_factory = sqlite3.Row
    return db


def metadata(db, key, value=None):
    if value is None:
        row = db.execute("SELECT value FROM metadata WHERE key=?", (key,)).fetchone()
        return json.loads(row[0]) if row else None
    db.execute("INSERT OR REPLACE INTO metadata(key,value) VALUES(?,?)", (key, canonical(value)))


def csv_values(text, converter=str):
    return [converter(x.strip()) for x in text.split(",") if x.strip()]


def valid_spec(spec):
    if set(spec) != set(SPEC_FIELDS):
        raise ValueError("Specification fields do not match runner schema")
    for key in ("n", "q", "bits", "u_mult", "leaders"):
        if type(spec[key]) is not int or spec[key] < 1:
            raise ValueError(key + " must be a positive integer")
    if type(spec["seed"]) is not int or not 0 <= spec["seed"] < 2**64:
        raise ValueError("seed must fit uint64")
    if spec["q"] > spec["n"] or spec["leaders"] > spec["n"]:
        raise ValueError("q and leaders must be at most n")
    for key in ("graph", "inputs"):
        if not isinstance(spec[key], str) or not spec[key] or spec[key].startswith("-"):
            raise ValueError("invalid " + key)
    if spec["mode"] not in ("macro", "literal") or spec["audit"] not in ("full", "light"):
        raise ValueError("invalid mode or audit")
    if spec["task"] not in ("frequency", "multiset", "counting"):
        raise ValueError("invalid task")


def case_id(spec):
    return hashlib.sha256(canonical(spec).encode()).hexdigest()[:24]


def plan(args):
    directory = Path(args.directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    if (directory / "manifest.jsonl").exists() or (directory / "campaign.sqlite3").exists():
        raise ValueError("Campaign already exists; choose a new directory (run resumes existing plans)")
    sizes = csv_values(args.sizes, int)
    graphs = csv_values(args.graphs)
    patterns = csv_values(args.inputs)
    tasks = csv_values(args.tasks)
    bit_widths = csv_values(args.bits, int)
    if not sizes or not graphs or not patterns or not tasks or not bit_widths or args.cases < 1:
        raise ValueError("Plan dimensions and --cases must be nonempty")
    if min(bit_widths) < 1:
        raise ValueError("Input bit widths must be positive")
    rng = random.Random(args.seed)
    # Balanced cycling over the size/graph/pattern/task Cartesian matrix.
    combinations = [(n, g, p, t) for n in sizes for g in graphs for p in patterns for t in tasks]
    rng.shuffle(combinations)
    rows = []
    for i in range(args.cases):
        n, graph, pattern, task = combinations[i % len(combinations)]
        diversity = (1, 2, min(8, n), min(32, n), max(1, n // 4), n)
        q = min(n, diversity[(i // len(combinations) + i) % len(diversity)])
        if pattern == "equal":
            q = 1
        elif pattern == "distinct":
            q = n
        elif pattern == "rare":
            q = min(2, n)
        bits = bit_widths[i % len(bit_widths)]
        bits = max(bits, q.bit_length())  # Positive universe is 1..2^bits-1.
        # Unique deterministic seeds, with no reliance on collision probability.
        seed = (args.seed + i * 0x9E3779B97F4A7C15) % 2**64
        spec = {"n": n, "seed": seed, "graph": graph, "inputs": pattern,
                "q": q, "bits": bits, "u_mult": (1, 1, 2)[i % 3],
                "leaders": (1, max(1, n // 7), n)[i % 3],
                "mode": args.mode, "audit": args.audit, "task": task}
        valid_spec(spec)
        rows.append((case_id(spec), i, canonical(spec)))
    manifest = directory / "manifest.jsonl"
    with manifest.open("x") as f:
        for ident, ordinal, spec in rows:
            f.write(canonical({"case_id": ident, "ordinal": ordinal, "spec": json.loads(spec)}) + "\n")
        f.flush()
        os.fsync(f.fileno())
    db = connect(directory)
    with db:
        db.executemany("INSERT INTO cases(case_id,ordinal,spec) VALUES(?,?,?)", rows)
        metadata(db, "plan", {"schema_version": VERSION, "created": utc(), "seed": args.seed,
                              "cases": args.cases, "manifest_sha256": digest(manifest),
                              "arguments": vars(args)})
    db.close()
    print(canonical({"directory": str(directory), "cases": len(rows), "manifest_sha256": digest(manifest)}))


def command(executable, spec):
    return [executable] + [part for key in SPEC_FIELDS for part in ("--" + key.replace("_", "-"), str(spec[key]))]


def validate_result(value, spec):
    """A zero exit code alone is insufficient: validate the core success contract."""
    if not isinstance(value, dict):
        raise ValueError("result must be a JSON object")
    if value.get("schema_version") != VERSION or type(value.get("schema_version")) is not int:
        raise ValueError("missing/unsupported result schema_version")
    if value.get("status") != "passed" or value.get("checks_passed") is not True:
        raise ValueError("simulator did not certify all requested checks")
    # Version 1 native output is flat; the nested form is also supported for
    # independent fixtures and callers that group specification and metrics.
    echo = value.get("spec", value)
    if not isinstance(echo, dict) or any(type(echo.get(k)) is not type(spec[k]) or echo.get(k) != spec[k] for k in SPEC_FIELDS):
        raise ValueError("result specification does not exactly match launched specification")
    metrics = value.get("metrics", value)
    if not isinstance(metrics, dict):
        raise ValueError("missing metrics object")
    rounds = metrics.get("rounds")
    if not ((type(rounds) is int and rounds >= 0) or
            (isinstance(rounds, str) and rounds.isascii() and rounds.isdecimal()
             and (rounds == "0" or not rounds.startswith("0")))):
        raise ValueError("rounds must be a nonnegative integer or canonical decimal string")
    integer_metrics = ("iterations", "initial_classes", "peak_classes", "final_classes", "rank", "max_num_bits", "max_den_bits")
    for key in integer_metrics:
        if type(metrics.get(key)) is not int or metrics[key] < 0:
            raise ValueError("invalid metric " + key)
    if not 1 <= metrics["initial_classes"] <= metrics["final_classes"] <= metrics["peak_classes"] <= spec["n"]:
        raise ValueError("inconsistent class metrics")
    if metrics["rank"] != metrics["final_classes"] - 1 or metrics["iterations"] != metrics["rank"]:
        raise ValueError("incorrect terminal rank or iteration count")
    runtime = metrics.get("elapsed_seconds")
    if type(runtime) not in (int, float) or not math.isfinite(runtime) or runtime < 0:
        raise ValueError("invalid elapsed_seconds")
    return value


def limited_read(path, limit=4 * 1024 * 1024):
    with Path(path).open("rb") as f:
        value = f.read(limit + 1)
    if len(value) > limit:
        raise ValueError("simulator output exceeds 4 MiB schema limit; full output preserved in log")
    return value.decode("utf-8")


def worker_init(memory_mb):
    for key in THREAD_ENV:
        os.environ[key] = "1"
    try:
        os.nice(10)
    except OSError:
        pass
    if memory_mb:
        limit = memory_mb * 1024 * 1024
        previous = resource.getrlimit(resource.RLIMIT_AS)
        hard = previous[1] if previous[1] != resource.RLIM_INFINITY else limit
        resource.setrlimit(resource.RLIMIT_AS, (min(limit, hard), hard))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    signal.signal(signal.SIGINT, signal.SIG_IGN)


def execute_case(job):
    directory = Path(job["directory"])
    ident, attempt, spec = job["case_id"], job["attempt"], job["spec"]
    lock = (directory / "leases" / (ident + ".lock")).open("a+")
    proc = None
    try:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            return {"case_id": ident, "deferred": "another live process owns the case lease"}
        if read_json(directory / "active-run.json", {}).get("run_id") != job["run_id"]:
            return {"case_id": ident, "deferred": "superseded coordinator; no simulator launched"}
        started = utc()
        start = time.monotonic()
        prefix = directory / "logs" / (ident + "." + str(attempt))
        stdout_path, stderr_path = Path(str(prefix) + ".stdout"), Path(str(prefix) + ".stderr")
        progress_path = Path(str(prefix) + ".progress.json")
        launch = {"case_id": ident, "run_id": job["run_id"], "attempt": attempt,
                  "worker": fingerprint(os.getpid()), "child": None, "started": started,
                  "command": command(job["executable"], spec) + ["--progress", str(progress_path)],
                  "progress_path": str(progress_path.relative_to(directory)), "spec": spec}
        launch_path = directory / "leases" / (ident + ".json")
        atomic_json(launch_path, launch)
        status, error, value, returncode = "failed", None, None, None
        try:
            with stdout_path.open("wb") as stdout, stderr_path.open("wb") as stderr:
                # The child retains the case lease even if its worker/coordinator dies.
                proc = subprocess.Popen(launch["command"], stdout=stdout, stderr=stderr,
                                        start_new_session=True, pass_fds=(lock.fileno(),))
                launch["child"] = fingerprint(proc.pid)
                atomic_json(launch_path, launch)
                try:
                    returncode = proc.wait(timeout=job["timeout"])
                except subprocess.TimeoutExpired:
                    status, error = "timeout", "wall-clock timeout after " + str(job["timeout"]) + " seconds"
                    os.killpg(proc.pid, signal.SIGTERM)
                    try:
                        returncode = proc.wait(timeout=3)
                    except subprocess.TimeoutExpired:
                        os.killpg(proc.pid, signal.SIGKILL)
                        returncode = proc.wait()
            if status != "timeout":
                if returncode != 0:
                    error = "simulator exited with code " + str(returncode)
                else:
                    text = limited_read(stdout_path)
                    lines = [line for line in text.splitlines() if line.strip()]
                    if len(lines) != 1:
                        raise ValueError("expected exactly one JSON result line")
                    value = validate_result(json.loads(lines[0]), spec)
                    status = "passed"
        except Exception as exc:
            error = type(exc).__name__ + ": " + str(exc)
            if proc is not None and proc.poll() is None:
                os.killpg(proc.pid, signal.SIGKILL)
                returncode = proc.wait()
        result = {"schema_version": VERSION, "case_id": ident, "run_id": job["run_id"],
                  "attempt": attempt, "status": status, "spec": spec, "command": launch["command"],
                  "started": started, "ended": utc(), "elapsed_seconds": time.monotonic() - start,
                  "returncode": returncode, "error": error, "result": value,
                  "stdout_path": str(stdout_path.relative_to(directory)),
                  "stderr_path": str(stderr_path.relative_to(directory)),
                  "worker": launch["worker"], "child": launch["child"]}
        atomic_json(directory / "results" / (ident + ".json"), result)
        return result
    finally:
        lock.close()


def accept_result(db, directory, row, value):
    spec = json.loads(row["spec"])
    if not isinstance(value, dict) or value.get("case_id") != row["case_id"] or value.get("spec") != spec:
        raise ValueError("result identity mismatch for " + row["case_id"])
    if value.get("status") not in TERMINAL or value.get("attempt") != row["attempt"]:
        raise ValueError("invalid status/attempt for " + row["case_id"])
    if value["status"] == "passed":
        validate_result(value.get("result"), spec)
        if value.get("returncode") != 0:
            raise ValueError("passed result has nonzero exit code")
    elapsed = value.get("elapsed_seconds")
    if type(elapsed) not in (int, float) or not math.isfinite(elapsed) or elapsed < 0:
        raise ValueError("invalid measured runtime")
    db.execute("""UPDATE cases SET status=?,ended=?,elapsed=?,error=?,result_path=?,
               worker_pid=?,child_pid=? WHERE case_id=?""",
               (value["status"], value["ended"], elapsed, value.get("error"),
                "results/" + row["case_id"] + ".json", (value.get("worker") or {}).get("pid"),
                (value.get("child") or {}).get("pid"), row["case_id"]))


def lease_available(directory, ident):
    with (Path(directory) / "leases" / (ident + ".lock")).open("a+") as f:
        try:
            fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
            return True
        except BlockingIOError:
            return False


def recover(db, directory):
    active = []
    for row in db.execute("SELECT * FROM cases WHERE status='running'").fetchall():
        result_path = Path(directory) / "results" / (row["case_id"] + ".json")
        value = read_json(result_path)
        if value is not None and value.get("attempt") == row["attempt"]:
            accept_result(db, directory, row, value)
            continue
        launch = read_json(Path(directory) / "leases" / (row["case_id"] + ".json"), {})
        child_live = still_alive(launch.get("child"))
        worker_live = still_alive(launch.get("worker"))
        if not lease_available(directory, row["case_id"]) or child_live or worker_live:
            active.append({"case_id": row["case_id"], "worker": launch.get("worker"), "child": launch.get("child")})
        else:
            # The retired run ID prevents delayed old queue jobs from launching.
            db.execute("UPDATE cases SET status='queued',error=? WHERE case_id=?",
                       ("Recovered only after child/worker death and free execution lease", row["case_id"]))
    db.commit()
    return active


def percentile(values, fraction):
    return sorted(values)[max(0, math.ceil(len(values) * fraction) - 1)] if values else None


def summary(db, directory, persist=False):
    counts = {state: 0 for state in ("queued", "running", *TERMINAL)}
    counts.update({r["status"]: r["count"] for r in db.execute("SELECT status,count(*) AS count FROM cases GROUP BY status")})
    groups = {}
    for row in db.execute("SELECT spec,result_path,elapsed FROM cases WHERE status='passed'"):
        spec = json.loads(row["spec"])
        value = read_json(Path(directory) / row["result_path"])
        if value is None:
            raise ValueError("Missing result for a database pass")
        if value.get("status") != "passed" or value.get("spec") != spec:
            raise ValueError("Stored pass no longer matches its validated case")
        validate_result(value.get("result"), spec)
        metrics = value["result"].get("metrics", value["result"])
        key = (spec["n"], spec["graph"], spec["inputs"], spec["task"], spec["mode"], spec["audit"])
        group = groups.setdefault(key, {"count": 0, "runtimes": [], "sum_peak_classes": 0,
                                       "min_peak_classes": spec["n"], "max_peak_classes": 0,
                                       "max_rank": 0, "max_num_bits": 0, "max_den_bits": 0,
                                       "max_rounds": 0})
        group["count"] += 1
        group["runtimes"].append(row["elapsed"])
        group["sum_peak_classes"] += metrics["peak_classes"]
        group["min_peak_classes"] = min(group["min_peak_classes"], metrics["peak_classes"])
        for target, source in (("max_peak_classes", "peak_classes"), ("max_rank", "rank"),
                               ("max_num_bits", "max_num_bits"), ("max_den_bits", "max_den_bits"), ("max_rounds", "rounds")):
            group[target] = max(group[target], int(metrics[source]))
    grouped = []
    for key, group in sorted(groups.items()):
        times = group.pop("runtimes")
        group.update(dict(zip(("n", "graph", "inputs", "task", "mode", "audit"), key)))
        group["mean_peak_classes"] = group.pop("sum_peak_classes") / group["count"]
        group["runtime_seconds"] = {"total": sum(times), "mean": sum(times) / len(times),
                                    "p50": percentile(times, .5), "p95": percentile(times, .95), "max": max(times)}
        grouped.append(group)
    live = []
    for row in db.execute("SELECT case_id,started,run_id FROM cases WHERE status='running'"):
        launch = read_json(Path(directory) / "leases" / (row["case_id"] + ".json"), {})
        child_live = still_alive(launch.get("child"))
        item = {"case_id": row["case_id"], "started": row["started"], "worker": launch.get("worker"),
                "child": launch.get("child"), "worker_alive": still_alive(launch.get("worker")),
                "child_alive": child_live, "phase": "executing" if child_live else "waiting_or_finalizing"}
        if launch.get("progress_path"):
            item["progress"] = read_json(Path(directory) / launch["progress_path"])
        live.append(item)
    current = metadata(db, "current_run")
    value = {"schema_version": VERSION, "updated": utc(), "directory": str(directory),
             "counts": counts, "total": sum(counts.values()), "groups": grouped, "running": live,
             "current_run": current, "coordinator_alive": still_alive(current.get("coordinator")) if current else False,
             "plan": metadata(db, "plan")}
    if persist:
        atomic_json(Path(directory) / "summary.json", value)
    return value


def verify_plan(db, directory):
    plan_data = metadata(db, "plan")
    if digest(Path(directory) / "manifest.jsonl") != plan_data["manifest_sha256"]:
        raise ValueError("Manifest changed after planning")
    count = 0
    with (Path(directory) / "manifest.jsonl").open() as f:
        for line in f:
            item = json.loads(line)
            valid_spec(item["spec"])
            row = db.execute("SELECT ordinal,spec FROM cases WHERE case_id=?", (item["case_id"],)).fetchone()
            if row is None or row["ordinal"] != item["ordinal"] or json.loads(row["spec"]) != item["spec"] or case_id(item["spec"]) != item["case_id"]:
                raise ValueError("Manifest/database mismatch")
            count += 1
    if count != plan_data["cases"] or count != db.execute("SELECT count(*) FROM cases").fetchone()[0]:
        raise ValueError("Manifest count mismatch")


def run(args):
    directory = Path(args.directory).resolve()
    executable = Path(args.executable).resolve()
    if not executable.is_file() or not os.access(executable, os.X_OK):
        raise ValueError("--executable must name an existing executable file")
    if args.workers < 1 or args.timeout <= 0 or args.memory_mb < 0 or args.summary_interval <= 0:
        raise ValueError("invalid resource limits")
    if args.limit < 0:
        raise ValueError("--limit must be nonnegative")
    if args.memory_mb and sys.platform != "linux":
        raise ValueError("Finite RLIMIT_AS memory caps require Linux; use --memory-mb 0 for local macOS validation")
    for child in ("leases", "results", "logs", "runs"):
        (directory / child).mkdir(exist_ok=True)
    runner_lock = (directory / "coordinator.lock").open("a+")
    try:
        fcntl.flock(runner_lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        raise ValueError("Another coordinator holds this campaign; use status instead")
    db = connect(directory)
    verify_plan(db, directory)
    executable_hash = digest(executable)
    source_root = Path(args.source_root).resolve() if args.source_root else Path(__file__).resolve().parent
    hashes = {str(p.relative_to(source_root)): digest(p) for p in sorted(source_root.rglob("*"))
              if p.is_file() and p.suffix in (".cpp", ".cc", ".c", ".h", ".hpp", ".py") and ".git" not in p.parts}
    provenance = {"executable_sha256": executable_hash, "source_sha256": hashes,
                  "source_tree_sha256": hashlib.sha256(canonical(hashes).encode()).hexdigest()}
    previous = metadata(db, "provenance")
    if previous and previous != provenance:
        raise ValueError("Executable/source differs from this campaign; use a new campaign for a new implementation")
    run_id = uuid.uuid4().hex
    info = {"run_id": run_id, "started": utc(), "status": "running", "coordinator": fingerprint(os.getpid()),
            "workers": args.workers, "timeout_seconds": args.timeout, "memory_mb_per_worker": args.memory_mb,
            "executable": str(executable), "host": host_info(), "provenance": provenance,
            "runner_arguments": vars(args), "native_threads": 1, "nice_increment": 10}
    # Retire old pending queues before testing whether former executions are dead.
    atomic_json(directory / "active-run.json", {"run_id": run_id})
    active = recover(db, directory)
    if active:
        raise ValueError("Previous executions are still alive; they were not restarted: " + canonical(active))
    with db:
        metadata(db, "provenance", provenance)
        metadata(db, "current_run", info)
        if args.retry_failed:
            db.execute("UPDATE cases SET status='queued' WHERE status IN ('failed','timeout')")
    atomic_json(directory / "runs" / (run_id + ".json"), info)
    stop = [False]
    def request_stop(_signum, _frame):
        stop[0] = True
    old_handlers = {sig: signal.signal(sig, request_stop) for sig in (signal.SIGTERM, signal.SIGINT)}
    completed_since_start = 0
    last_summary = 0.0
    outstanding = {}
    try:
        with futures.ProcessPoolExecutor(max_workers=args.workers,
                                        mp_context=multiprocessing.get_context("spawn"),
                                        initializer=worker_init, initargs=(args.memory_mb,)) as pool:
            while True:
                available = 0 if stop[0] else 2 * args.workers - len(outstanding)
                if args.limit:
                    available = min(available, max(0, args.limit - completed_since_start - len(outstanding)))
                if available:
                    queued = db.execute("SELECT * FROM cases WHERE status='queued' ORDER BY ordinal LIMIT ?", (available,)).fetchall()
                    for row in queued:
                        attempt = row["attempt"] + 1
                        with db:
                            db.execute("UPDATE cases SET status='running',attempt=?,run_id=?,started=?,ended=NULL,error=NULL WHERE case_id=?",
                                       (attempt, run_id, utc(), row["case_id"]))
                        job = {"directory": str(directory), "case_id": row["case_id"], "attempt": attempt,
                               "spec": json.loads(row["spec"]), "run_id": run_id,
                               "executable": str(executable), "timeout": args.timeout}
                        outstanding[pool.submit(execute_case, job)] = row["case_id"]
                if time.monotonic() - last_summary >= args.summary_interval:
                    value = summary(db, directory, persist=True)
                    print(canonical({"updated": value["updated"], "counts": value["counts"], "run_id": run_id}), flush=True)
                    last_summary = time.monotonic()
                if not outstanding:
                    break
                done, _ = futures.wait(outstanding, timeout=min(2.0, args.summary_interval), return_when=futures.FIRST_COMPLETED)
                for future in done:
                    ident = outstanding.pop(future)
                    row = db.execute("SELECT * FROM cases WHERE case_id=?", (ident,)).fetchone()
                    value = future.result()
                    if "deferred" in value:
                        raise RuntimeError(value["deferred"] + " for " + ident)
                    with db:
                        accept_result(db, directory, row, value)
                    completed_since_start += 1
        info["status"] = "stopped" if stop[0] else "completed" if db.execute("SELECT count(*) FROM cases WHERE status IN ('queued','running')").fetchone()[0] == 0 else "limited"
    except BaseException as exc:
        info["status"] = "interrupted"
        info["error"] = type(exc).__name__ + ": " + str(exc)
        raise
    finally:
        info["ended"] = utc()
        with db:
            metadata(db, "current_run", info)
        atomic_json(directory / "runs" / (run_id + ".json"), info)
        final_report = summary(db, directory, persist=True)
        for sig, handler in old_handlers.items():
            signal.signal(sig, handler)
        db.close()
        runner_lock.close()
    print(canonical({"status": info["status"], "completed_this_run": completed_since_start,
                     "counts": final_report["counts"], "directory": str(directory)}))


def status(args):
    directory = Path(args.directory).resolve()
    db = connect(directory, readonly=True)
    value = summary(db, directory)
    db.close()
    if args.compact:
        value = {key: value[key] for key in ("updated", "counts", "total", "coordinator_alive", "current_run")}
    print(json.dumps(value, indent=2, sort_keys=True))


def parser():
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest="action", required=True)
    a = sub.add_parser("plan", help="create an immutable deterministic case manifest")
    a.add_argument("directory")
    a.add_argument("--cases", type=int, default=10000)
    a.add_argument("--seed", type=int, default=20261008)
    a.add_argument("--sizes", default="64,128,256,512,1024,2048")
    a.add_argument("--graphs", default="path,ring,star,complete,rotating_star,random_tree,random_sparse,barbell,adaptive_ring")
    a.add_argument("--inputs", default="equal,balanced,skewed,random,distinct")
    a.add_argument("--tasks", default="frequency,multiset,counting")
    a.add_argument("--bits", default="16,32,64")
    a.add_argument("--mode", choices=("macro", "literal"), default="macro")
    a.add_argument("--audit", choices=("full", "light"), default="full")
    a = sub.add_parser("run", help="run or safely resume a planned campaign")
    a.add_argument("directory")
    a.add_argument("--executable", required=True)
    a.add_argument("--workers", type=int, default=1)
    a.add_argument("--timeout", type=float, default=600)
    a.add_argument("--memory-mb", type=int, default=4096 if sys.platform == "linux" else 0,
                   help="Linux per-process address-space cap in MiB; 0 disables it (macOS default)")
    a.add_argument("--summary-interval", type=float, default=30)
    a.add_argument("--limit", type=int, default=0, help="maximum newly completed cases this invocation; 0 = all")
    a.add_argument("--source-root")
    a.add_argument("--retry-failed", action="store_true", help="explicitly retry failed/timed-out cases; passes are never rerun")
    a = sub.add_parser("status", help="inspect authoritative database and actual process identities")
    a.add_argument("directory")
    a.add_argument("--compact", action="store_true")
    return p


def main():
    args = parser().parse_args()
    try:
        {"plan": plan, "run": run, "status": status}[args.action](args)
    except (OSError, ValueError, RuntimeError, sqlite3.Error) as exc:
        print("campaign: " + str(exc), file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
