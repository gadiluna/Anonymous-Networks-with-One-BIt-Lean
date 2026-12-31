#!/usr/bin/env python3
"""Independent exact validation of the C++ simulator and its literal mode.

This verifier reconstructs the raw constraint system and recomputes RREF with
Python Fraction. It never imports or reuses the production elimination code.
Every selected case runs in both macro and literal communication modes; the
full mathematical traces and final outputs must agree. Finite tests are not
a substitute for the Lean proofs.
"""

from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time


GRAPHS = (
    "path", "ring", "star", "complete", "rotating_star", "random_tree",
    "random_sparse", "barbell", "adaptive_ring",
)
INPUTS = ("equal", "balanced", "skewed", "random", "distinct")


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def integer(value):
    require(type(value) in (int, str), f"nonexact integer field: {value!r}")
    if isinstance(value, str):
        require(value.strip() == value and value, "invalid integer string")
    return int(value)


def rational(value):
    require(type(value) in (int, str), f"nonexact rational field: {value!r}")
    return Fraction(value)


def rref(rows, columns):
    """Textbook fresh row elimination, independent of incremental production."""
    result = [list(map(Fraction, row)) for row in rows]
    require(all(len(row) == columns for row in result), "ragged raw matrix")
    pivots = []
    rank = 0
    for column in range(columns):
        source = next((i for i in range(rank, len(result))
                       if result[i][column]), None)
        if source is None:
            continue
        result[rank], result[source] = result[source], result[rank]
        divisor = result[rank][column]
        result[rank] = [value / divisor for value in result[rank]]
        for i in range(len(result)):
            if i != rank and result[i][column]:
                factor = result[i][column]
                result[i] = [a - factor * b
                             for a, b in zip(result[i], result[rank])]
        pivots.append(column)
        rank += 1
        if rank == len(result):
            break
    return result[:rank], pivots


def canonical_witness(rows, columns):
    reduced, pivots = rref(rows, columns)
    free = [i for i in range(columns) if i not in pivots]
    require(free, "kernel unexpectedly trivial")
    first = free[0]
    result = [Fraction(0)] * columns
    result[first] = Fraction(1)
    for row, pivot in zip(reduced, pivots):
        result[pivot] = -row[first]
    return result, pivots


def dv_blocks(values):
    values = set(values)
    require(values and min(values) > 0, "DistinctValues input must be positive")
    return (len(values) + 1) * (max(values).bit_length() + 1) + 1


def ceil_log2(value):
    require(value > 0, "ceil_log2 domain")
    return (value - 1).bit_length()


def checked_edges(step, n, graph=None):
    require("test_edges" in step,
            "trace must include test_edges for independent observation checks")
    edges = [tuple(map(integer, edge)) for edge in step["test_edges"]]
    require(all(len(edge) == 2 for edge in edges), "invalid edge arity")
    canonical = [tuple(sorted(edge)) for edge in edges]
    require(len(set(canonical)) == len(canonical), "duplicate undirected edge")
    adjacency = [set() for _ in range(n)]
    for u, v in canonical:
        require(0 <= u < n and 0 <= v < n and u != v, "invalid graph edge")
        adjacency[u].add(v)
        adjacency[v].add(u)
    reached = {0}
    stack = [0]
    while stack:
        v = stack.pop()
        for u in adjacency[v] - reached:
            reached.add(u)
            stack.append(u)
    require(len(reached) == n, "test graph is disconnected")
    degrees = [len(neighbors) for neighbors in adjacency]
    if graph in ("path", "star", "rotating_star", "random_tree"):
        require(len(edges) == n - 1, "tree-family edge count")
    if graph == "path":
        require(max(degrees) <= 2, "path-family degree bound")
    if graph in ("star", "rotating_star") and n > 2:
        require(sorted(degrees) == [1] * (n-1) + [n-1], "star-family degrees")
    if graph in ("ring", "adaptive_ring"):
        require(degrees == [min(n-1, 2)] * n, "ring-family degrees")
    if graph == "complete":
        require(len(edges) == n * (n-1) // 2, "complete graph edge count")
    return canonical, adjacency


def final_field(trace, name):
    """Accept documented flat fields or an explicitly grouped final object."""
    for candidate in ("final_" + name, name):
        if candidate in trace:
            return trace[candidate]
    if isinstance(trace.get("final"), dict) and name in trace["final"]:
        return trace["final"][name]
    raise AssertionError(f"missing final trace field {name!r}")


def validate_trace(trace, spec, summary=None):
    require(trace.get("schema_version") == 1, "unsupported trace schema")
    original = list(map(integer, trace["original_inputs"]))
    encoded = list(map(integer, trace["encoded_inputs"]))
    flags = list(map(integer, trace["leaders"]))
    n = spec["n"]
    require(len(original) == len(encoded) == len(flags) == n, "population mismatch")
    require(all(value > 0 for value in original + encoded), "nonpositive input")
    require(all(flag in (0, 1) for flag in flags), "nonboolean leader flag")
    require(sum(flags) == spec["leaders"], "incorrect leader count")
    require(max(original).bit_length() <= spec["bits"], "input exceeds bit budget")
    task = spec["task"]
    if task == "counting":
        require(set(original) == {1}, "Counting must use synthetic input 1")
    else:
        expected_support = 1 if spec["inputs"] == "equal" else (
            n if spec["inputs"] == "distinct" else min(spec["q"], n))
        require(len(set(original)) == expected_support,
                f"requested {expected_support} input classes, got {len(set(original))}")
    expected_encoded = original if task == "frequency" else [
        2 * value + flag for value, flag in zip(original, flags)]
    require(encoded == expected_encoded, "task/parity encoding mismatch")
    upper = integer(trace["U"])
    require(upper == n * spec["u_mult"] and upper >= n, "upper bound mismatch")

    origins = sorted(set(encoded))
    inverse = {value: i for i, value in enumerate(origins)}
    labels = [inverse[value] for value in encoded]
    rows = []
    blocks = dv_blocks(encoded)
    distinct_calls = 1
    clock = (upper - 1) * blocks
    normalized_steps = []
    initial_classes = len(origins)
    for iteration, step in enumerate(trace["steps"]):
        prefix = f"iteration {iteration}: "
        m = len(origins)
        require(len(rows) < m - 1, prefix + "step after local halt")
        require(list(map(integer, step["labels_before"])) == labels,
                prefix + "old labels")
        require(integer(step["clock_before"]) == clock, prefix + "start clock")
        witness, pivots = canonical_witness(rows, m)
        require(len(pivots) == len(rows), prefix + "old rows dependent")
        require(list(map(rational, step["witness"])) == witness,
                prefix + "incorrect canonical least-free witness")
        selected = [i for i, value in enumerate(witness) if value > 0]
        require(list(map(integer, step["selected"])) == selected,
                prefix + "incorrect positive sign set")
        require(0 < len(selected) < m, prefix + "improper progress set")
        side = [label in selected for label in labels]
        edges, adjacency = checked_edges(step, n, spec.get("graph"))
        observed = [sum(side[v] != side[u] for u in adjacency[v])
                    for v in range(n)]
        require(list(map(integer, step["h"])) == observed,
                prefix + "opposite counts disagree with actual graph")
        require(sum(observed[v] for v in range(n) if side[v]) ==
                sum(observed[v] for v in range(n) if not side[v]),
                prefix + "cut balance")
        require(any(observed), prefix + "nontrivial cut has no edge")

        parent = list(range(m))
        counts = []
        mapping = {}
        for old in range(m):
            possibilities = sorted({observed[v] for v in range(n)
                                    if labels[v] == old})
            require(possibilities, prefix + "empty old class")
            counts.append(possibilities[0])
            mapping[old, possibilities[0]] = old
        for old in range(m):
            possibilities = sorted({observed[v] for v in range(n)
                                    if labels[v] == old})
            for count in possibilities[1:]:
                mapping[old, count] = len(parent)
                parent.append(old)
                counts.append(count)
        refined = [mapping[label, observed[v]] for v, label in enumerate(labels)]
        require(list(map(integer, step["parent"])) == parent,
                prefix + "parent order/retained labels")
        require(list(map(integer, step["labels_after"])) == refined,
                prefix + "refinement labels")
        new_row = [count if parent[j] in selected else -count
                   for j, count in enumerate(counts)]
        require(list(map(integer, step["row"])) == new_row, prefix + "signed row")
        clock += 1
        for old in range(m):
            call = [observed[v] + 2 if labels[v] == old else 1 for v in range(n)]
            call_blocks = dv_blocks(call)
            clock += (upper - 1) * call_blocks
            blocks += call_blocks
            distinct_calls += 1
        require(integer(step["clock_after"]) == clock, prefix + "end clock")
        rows = [[row[p] for p in parent] for row in rows] + [new_row]
        origins = [origins[p] for p in parent]
        labels = refined
        sizes = [labels.count(j) for j in range(len(parent))]
        require(min(sizes) > 0 and sum(sizes) == n, prefix + "compact masses")
        require(all(origins[labels[v]] == encoded[v] for v in range(n)),
                prefix + "origin preservation")
        require(all(sum(a * b for a, b in zip(row, sizes)) == 0 for row in rows),
                prefix + "raw constraints violate true masses")
        require(len(rref(rows, len(parent))[1]) == len(rows), prefix + "no rank gain")
        require(len(parent) <= n and len(rows) <= n - 1, prefix + "population bound")
        normalized_steps.append({
            "clock_before": integer(step["clock_before"]), "clock_after": clock,
            "labels_before": list(map(integer, step["labels_before"])),
            "labels_after": labels[:], "selected": selected, "witness": witness,
            "h": observed, "parent": parent, "row": new_row,
            "test_edges": sorted(edges),
        })

    m = len(origins)
    require(len(rows) == m - 1, "premature final halt")
    require(len(trace["steps"]) <= n - 1, "too many constraint rounds")
    require(m - initial_classes <= n - initial_classes, "too many fresh labels")
    require(list(map(integer, final_field(trace, "labels"))) == labels, "final labels")
    require(list(map(integer, final_field(trace, "origins"))) == origins, "final origins")
    witness, pivots = canonical_witness(rows, m)
    require(len(pivots) == m - 1 and sum(witness) != 0, "final unique normalizer")
    solution = [value / sum(witness) for value in witness]
    require(list(map(rational, final_field(trace, "solution"))) == solution,
            "final exact normalized solution")
    require(solution == [Fraction(labels.count(j), n) for j in range(m)],
            "solution differs from true class frequencies")
    expected_frequency = {value: Fraction(count, n)
                          for value, count in Counter(encoded).items()}
    frequency = {integer(key): rational(value)
                 for key, value in final_field(trace, "frequency").items()}
    require(frequency == expected_frequency, "final encoded-frequency map")
    aggregated = {value: sum(solution[j] for j, origin in enumerate(origins)
                             if origin == value) for value in set(encoded)}
    require(frequency == aggregated, "frequency aggregation")
    if "final_clock" in trace:
        require(integer(trace["final_clock"]) == clock, "final clock")
    if summary is not None and "rounds" in summary:
        require(integer(summary["rounds"]) == clock, "reported rounds")
    finite_bound = (5 * upper * n * ceil_log2(max(encoded) + 1)
                    + 11 * upper * n * (n - 1) * ceil_log2(n + 2))
    require(clock <= finite_bound, "proved finite round bound exceeded")
    multiset = None
    if task != "frequency":
        leader_frequency = sum(value for key, value in frequency.items() if key % 2)
        require(leader_frequency == Fraction(spec["leaders"], n), "leader frequency")
        population = Fraction(spec["leaders"], 1) / leader_frequency
        require(population == n, "decoded population")
        multiset = {value: population * (frequency.get(2 * value, 0)
                                        + frequency.get(2 * value + 1, 0))
                    for value in set(original)}
        require(multiset == dict(Counter(original)), "decoded multiset")
        if task == "counting":
            require(multiset == {1: n}, "Counting output")
    if summary is not None:
        require(summary.get("checks_passed") is True, "production invariant status")
        require(integer(summary["iterations"]) == len(rows), "reported iterations")
        require(integer(summary["rank"]) == m - 1, "reported final rank")
        require(integer(summary["initial_classes"]) == initial_classes,
                "reported initial classes")
        require(integer(summary["peak_classes"]) == m and
                integer(summary["final_classes"]) == m, "reported final/peak classes")
        require(integer(summary["flood_calls"]) == blocks, "reported Flood calls")
        require(integer(summary["distinct_calls"]) == distinct_calls,
                "reported DistinctValues calls")
        summary_frequency = {integer(key): rational(value)
                             for key, value in summary["frequency"].items()}
        require(summary_frequency == frequency, "reported actual frequency output")
        expected_explicit = clock if summary["mode"] == "literal" else len(rows)
        require(integer(summary["explicit_rounds"]) == expected_explicit,
                "reported explicitly simulated round count")
        if task != "frequency":
            require(rational(summary["population"]) == n, "reported actual population output")
            actual_multiset = {integer(key): rational(value)
                               for key, value in summary["multiplicities"].items()}
            require(actual_multiset == multiset, "reported actual multiplicity output")
    return {
        "original": original, "encoded": encoded, "leaders": flags,
        "U": upper, "steps": normalized_steps, "labels": labels,
        "origins": origins, "solution": solution, "frequency": frequency,
        "multiset": multiset, "rounds": clock,
    }


def cases():
    """Deterministic, nontrivial pair coverage with explicit edge cases."""
    result = []
    for g, graph in enumerate(GRAPHS):
        for i, inputs in enumerate(INPUTS):
            n = 4 + (g + 2 * i) % 9
            result.append(dict(name=f"{graph}-{inputs}", n=n, seed=1000 + 31*g + i,
                               graph=graph, inputs=inputs, q=min(n, 3 + i % 2),
                               bits=16, u_mult=1 + ((g+i) % 7 == 0),
                               leaders=1, task="frequency"))
        for task in ("multiset", "counting"):
            n = 4 + g % 6
            result.append(dict(name=f"{graph}-{task}", n=n, seed=4000+g,
                               graph=graph, inputs="skewed", q=3, bits=16,
                               u_mult=1, leaders=1 + g % n, task=task))
    for n, multiplier, task in ((1, 1, "frequency"), (1, 3, "frequency"),
                                (1, 1, "counting"), (1, 4, "counting"),
                                (2, 1, "multiset"), (2, 3, "counting")):
        result.append(dict(name=f"edge-n{n}-u{multiplier}-{task}", n=n,
                           seed=8000+n, graph="path", inputs="distinct", q=n,
                           bits=8, u_mult=multiplier, leaders=n, task=task))
    for bits in (1, 2, 3, 64, 65, 127):
        n = 4 if bits > 1 else 1
        result.append(dict(name=f"bit-width-{bits}", n=n, seed=9000+bits,
                           graph="random_tree", inputs="balanced", q=min(n, 2),
                           bits=bits, u_mult=1, leaders=1, task="frequency"))
    return result


def invoke(binary, spec, mode, directory, timeout):
    trace_path = directory / f"{spec['name']}-{mode}.json"
    command = [str(binary)]
    for key in ("n", "seed", "graph", "inputs", "q", "bits", "u_mult", "leaders", "task"):
        command.extend(["--" + key.replace("_", "-"), str(spec[key])])
    command.extend(["--mode", mode, "--audit", "full", "--trace", str(trace_path)])
    completed = subprocess.run(command, text=True, capture_output=True, timeout=timeout)
    (directory / f"{spec['name']}-{mode}.stdout").write_text(completed.stdout)
    (directory / f"{spec['name']}-{mode}.stderr").write_text(completed.stderr)
    require(completed.returncode == 0,
            f"{spec['name']} {mode}: exit {completed.returncode}: {completed.stderr[-2000:]}")
    summary = json.loads(completed.stdout)
    require(summary.get("status") in ("passed", "ok", "pass"),
            f"{spec['name']} {mode}: nonpassing result {summary!r}")
    trace = json.loads(trace_path.read_text())
    return validate_trace(trace, spec, summary)


def self_checks():
    require(dv_blocks([1]) == 5, "DV singleton block count")
    require(dv_blocks([3]) == 7, "DV bit-length block count")
    require(dv_blocks([1, 2, 3]) == 13, "DV support block count")
    require(ceil_log2(1) == 0 and ceil_log2(8) == 3 and ceil_log2(9) == 4,
            "ceil log powers of two")
    witness, pivots = canonical_witness([[1, -1, 0]], 3)
    require(witness == [1, 1, 0] and pivots == [0], "paper witness example")
    witness, pivots = canonical_witness([[0, 1, -2], [1, 0, -3]], 3)
    require(witness == [3, 2, 1] and pivots == [0, 1], "pivot reorder reference")
    fixture = {
        "schema_version": 1, "original_inputs": ["1", "2"],
        "encoded_inputs": ["1", "2"], "leaders": [1, 0], "U": 2,
        "steps": [{"clock_before": "10", "labels_before": [0, 1],
                   "selected": [0], "witness": ["1", "0"],
                   "h": [1, 1], "test_edges": [[0, 1]], "parent": [0, 1],
                   "labels_after": [0, 1], "row": [1, -1], "clock_after": "31"}],
        "final_labels": [0, 1], "final_origins": ["1", "2"],
        "final_solution": ["1/2", "1/2"], "final_clock": "31",
        "frequency": {"1": "1/2", "2": "1/2"},
    }
    spec = dict(n=2, bits=2, leaders=1, inputs="distinct", q=2,
                u_mult=1, task="frequency")
    require(validate_trace(fixture, spec)["rounds"] == 31, "known two-node trace")
    for field, corruption in (("witness", ["0", "1"]), ("h", [0, 1]),
                              ("clock_after", "30"), ("row", [-1, 1])):
        invalid = json.loads(json.dumps(fixture))
        invalid["steps"][0][field] = corruption
        try:
            validate_trace(invalid, spec)
        except AssertionError:
            continue
        raise AssertionError(f"verifier failed to reject corrupted {field}")


def rejection_checks(binary, directory, timeout):
    base = {"n": 4, "seed": 1, "graph": "path", "inputs": "balanced",
            "q": 2, "bits": 3, "u_mult": 1, "leaders": 1,
            "task": "frequency", "mode": "macro", "audit": "full"}
    invalid = (
        ("zero-population", {"n": 0}),
        ("zero-bits", {"bits": 0}),
        ("zero-support", {"q": 0}),
        ("support-exceeds-population", {"q": 5}),
        ("support-exceeds-positive-universe", {"bits": 1, "q": 2}),
        ("invalid-upper-bound", {"u_mult": 0}),
        ("too-many-leaders", {"leaders": 5}),
        ("counting-without-leaders", {"leaders": 0, "task": "counting"}),
        ("unknown-graph", {"graph": "not-a-graph"}),
        ("unknown-mode", {"mode": "not-a-mode"}),
    )
    passed = []
    for name, changes in invalid:
        options = dict(base, **changes)
        command = [str(binary)]
        for key, value in options.items():
            command.extend(["--" + key.replace("_", "-"), str(value)])
        completed = subprocess.run(command, text=True, capture_output=True, timeout=timeout)
        (directory / f"reject-{name}.stdout").write_text(completed.stdout)
        (directory / f"reject-{name}.stderr").write_text(completed.stderr)
        require(completed.returncode != 0, f"invalid case accepted: {name}")
        passed.append(name)
    return passed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True, type=Path)
    parser.add_argument("--output", type=Path,
                        help="write durable JSON verification report")
    parser.add_argument("--work-dir", type=Path,
                        help="keep all trace/stdout/stderr artifacts here")
    parser.add_argument("--limit", type=int, default=0,
                        help="run first K paired cases, 0 means full suite")
    parser.add_argument("--timeout", type=float, default=120,
                        help="per simulator process timeout in seconds")
    args = parser.parse_args()
    self_checks()
    binary = args.binary.resolve()
    require(binary.is_file(), f"simulator does not exist: {binary}")
    selected = cases()
    if args.limit:
        require(args.limit > 0, "limit must be nonnegative")
        selected = selected[:args.limit]
    if args.work_dir:
        directory = args.work_dir.resolve()
        directory.mkdir(parents=True, exist_ok=True)
    else:
        directory = Path(tempfile.mkdtemp(prefix="onebit-validation-"))
    start = time.monotonic()
    report = {
        "schema_version": 1, "status": "running",
        "independent_arithmetic": "Python fractions.Fraction with fresh RREF",
        "binary_sha256": hashlib.sha256(binary.read_bytes()).hexdigest(),
        "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "artifact_directory": str(directory), "planned_pairs": len(selected),
        "passed_pairs": 0, "passed_processes": 0, "results": [],
        "invalid_inputs_rejected": [],
    }
    try:
        for index, spec in enumerate(selected):
            macro = invoke(binary, spec, "macro", directory, args.timeout)
            literal = invoke(binary, spec, "literal", directory, args.timeout)
            require(macro == literal, f"{spec['name']}: macro/literal trace mismatch")
            report["passed_pairs"] += 1
            report["passed_processes"] += 2
            report["results"].append(dict(spec, status="passed", rounds=macro["rounds"],
                                          iterations=len(macro["steps"]),
                                          final_classes=len(macro["origins"])))
            print(f"[{index+1}/{len(selected)}] {spec['name']}: passed", file=sys.stderr)
        report["invalid_inputs_rejected"] = rejection_checks(binary, directory, args.timeout)
        report["status"] = "passed"
    except Exception as error:
        report["status"] = "failed"
        report["error"] = f"{type(error).__name__}: {error}"
    report["elapsed_seconds"] = round(time.monotonic() - start, 3)
    encoded = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(encoded)
    print(encoded, end="")
    return 0 if report["status"] == "passed" else 1


if __name__ == "__main__":
    raise SystemExit(main())
