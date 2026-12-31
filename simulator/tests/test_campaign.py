#!/usr/bin/env python3
"""Runner durability/schema tests; fake results test orchestration, not mathematics."""
import fcntl
import importlib.util
import json
import os
from pathlib import Path
import signal
import sqlite3
import subprocess
import sys
import tempfile
import unittest

RUNNER = Path(__file__).resolve().parents[1] / "campaign.py"
module_spec = importlib.util.spec_from_file_location("campaign", RUNNER)
campaign = importlib.util.module_from_spec(module_spec)
module_spec.loader.exec_module(campaign)

FAKE = r'''
import json, sys, time
args = dict(zip(sys.argv[1::2], sys.argv[2::2]))
spec = {k[2:].replace('-', '_'): v for k,v in args.items()}
for k in ('n','seed','q','bits','u_mult','leaders'):
    spec[k] = int(spec[k])
graph = spec['graph']
if graph == 'timeout':
    time.sleep(5)
if graph == 'fail':
    print('deliberate invariant failure', file=sys.stderr)
    sys.exit(9)
if graph == 'malformed':
    print('{broken')
    sys.exit(0)
result = {'schema_version': 1, 'status': 'passed', 'checks_passed': True, 'spec': spec,
          'metrics': {'rounds': '123456789012345678901234567890', 'iterations': 1,
                      'initial_classes': 1, 'peak_classes': 2, 'final_classes': 2,
                      'rank': 1, 'max_num_bits': 4, 'max_den_bits': 4,
                      'elapsed_seconds': 0.01}}
if graph == 'falsecheck':
    result['checks_passed'] = False
if graph == 'mismatch':
    result['spec']['seed'] += 1
if graph == 'badmetric':
    result['metrics']['rank'] = True
print(json.dumps(result))
'''


class RunnerTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix="onebit-runner-test-")
        self.root = Path(self.tmp.name)
        self.source = self.root / "source"
        self.source.mkdir()
        self.fake = self.source / "fake_sim.py"
        self.fake.write_text("#!" + sys.executable + "\n" + FAKE)
        self.fake.chmod(0o755)
        self.directory = self.root / "campaign"

    def tearDown(self):
        self.tmp.cleanup()

    def call(self, *args, expected=0):
        result = subprocess.run([sys.executable, str(RUNNER), *map(str, args)],
                                text=True, capture_output=True, timeout=30)
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
        return result

    def plan(self, cases=8, graphs="pass", directory=None):
        self.call("plan", directory or self.directory, "--cases", cases,
                  "--sizes", "8", "--graphs", graphs, "--inputs", "balanced",
                  "--tasks", "frequency", "--bits", "16")

    def run_campaign(self, *extra, expected=0):
        return self.call("run", self.directory, "--executable", self.fake,
                         "--source-root", self.source, "--workers", "2",
                         "--memory-mb", "0", "--timeout", "1",
                         "--summary-interval", ".1", *extra, expected=expected)

    def rows(self):
        with sqlite3.connect(self.directory / "campaign.sqlite3") as db:
            db.row_factory = sqlite3.Row
            return [dict(row) for row in db.execute("SELECT * FROM cases ORDER BY ordinal")]

    def test_deterministic_manifest_and_unique_seeds(self):
        self.plan(100)
        second = self.root / "campaign2"
        self.plan(100, directory=second)
        first = (self.directory / "manifest.jsonl").read_text()
        self.assertEqual(first, (second / "manifest.jsonl").read_text())
        records = [json.loads(x) for x in first.splitlines()]
        self.assertEqual(len({x["case_id"] for x in records}), 100)
        self.assertEqual(len({x["spec"]["seed"] for x in records}), 100)

    def test_positive_universe_power_of_two_boundary(self):
        self.call("plan", self.directory, "--cases", "1", "--sizes", "8",
                  "--graphs", "pass", "--inputs", "distinct", "--tasks", "frequency", "--bits", "1")
        spec = json.loads(self.rows()[0]["spec"])
        self.assertEqual(spec["q"], 8)
        self.assertEqual(spec["bits"], 4)
        self.assertLessEqual(spec["q"], 2**spec["bits"] - 1)

    def test_bounded_partial_run_and_resume_preserve_passes(self):
        self.plan()
        self.run_campaign("--limit", "3")
        rows = self.rows()
        self.assertEqual(sum(r["status"] == "passed" for r in rows), 3, rows)
        self.assertEqual(sum(r["status"] == "queued" for r in rows), 5)
        self.run_campaign()
        self.assertTrue(all(r["status"] == "passed" and r["attempt"] == 1 for r in self.rows()))
        self.run_campaign()
        self.assertTrue(all(r["attempt"] == 1 for r in self.rows()))
        report = json.loads(self.call("status", self.directory).stdout)
        self.assertEqual(report["counts"]["passed"], 8)
        self.assertEqual(report["groups"][0]["max_rounds"], 123456789012345678901234567890)
        self.assertFalse(report["coordinator_alive"])

    def test_fail_timeout_and_malformed_never_pass(self):
        self.plan(7, "pass,fail,timeout,malformed,falsecheck,mismatch,badmetric")
        self.run_campaign()
        states = {json.loads(r["spec"])["graph"]: r["status"] for r in self.rows()}
        self.assertEqual(states["pass"], "passed")
        self.assertEqual(states["timeout"], "timeout")
        for name in ("fail", "malformed", "falsecheck", "mismatch", "badmetric"):
            self.assertEqual(states[name], "failed")
        for row in self.rows():
            result = json.loads((self.directory / row["result_path"]).read_text())
            self.assertEqual(result["spec"], json.loads(row["spec"]))
            self.assertTrue((self.directory / result["stderr_path"]).exists())
            self.assertTrue((self.directory / result["stdout_path"]).exists())

    def test_free_lease_and_proven_dead_process_recovery(self):
        self.plan(1)
        ident = self.rows()[0]["case_id"]
        (self.directory / "leases").mkdir()
        (self.directory / "leases" / (ident + ".json")).write_text(json.dumps(
            {"child": {"pid": 99999999, "identity": "gone"}, "worker": None}))
        with sqlite3.connect(self.directory / "campaign.sqlite3") as db:
            db.execute("UPDATE cases SET status='running',attempt=1")
        self.run_campaign()
        row = self.rows()[0]
        self.assertEqual((row["status"], row["attempt"]), ("passed", 2))

    def test_live_orphan_is_not_restarted(self):
        self.plan(1)
        ident = self.rows()[0]["case_id"]
        (self.directory / "leases").mkdir()
        lock = (self.directory / "leases" / (ident + ".lock")).open("a+")
        fcntl.flock(lock, fcntl.LOCK_EX)
        child = subprocess.Popen([sys.executable, "-c", "import time; time.sleep(20)"],
                                 pass_fds=(lock.fileno(),), start_new_session=True)
        lock.close()  # Only the orphan owns the inherited lock now.
        try:
            (self.directory / "leases" / (ident + ".json")).write_text(json.dumps(
                {"child": campaign.fingerprint(child.pid), "worker": None}))
            with sqlite3.connect(self.directory / "campaign.sqlite3") as db:
                db.execute("UPDATE cases SET status='running',attempt=1")
            response = self.run_campaign(expected=2)
            self.assertIn("still alive", response.stderr)
            self.assertIsNone(child.poll())
            self.assertEqual(self.rows()[0]["attempt"], 1)
        finally:
            os.killpg(child.pid, signal.SIGKILL)
            child.wait()
        self.run_campaign()
        self.assertEqual(self.rows()[0]["status"], "passed")

    def test_modified_manifest_is_rejected(self):
        self.plan(1)
        with (self.directory / "manifest.jsonl").open("a") as f:
            f.write("\n")
        result = self.run_campaign(expected=2)
        self.assertIn("Manifest changed", result.stderr)

    def test_modified_executable_is_rejected_on_resume(self):
        self.plan(1)
        self.run_campaign()
        with self.fake.open("a") as f:
            f.write("\n# Changed implementation\n")
        result = self.run_campaign(expected=2)
        self.assertIn("differs from this campaign", result.stderr)


if __name__ == "__main__":
    unittest.main(verbosity=2)
