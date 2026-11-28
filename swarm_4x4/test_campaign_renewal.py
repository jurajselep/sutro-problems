"""Exercise 24-hour handoffs with an isolated clock, ledger and service manager."""
import contextlib
import io
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import campaign
from native_campaign_probe import choose_start, score_4x4, verification_backlog


class RenewalTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.state = self.root / "campaign.json"
        self.ledger = self.root / "snapshots.jsonl"
        self.tick = 100000
        self.service = "inactive"
        self.starts = []
        stack = contextlib.ExitStack()
        self.addCleanup(stack.close)
        stack.enter_context(contextlib.redirect_stdout(io.StringIO()))
        for obj, key, value in [
            (campaign, "STATE", self.state),
            (campaign, "now", lambda: self.tick),
            (campaign.harness, "SNAPSHOTS_LOG", self.ledger),
            (campaign.harness, "next_attempt_id", lambda: 1),
            (campaign.subprocess, "check_output", lambda *a, **kw: self.service),
            (campaign.subprocess, "run", self.launch),
        ]:
            stack.enter_context(patch.object(obj, key, value))
        self.certify(10, 15)

    def certify(self, lb, ub):
        with self.ledger.open("a") as out:
            print(json.dumps(dict(lb_score=lb, ub_score=ub, snapshot_id=f"s-{lb}-{ub}")), file=out)

    def launch(self, command, check):
        self.assertEqual(command, ["systemctl", "--user", "start", campaign.SERVICE])
        self.assertTrue(check)
        self.assertIn(self.service, {"inactive", "failed"})
        self.starts.append(json.loads(self.state.read_text())["id"])
        self.service = "active"

    def manifest(self):
        return json.loads((self.root / "series.json").read_text())

    def test_handoff_waits_for_drain_and_uses_latest_snapshot(self):
        campaign.renew()
        first = json.loads(self.state.read_text())
        self.tick = first["deadline_epoch"] + 1
        campaign.renew()
        self.assertEqual(self.manifest()["status"], "draining")
        self.certify(11, 14)
        campaign.run()
        campaign.renew()  # The process can still be exiting after its final state write.
        self.assertEqual(len(self.starts), 1)
        self.service = "inactive"
        campaign.renew()
        second = json.loads(self.state.read_text())
        self.assertEqual(second["baseline_lb"], 11)
        self.assertEqual(second["baseline_ub"], 14)
        self.assertEqual(second["deadline_epoch"] - self.tick, 24 * 3600)
        self.assertEqual(self.starts, [first["id"], second["id"]])
        campaign.renew()
        self.assertEqual(len(self.starts), 2)
        windows = self.manifest()["windows"]
        self.assertEqual([row["id"] for row in windows], self.starts)
        self.assertEqual(windows[0]["final"], {"lb": 11, "ub": 14, "snapshot": "s-11-14"})
        self.assertTrue((self.root / (first["id"] + ".json")).is_file())

    def test_recovery_preserves_window_and_equality_stops_renewal(self):
        campaign.renew()
        first = json.loads(self.state.read_text())
        self.tick += 3600
        self.service = "failed"
        campaign.renew()
        self.assertEqual(self.starts, [first["id"], first["id"]])
        self.assertEqual(json.loads(self.state.read_text())["deadline_epoch"], first["deadline_epoch"])
        self.certify(13, 13)
        campaign.run()
        self.service = "inactive"
        campaign.renew()
        campaign.start(24)
        self.assertEqual(len(self.starts), 2)
        self.assertEqual(self.manifest()["status"], "optimal")

    def test_initial_equal_bounds_never_launch(self):
        self.certify(12, 12)
        campaign.renew()
        self.assertEqual(self.starts, [])
        self.assertEqual(self.manifest()["status"], "optimal")

    def test_native_search_uses_the_verification_interval(self):
        state = dict(id="active", active_kind="team", active_first_id=10, status="running")
        folders = []
        for aid in range(10, 18):
            folder = self.root / f"attempt_{aid:04d}_lane_method"
            folder.mkdir()
            (folder / "meta.json").write_text(json.dumps(dict(attempt_id=aid, team_run="wave", campaign_id="active")))
            (folder / "REPORT.md").touch()
            folders.append(folder)
        pending = " | attempt=0010 | decision=REJECT_NO_GAIN |"
        self.assertTrue(verification_backlog(state, folders, pending))
        self.assertFalse(verification_backlog(dict(state, status="draining"), folders, pending))
        self.assertFalse(verification_backlog(state, folders[:-1], pending))
        (folders[-1] / "REPORT.md").unlink()
        self.assertFalse(verification_backlog(state, folders, pending))
        all_decided = "\n".join(f" | attempt={n:04d} | decision=REJECT_UNCHANGED |" for n in range(10,18))
        self.assertFalse(verification_backlog(state, folders, all_decided))

    def test_native_search_rotates_distinct_verified_ties_and_rechecks_the_file(self):
        control = campaign.SWARM / "snapshots/snap_0196_adeae94f_479ce782/best_4x4.ir"
        baseline = score_4x4(control.read_text())
        tie = control.read_text().replace("mul 40,1,3", "mul 40,3,1", 1).encode()
        self.assertNotEqual(tie, control.read_bytes())
        self.assertEqual(score_4x4(tie.decode()), baseline)
        ledger = self.root / "decisions.log"
        for aid, content in enumerate([tie, tie, b"invalid program"], start=1):
            folder = self.root / f"attempt_{aid:04d}_ub_probe_test/candidate"
            folder.mkdir(parents=True)
            (folder / "best_4x4.ir").write_bytes(content)
            with ledger.open("a") as out:
                print(f"time | attempt={aid:04d} | lane=ub_probe | slug=test | ctrl={baseline} | "
                      f"cand={baseline} | decision=REJECT_NO_GAIN", file=out)
        with patch.multiple(campaign.harness, ATTEMPTS_DIR=self.root, ATTEMPTS_LOG=ledger):
            self.assertEqual(choose_start(control, baseline)[0], tie)
            prior = self.root / "attempt_0004_ub_native_verification_search/work"
            prior.mkdir(parents=True)
            (prior / "start.ir").write_bytes(tie)
            self.assertEqual(choose_start(control, baseline)[0], control.read_bytes())

    def test_standalone_integrator_is_not_a_team_child(self):
        meta = dict(campaign_id="same", lane="lb_minimizers", slug="joint_reserve_cancellations")
        self.assertFalse(campaign.belongs_to_dispatch(meta, "same", "team"))
        self.assertFalse(campaign.belongs_to_dispatch(meta, "same", "probe"))
        self.assertTrue(campaign.belongs_to_dispatch(dict(meta, team_run="wave"), "same", "team"))

    def test_restart_recovers_team_reports_and_leaves_standalone_integrator_running(self):
        attempts = self.root / "attempts"
        attempts.mkdir()
        ledger = self.root / "attempts.log"
        ledger.touch()
        for number, team in ((1, True), (2, True), (3, False)):
            folder = attempts / f"attempt_{number:04}_lb_minimizers_probe"
            (folder / "work").mkdir(parents=True)
            meta = dict(campaign_id="day", attempt_id=number, lane="lb_minimizers", slug="probe")
            if team:
                meta["team_run"] = "wave"
            (folder / "meta.json").write_text(json.dumps(meta))
            if number != 2:
                (folder / "work/REPORT.md").write_text("recover this report")
        state = dict(id="day", active_kind="team", active_first_id=1, waves_started=1,
                     waves_completed=0, waves_failed=0)

        def record(line, _folder):
            with ledger.open("a") as out:
                print(line, file=out)

        def evaluate(args):
            self.assertEqual((args.attempt_dir / "REPORT.md").read_text(), "recover this report")
            record("UTC | attempt=0001 | decision=REJECT_NO_GAIN", args.attempt_dir)

        with patch.multiple(campaign.harness, ATTEMPTS_DIR=attempts, ATTEMPTS_LOG=ledger,
                            LOCK_FILE=self.root / "gate.lock", record_attempt=record, cmd_evaluate=evaluate):
            campaign.recover(state)
            results = campaign.decisions(1, "day")
        self.assertEqual(set(results), {1, 2})
        self.assertIn("decision=WORKER_FAILED", results[2])
        self.assertFalse((attempts / "attempt_0003_lb_minimizers_probe/REPORT.md").exists())
        self.assertIsNone(state["active_first_id"])


class ExperimentIsolationTest(unittest.TestCase):
    def test_worker_memory_kill_is_identified_and_scope_released(self):
        command = ["timeout", "10m", "worker"]
        completed = subprocess.CompletedProcess
        with patch.dict(os.environ, {"SUTRO_CAMPAIGN_STATE": "local.json", "INVOCATION_ID": "unit"}), \
             patch("harness.subprocess.run", side_effect=[
                 completed([], -9), completed([], 0, stdout="oom-kill\n"), completed([], 0)
             ]) as run:
            with self.assertRaisesRegex(campaign.harness.ExperimentMemoryLimit, "worker-42 exceeded its 5G"):
                campaign.harness.run_experiment("worker-42", "5G", command)
        scoped, inspect, cleanup = [call.args[0] for call in run.call_args_list]
        self.assertEqual(scoped[-len(command):], command)
        for setting in ("MemoryMax=5G", "OOMPolicy=kill", "BindsTo=sutro-4x4-campaign.service"):
            self.assertIn(setting, scoped)
        unit = next(arg.removeprefix("--unit=") for arg in scoped if arg.startswith("--unit="))
        self.assertIn(unit, inspect)
        self.assertEqual(cleanup, ["systemctl", "--user", "reset-failed", unit])

    def test_ordinary_solver_failure_keeps_its_diagnostic(self):
        failure = subprocess.CompletedProcess([], 1, stderr="failed lemma")
        gone = subprocess.CompletedProcess([], 1, stdout="")
        with patch.dict(os.environ, {"SUTRO_CAMPAIGN_STATE": "local.json", "INVOCATION_ID": "unit"}), \
             patch("harness.subprocess.run", side_effect=[failure, gone]):
            result = campaign.harness.run_experiment("evaluator", "11G", ["lake", "build"])
        self.assertIs(result, failure)


if __name__ == "__main__":
    unittest.main()
