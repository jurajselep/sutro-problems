"""Exercise 24-hour handoffs with an isolated clock, ledger and service manager."""
import contextlib
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import campaign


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

    def test_standalone_integrator_is_not_a_team_child(self):
        meta = dict(campaign_id="same", lane="lb_minimizers", slug="joint_reserve_cancellations")
        self.assertFalse(campaign.belongs_to_dispatch(meta, "same", "team"))
        self.assertFalse(campaign.belongs_to_dispatch(meta, "same", "probe"))
        self.assertTrue(campaign.belongs_to_dispatch(dict(meta, team_run="wave"), "same", "team"))


if __name__ == "__main__":
    unittest.main()
