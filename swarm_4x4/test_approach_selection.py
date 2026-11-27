"""Replay multi-wave research assignments against isolated snapshots and evaluator decisions."""
from argparse import Namespace
from contextlib import ExitStack
import json
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

import harness


class ApproachSelectionTest(unittest.TestCase):
    lane = "lb_operand_pairs"
    integrator = "lb_minimizers"

    def setUp(self):
        stack = ExitStack()
        self.addCleanup(stack.close)
        root = Path(stack.enter_context(tempfile.TemporaryDirectory()))
        shutil.copy(harness.SWARM_DIR / "approaches.json", root)
        for key, name in (("SWARM_DIR", "."), ("SNAPSHOTS_LOG", "snapshots.jsonl"),
                          ("ATTEMPTS_LOG", "attempts.log"), ("ATTEMPTS_DIR", "attempts"),
                          ("SNAPSHOTS_DIR", "snapshots")):
            stack.enter_context(patch.object(harness, key, root / name))
        stack.enter_context(patch.object(harness, "git_autocommit"))
        self.cards = json.loads((root / "approaches.json").read_text())
        self.publish(433, 665)

    def publish(self, lb, ub):
        self.lb = lb
        snapshot = dict(snapshot_id=f"s-{lb}-{ub}", lb_score=lb, ub_score=ub, attempt_id=0, lane=self.lane)
        tree = harness.SNAPSHOTS_DIR / snapshot["snapshot_id"]
        (tree / "lean/Matmul4x4/Proofs").mkdir(parents=True)
        (tree / "lean/Matmul4x4/LowerBound.lean").write_text("baseline")
        (tree / "best_4x4.ir").write_text("fixture")
        with harness.SNAPSHOTS_LOG.open("a") as stream:
            print(json.dumps(snapshot), file=stream)

    def dispatch(self, lane=None, *, explicit=False):
        args = Namespace(lane=lane or self.lane, slug="specific_probe", task="One named theorem")
        if not explicit:
            args.team_run, args.team_parallelism, args.role = "wave", 8, args.lane
        folder = harness.prepare_attempt(args)
        return folder, json.loads((folder / "meta.json").read_text())

    def decide(self, folder, meta, decision="REJECT_UNCHANGED", score=None):
        aid = meta["attempt_id"]
        (folder / "REPORT.md").write_text(f"RESULT result-{aid}\nDID NOT WORK tried-{aid}\nNEXT LEVER next-{aid}\n")
        score = self.lb if score is None else score
        harness.record_attempt(f"time | attempt={aid:04d} | lane={meta['lane']} | "
                               f"ctrl={score} | cand={score} | decision={decision}", folder)

    def four_methods(self, *, other_side_change=False):
        issued = []
        for i in range(4):
            folder, meta = self.dispatch()
            issued.append(meta)
            self.decide(folder, meta)
            if other_side_change and i == 1:
                self.publish(self.lb, 664)
        self.assertEqual({m["approach_id"] for m in issued}, {c["id"] for c in self.cards[self.lane]})
        return [m["attempt_id"] for m in issued]

    def test_open_bet_across_opposite_side_change_and_failed_open(self):
        ids = self.four_methods(other_side_change=True)
        folder, meta = self.dispatch()
        self.assertTrue(meta["approach_id"].startswith("open_"))
        brief = (folder / "TASK_CONTEXT.md").read_text()
        for aid in ids:
            for label in ("result", "tried", "next"):
                self.assertIn(f"{label}-{aid}", brief)
        claim = folder / "work/APPROACH.md"
        claim.write_text("TITLE Cut polynomial\nMECHANISM Test a cut factorization.\n")
        self.decide(folder, meta)
        claim.unlink()  # Only the persisted metadata and report are needed in future waves.
        self.four_methods()
        later, second = self.dispatch()
        self.assertTrue(second["approach_id"].startswith("open_"))
        self.assertNotEqual(meta["approach_id"], second["approach_id"])
        brief = (later / "TASK_CONTEXT.md").read_text()
        self.assertIn("Cut polynomial", brief)
        self.assertIn(f"next-{meta['attempt_id']}", brief)
        self.assertIn(f"approach={meta['approach_id']}", harness.ATTEMPTS_LOG.read_text())
        self.decide(later, second, "WORKER_FAILED")
        self.four_methods()  # A generic worker failure also spends this open slot.

    def test_accepted_open_followup_and_new_incumbent(self):
        self.four_methods()
        folder, meta = self.dispatch()
        (folder / "work/APPROACH.md").write_text("TITLE Flow cover\nMECHANISM Prove a cut deficit.\n")
        self.decide(folder, meta, "KEEP")
        self.publish(434, 665)
        followup, next_meta = self.dispatch()
        self.assertEqual(next_meta["approach_id"], meta["approach_id"])
        self.assertEqual(next_meta["approach_title"], "Flow cover")
        self.assertIn("Prove a cut deficit", (followup / "TASK_CONTEXT.md").read_text())
        self.decide(followup, next_meta)
        self.decide(*self.dispatch())
        self.publish(435, 665)
        self.four_methods()  # One earlier failed method was on a different lower bound.
        self.assertTrue(self.dispatch()[1]["approach_id"].startswith("open_"))

    def test_explicit_jobs_and_legacy_rows(self):
        folder, meta = self.dispatch(explicit=True)
        self.assertEqual((meta["task"], meta["slug"]), ("One named theorem", "specific_probe"))
        self.assertNotIn("approach_id", meta)
        self.decide(folder, meta)
        self.four_methods()

    def test_early_integration_consumes_only_unique_gate_scored_current_peer_sources(self):
        self.decide(*self.dispatch(self.integrator))

        def peer(source, verdict="REJECT_NO_GAIN", score=433):
            folder, meta = self.dispatch("lb_cheap_eviction", explicit=True)
            if source:
                (folder / "candidate/lean/Matmul4x4/Proofs" / source).write_text("peer lemma")
            self.decide(folder, meta, verdict, score)

        peer("Old.lean", score=432)
        peer("Unchecked.lean", "REJECT_GATE")
        peer(None)
        peer("Hall.lean")
        peer("Hall.lean")
        folder, meta = self.dispatch(self.integrator)
        self.assertEqual(meta["approach_id"], "same_trace_join")
        self.assertEqual([p["changed_files"] for p in meta["approach_peer_ties"]], [["Proofs/Hall.lean"]])
        self.assertIn("Hall.lean", (folder / "TASK_CONTEXT.md").read_text())
        self.decide(folder, meta)
        folder, meta = self.dispatch(self.integrator)
        self.assertNotIn("approach_peer_ties", meta)
        self.assertNotEqual(meta["approach_id"], "same_trace_join")
        self.decide(folder, meta)
        peer("Reserve.lean")
        folder, meta = self.dispatch(self.integrator)
        self.assertEqual([p["changed_files"] for p in meta["approach_peer_ties"]], [["Proofs/Reserve.lean"]])


if __name__ == "__main__":
    unittest.main()
