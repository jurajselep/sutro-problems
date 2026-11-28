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
                          ("SNAPSHOTS_DIR", "snapshots"), ("LOCK_FILE", "gate.lock")):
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

    def exhaust_registered_methods(self, *, other_side_change=False):
        issued = []
        for i in range(len(self.cards[self.lane])):
            folder, meta = self.dispatch()
            issued.append(meta)
            self.decide(folder, meta)
            if other_side_change and i == 1:
                self.publish(self.lb, 664)
        self.assertEqual({m["approach_id"] for m in issued}, {c["id"] for c in self.cards[self.lane]})
        return [m["attempt_id"] for m in issued]

    def test_strict_loser_saves_rebuilds_but_ties_and_control_drift_are_checked(self):
        for side, proposed, controls, repeats, decision in (
            ("lb", 432, [433, 433], 1, "REJECT_NO_GAIN"),
            ("lb", 433, [433, 433], 2, "REJECT_NO_GAIN"),
            ("lb", 432, [433, 434], 1, "SUSPECT_CTRL_DRIFT"),
            ("ub", 666, [665, 665, 665], 1, "REJECT_NO_GAIN"),
            ("ub", 665, [665, 665, 665], 3, "REJECT_NO_GAIN"),
        ):
            with self.subTest(side=side, proposed=proposed, controls=controls):
                folder, _ = self.dispatch(side + "_probe", explicit=True)
                (folder / "REPORT.md").write_text("\n".join(harness.REQUIRED_REPORT_KEYS))
                target = "lean/Matmul4x4/LowerBound.lean" if side == "lb" else "best_4x4.ir"
                (folder / "candidate" / target).write_text("changed source")
                seen = []
                control = iter(controls)

                def evaluate(mode, ir, lean):
                    path = lean if side == "lb" else ir
                    frozen_control = path.is_relative_to(harness.SNAPSHOTS_DIR)
                    seen.append("control" if frozen_control else "candidate")
                    return {mode: {mode + "_score": next(control) if frozen_control else proposed},
                            "evaluator_version": "test"}

                with patch.object(harness, "run_eval", side_effect=evaluate):
                    harness.cmd_evaluate(Namespace(attempt_dir=folder))
                self.assertEqual(seen.count("control"), len(controls))
                self.assertEqual(seen.count("candidate"), repeats)
                self.assertIn("decision=" + decision, harness.ATTEMPTS_LOG.read_text().splitlines()[-1])

    def test_open_bet_across_opposite_side_change_and_failed_open(self):
        ids = self.exhaust_registered_methods(other_side_change=True)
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
        later, second = self.dispatch()
        self.assertTrue(second["approach_id"].startswith("open_"))
        self.assertNotEqual(meta["approach_id"], second["approach_id"])
        brief = (later / "TASK_CONTEXT.md").read_text()
        self.assertIn("Cut polynomial", brief)
        self.assertIn(f"next-{meta['attempt_id']}", brief)
        self.assertIn(f"approach={meta['approach_id']}", harness.ATTEMPTS_LOG.read_text())
        self.decide(later, second, "WORKER_FAILED")
        third = self.dispatch()[1]["approach_id"]
        self.assertTrue(third.startswith("open_"))
        self.assertNotIn(third, {meta["approach_id"], second["approach_id"]})

    def test_exhausted_integrator_alternates_open_work_and_new_peer_evidence(self):
        for _ in self.cards[self.integrator]:
            self.decide(*self.dispatch(self.integrator))
        first, meta = self.dispatch(self.integrator)
        self.assertTrue(meta["approach_id"].startswith("open_"))
        self.decide(first, meta)
        for name in ("First.lean", "Second.lean"):
            peer, detail = self.dispatch("lb_cheap_eviction", explicit=True)
            (peer / "candidate/lean/Matmul4x4/Proofs" / name).write_text("new result")
            self.decide(peer, detail, "REJECT_NO_GAIN")
            folder, assigned = self.dispatch(self.integrator)
            if name == "First.lean":
                self.assertEqual(assigned["approach_id"], "same_trace_join")
                self.assertEqual(assigned["approach_peer_ties"][0]["attempt_id"], detail["attempt_id"])
            else:
                self.assertTrue(assigned["approach_id"].startswith("open_"))
            self.decide(folder, assigned)
        self.assertEqual(self.dispatch(self.integrator)[1]["approach_peer_ties"][0]["attempt_id"], detail["attempt_id"])

    def test_accepted_open_followup_and_new_incumbent(self):
        self.exhaust_registered_methods()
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
        self.exhaust_registered_methods()  # One earlier failed method was on a different lower bound.
        self.assertTrue(self.dispatch()[1]["approach_id"].startswith("open_"))

    def test_explicit_jobs_and_legacy_rows(self):
        folder, meta = self.dispatch(explicit=True)
        self.assertEqual((meta["task"], meta["slug"]), ("One named theorem", "specific_probe"))
        self.assertNotIn("approach_id", meta)
        self.decide(folder, meta)
        self.exhaust_registered_methods()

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
        peer("Reserve.lean")
        folder, meta = self.dispatch(self.integrator)
        self.assertNotIn("approach_peer_ties", meta)
        self.assertNotEqual(meta["approach_id"], "same_trace_join")
        self.decide(folder, meta)
        folder, meta = self.dispatch(self.integrator)
        self.assertEqual([p["changed_files"] for p in meta["approach_peer_ties"]], [["Proofs/Reserve.lean"]])


if __name__ == "__main__":
    unittest.main()
