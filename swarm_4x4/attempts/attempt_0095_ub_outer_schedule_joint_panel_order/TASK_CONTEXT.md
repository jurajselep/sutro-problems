# Attempt 0095 — Lane `ub_outer_schedule` (`joint_panel_order`)

- **Created:** 2026-11-27T23:14:34Z
- **Base snapshot:** snap_0089_adeae94f_55cbaa4b
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0095_ub_outer_schedule_joint_panel_order`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0095_ub_outer_schedule_joint_panel_order/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0095_ub_outer_schedule_joint_panel_order/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0095_ub_outer_schedule_joint_panel_order/work`

## Assigned Single-Lever Task
Replace left-linear output reductions with alternative binary expression trees in a shared panel. Jointly schedule their additions using the number of live partial sums as a working signal, then score the complete placed program.

## Selected approach
Reduction-tree reassociation (`tree_reassociation`)

Selection reason — Attempt 88 used frontier_dp and ended REJECT_UNCHANGED. Switch to tree_reassociation, tried 0 times at ub_score 665 and 0 times across decided experiments.

## Shared Memory Files to Read First
1. `/home/mnau/Projects/sutro-problems/swarm_4x4/CONTRACT.md`
2. `/home/mnau/Projects/sutro-problems/swarm_4x4/BRIEF.md`
3. `/home/mnau/Projects/sutro-problems/swarm_4x4/GAPS.md`
4. `/home/mnau/Projects/sutro-problems/swarm_4x4/BETS.md`
5. `/home/mnau/Projects/sutro-problems/swarm_4x4/DEAD_ENDS.md`
6. `/home/mnau/Projects/sutro-problems/swarm_4x4/PRIOR_ART.md`

## Last 50 Attempts in Lane `ub_outer_schedule`
```text
2026-11-27T20:03:17Z | attempt=0040 | lane=ub_outer_schedule | slug=early_output | ctrl=667 | cand=667 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The best changed 0029 outer witness scores 667, down from 670 and tied with the frozen upper bound. It is saved at work/best_early_outer.ir. The candidate remai
2026-11-27T20:32:44Z | attempt=0050 | lane=ub_outer_schedule | slug=early_output | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to snap_0042_7bf91daf_4a5b4db6. Scoring skipped.
2026-11-27T22:21:32Z | attempt=0061 | lane=ub_outer_schedule | slug=joint_panel_order | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to snap_0051_ee3356cc_94a34d28. Scoring skipped.
2026-11-27T22:41:48Z | attempt=0071 | lane=ub_outer_schedule | slug=joint_panel_order | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-27T22:55:57Z | attempt=0079 | lane=ub_outer_schedule | slug=joint_panel_order | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-27T23:12:46Z | attempt=0088 | lane=ub_outer_schedule | slug=joint_panel_order | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [439, 665]. Latest KEEP was attempt 89 in lb_minimizers at frozen snapshot snap_0089_adeae94f_55cbaa4b.
Read the accepted contribution in attempts/attempt_0089_lb_minimizers_replay_joint_dependencies/REPORT.md.
Use 95 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0088, harness decision REJECT_UNCHANGED, report attempts/attempt_0088_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT Best changed IR is work/tier_best.ir at 665, tying the frozen upper bound. candidate/best_4x4.ir is byte-identical to the dispatch snapshot.
DID NOT WORK The physical DP completed 955 windows and capped 151, expanding 45,809,553 states. The first tier sweep completed 449 windows and capped 269, yielding 123 replayed ties. Four prior 665 anchors supplied 308 more replays at 665 across separate runs. Priced windows of widths 10–55 on the frozen trace also tied 665.
NEXT LEVER Use coupled overlapping windows around the two late B-stage boundaries, carrying through-value tier counts across the shared cut so one DP can evaluate storage changes at both boundaries.

Attempt 0079, harness decision REJECT_UNCHANGED, report attempts/attempt_0079_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT Best changed traces score 665, tied with the frozen incumbent. The candidate IR is byte-identical to snapshot snap_0070_adeae94f_684dbab9.
DID NOT WORK The Rust control screened 749,631 paired rotations. Twelve independently priced orders gave minimum LP bound 678. The first native stage trial generated invalid reassociations and canonical scoring rejected its first provisional witness. The corrected trial screened 1,162,473 proposals and reached exact 666 across at least 3,800 allocations or bounds.
NEXT LEVER Start from the early C[1,2] merge tie and give C[2,2] the same early reassociation while jointly choosing which two late B-stage reads use a delayed second A replica.

Attempt 0071, harness decision REJECT_UNCHANGED, report attempts/attempt_0071_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT Best changed trace scores 665, tied with the frozen incumbent. The submission IR is the frozen 665.
DID NOT WORK The three attempt-0054 Rust control passes screened 1,624,752 rotations each, independently checked 72 shortlist orders, and gave per-pass allocation LP minima of 671, 676 and 670. The broad sampler's 1,746 distinct shortlisted allocations reached 666.
NEXT LEVER Enumerate delayed second replicas jointly with two adjacent B-column staging orders, keeping alternate copy and arithmetic states when their costs tie.
