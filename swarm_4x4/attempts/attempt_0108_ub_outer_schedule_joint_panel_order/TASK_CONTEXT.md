# Attempt 0108 — Lane `ub_outer_schedule` (`joint_panel_order`)

- **Created:** 2026-11-27T23:30:22Z
- **Base snapshot:** snap_0090_adeae94f_df67752e
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0108_ub_outer_schedule_joint_panel_order`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0108_ub_outer_schedule_joint_panel_order/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0108_ub_outer_schedule_joint_panel_order/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0108_ub_outer_schedule_joint_panel_order/work`

## Assigned Single-Lever Task
Construct a mixed row-, column- or inner-index panel traversal that releases a heavily used input earlier than the incumbent. Keep one panel-boundary change per probe and exactly recolor or score the resulting full trace.

## Selected approach
Interchange contraction panels (`panel_interchange`)

Selection reason — Attempt 95 used tree_reassociation and ended REJECT_NO_GAIN. Switch to panel_interchange, tried 0 times at ub_score 665 and 0 times across decided experiments.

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
2026-11-27T23:27:38Z | attempt=0095 | lane=ub_outer_schedule | slug=joint_panel_order | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The changed candidate scores 665 locally, tying the dispatch control. It reassociates seven outputs, including balanced trees for C[0,0] and C[2,1].
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [440, 665]. Latest KEEP was attempt 90 in lb_minimizers at frozen snapshot snap_0090_adeae94f_df67752e.
Read the accepted contribution in attempts/attempt_0090_lb_minimizers_hall_joint_reserve/REPORT.md.
Use 108 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0095, harness decision REJECT_NO_GAIN, report attempts/attempt_0095_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT The changed candidate scores 665 locally, tying the dispatch control. It reassociates seven outputs, including balanced trees for C[0,0] and C[2,1].
DID NOT WORK The original sampler hit a read-before-definition error on a negative delay; the corrected sampler scored or bounded 5,848 traces with best 665. The CP-SAT cap of 664 was infeasible in four restricted panels and unresolved in two restricted and four unrestricted-tier panels. The global pair catalogue scored or bounded 3,034 traces without reaching 664. Across 428 balanced-tree traces the best was 665. The native anchor sweep completed 120,745,000 moves and replayed 72 ties at 665 and one trace at 666.
NEXT LEVER Keep the two balanced trees and jointly retime C[2,2] and C[1,2] across the two late B staging boundaries, with both outputs' tier occupancies carried across the shared cut.

Attempt 0088, harness decision REJECT_UNCHANGED, report attempts/attempt_0088_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT Best changed IR is work/tier_best.ir at 665, tying the frozen upper bound. candidate/best_4x4.ir is byte-identical to the dispatch snapshot.
DID NOT WORK The physical DP completed 955 windows and capped 151, expanding 45,809,553 states. The first tier sweep completed 449 windows and capped 269, yielding 123 replayed ties. Four prior 665 anchors supplied 308 more replays at 665 across separate runs. Priced windows of widths 10–55 on the frozen trace also tied 665.
NEXT LEVER Use coupled overlapping windows around the two late B-stage boundaries, carrying through-value tier counts across the shared cut so one DP can evaluate storage changes at both boundaries.

Attempt 0079, harness decision REJECT_UNCHANGED, report attempts/attempt_0079_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT Best changed traces score 665, tied with the frozen incumbent. The candidate IR is byte-identical to snapshot snap_0070_adeae94f_684dbab9.
DID NOT WORK The Rust control screened 749,631 paired rotations. Twelve independently priced orders gave minimum LP bound 678. The first native stage trial generated invalid reassociations and canonical scoring rejected its first provisional witness. The corrected trial screened 1,162,473 proposals and reached exact 666 across at least 3,800 allocations or bounds.
NEXT LEVER Start from the early C[1,2] merge tie and give C[2,2] the same early reassociation while jointly choosing which two late B-stage reads use a delayed second A replica.
