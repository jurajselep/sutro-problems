# Attempt 0088 — Lane `ub_outer_schedule` (`joint_panel_order`)

- **Created:** 2026-11-27T22:57:42Z
- **Base snapshot:** snap_0073_adeae94f_f19fb804
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0088_ub_outer_schedule_joint_panel_order`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0088_ub_outer_schedule_joint_panel_order/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0088_ub_outer_schedule_joint_panel_order/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0088_ub_outer_schedule_joint_panel_order/work`

## Assigned Single-Lever Task
Take an arithmetic window with a fixed boundary and enumerate dependency-ready operations by dynamic programming. Key states by the live frontier and keep undominated storage costs; replay promising orders as normal Sutro programs.

## Selected approach
Dynamic programming over ready operations (`frontier_dp`)

Selection reason — First registered approach for this lane. Attempt 79 has no registered method.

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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [438, 665]. Latest KEEP was attempt 73 in lb_operand_pairs at frozen snapshot snap_0073_adeae94f_f19fb804.
Read the accepted contribution in attempts/attempt_0073_lb_operand_pairs_four_cell_pairs/REPORT.md.
Use 88 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0079, harness decision REJECT_UNCHANGED, report attempts/attempt_0079_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT Best changed traces score 665, tied with the frozen incumbent. The candidate IR is byte-identical to snapshot snap_0070_adeae94f_684dbab9.
DID NOT WORK The Rust control screened 749,631 paired rotations. Twelve independently priced orders gave minimum LP bound 678. The first native stage trial generated invalid reassociations and canonical scoring rejected its first provisional witness. The corrected trial screened 1,162,473 proposals and reached exact 666 across at least 3,800 allocations or bounds.
NEXT LEVER Start from the early C[1,2] merge tie and give C[2,2] the same early reassociation while jointly choosing which two late B-stage reads use a delayed second A replica.

Attempt 0071, harness decision REJECT_UNCHANGED, report attempts/attempt_0071_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT Best changed trace scores 665, tied with the frozen incumbent. The submission IR is the frozen 665.
DID NOT WORK The three attempt-0054 Rust control passes screened 1,624,752 rotations each, independently checked 72 shortlist orders, and gave per-pass allocation LP minima of 671, 676 and 670. The broad sampler's 1,746 distinct shortlisted allocations reached 666.
NEXT LEVER Enumerate delayed second replicas jointly with two adjacent B-column staging orders, keeping alternate copy and arithmetic states when their costs tie.

Attempt 0061, harness decision REJECT_UNCHANGED, report attempts/attempt_0061_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT Best canonically verified changed score is 666, tied with the frozen incumbent. The clearest joint move is work/two_panel_exact.ir. The candidate remains identical to the frozen snapshot.
DID NOT WORK The Rust control shortlist bound was at least 675. Three Rust replays on changed 666 schedules priced 420 further orders, with minima 669, 671 and 668. The joint native runs evaluated 18,214,298 and 5,890,632 proposals. Their 471 and 501 fixed-trace allocation runs reached 666; exact rational duals excluded all ten initially unresolved allocations at 665. Eight variable-order CP-SAT probes returned UNKNOWN at 665, with a fixed-order positive control at 666. Seventy one-location migration LPs had a minimum of 666. The final-k scan screened 13,856 distinct traces and exactly allocated or bounded 1,460, reaching 666. The cross-panel and focused scans reached 666, as did composition with the final-k exchange. On the final-k tie, the fork-route scan screened 7,839 distinct traces, passed 235 to the exact allocator and had best cost 668.
NEXT LEVER Use the tied C[1,2]/C[3,2] topology as a new anchor and jointly enumerate the two late input replica routes against the same fixed prefix.
