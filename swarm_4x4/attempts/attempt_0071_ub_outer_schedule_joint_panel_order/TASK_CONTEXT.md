# Attempt 0071 — Lane `ub_outer_schedule` (`joint_panel_order`)

- **Created:** 2026-11-27T22:25:01Z
- **Base snapshot:** snap_0056_adeae94f_a2c20a9e
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0071_ub_outer_schedule_joint_panel_order`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0071_ub_outer_schedule_joint_panel_order/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0071_ub_outer_schedule_joint_panel_order/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0071_ub_outer_schedule_joint_panel_order/work`

## Assigned Single-Lever Task
Start from the frozen incumbent. Reorder the product and reduction instructions around two outputs whose live partials compete for cheap addresses. Use attempt 0054 as a Rust screening control, vary the arithmetic or copy topology as part of the move, then allocate promising traces exactly. Return any canonically scored improvement.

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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [436, 665]. Latest KEEP was attempt 56 in lb_operand_pairs at frozen snapshot snap_0056_adeae94f_a2c20a9e.
Read the accepted contribution in attempts/attempt_0056_lb_operand_pairs_four_cell_pairs/REPORT.md.
Use 71 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Start with the most recent actionable NEXT LEVER below that is still open at this snapshot. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0061, harness decision REJECT_UNCHANGED, report attempts/attempt_0061_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT Best canonically verified changed score is 666, tied with the frozen incumbent. The clearest joint move is work/two_panel_exact.ir. The candidate remains identical to the frozen snapshot.
DID NOT WORK The Rust control shortlist bound was at least 675. Three Rust replays on changed 666 schedules priced 420 further orders, with minima 669, 671 and 668. The joint native runs evaluated 18,214,298 and 5,890,632 proposals. Their 471 and 501 fixed-trace allocation runs reached 666; exact rational duals excluded all ten initially unresolved allocations at 665. Eight variable-order CP-SAT probes returned UNKNOWN at 665, with a fixed-order positive control at 666. Seventy one-location migration LPs had a minimum of 666. The final-k scan screened 13,856 distinct traces and exactly allocated or bounded 1,460, reaching 666. The cross-panel and focused scans reached 666, as did composition with the final-k exchange. On the final-k tie, the fork-route scan screened 7,839 distinct traces, passed 235 to the exact allocator and had best cost 668.
NEXT LEVER Use the tied C[1,2]/C[3,2] topology as a new anchor and jointly enumerate the two late input replica routes against the same fixed prefix.

Attempt 0050, harness decision REJECT_UNCHANGED, report attempts/attempt_0050_ub_outer_schedule_early_output/REPORT.md
RESULT Best verified score is 667, tied with the independent attempt 0040 control. The alternate certificate is work/verified_tie.ir. The submission candidate was left untouched.
DID NOT WORK Base-tier beams after instructions 98, 106 and 113 tied at 667. The beam after 97 scored 668. Initial earlier-cut and panel-constrained beams exhausted their retained states at their cutoffs. Staging-diversified beams after 81, 88 and 90 scored 682, 674 and 668 with the fixed prefix. The randomized joint trace searches after 81 and 97 tied 667 in 676 and 677 trials, respectively. The narrower search after 98 also reached 667. The last alternate-layout beam batch after 97 produced one 690 result and seven empty beams. Both exact joint models returned UNKNOWN at cap 666 after 115 seconds.
NEXT LEVER Search two overlapping late staging panels with original and copied operands both live, and retain distinct replica-use patterns before beam truncation.

Attempt 0040, harness decision REJECT_NO_GAIN, report attempts/attempt_0040_ub_outer_schedule_early_output/REPORT.md
RESULT The best changed 0029 outer witness scores 667, down from 670 and tied with the frozen upper bound. It is saved at work/best_early_outer.ir. The candidate remains the frozen 667.
DID NOT WORK The two final-add advances and the best of 652 first tail pulls scored 670. The 116 final-panel permutations had lower bounds of at least 671. The paired-pull scan of 2,602 traces had bounds of at least 670. Single-tree and subsequent single-tail variants reached 669. The initial block beam and grouped pulls reached 668. All five bounded CP-SAT probes returned UNKNOWN at cap 668. The corrected time-indexed MILP timed out on four windows at cap 667 without incumbents. The initial MILP gave an invalid apparent 663 because of a wrong occupancy sign and failed tier coloring. The DAG-state MILP found the 119–132 window infeasible at cap 667 with a required advance, and timed out on three other windows. Follow-up block, tail, tree, and recipe variants reached no score below 667.
NEXT LEVER Couple the C[2,2] and C[3,0] finalization tails with competing final-k product ordering in one restricted window.
