# Attempt 0105 — Lane `ub_outer_tempering` (`incumbent_tempering`)

- **Created:** 2026-11-27T23:30:22Z
- **Base snapshot:** snap_0090_adeae94f_df67752e
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0105_ub_outer_tempering_incumbent_tempering`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0105_ub_outer_tempering_incumbent_tempering/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0105_ub_outer_tempering_incumbent_tempering/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0105_ub_outer_tempering_incumbent_tempering/work`

## Assigned Single-Lever Task
Freeze the boundary values of one expensive arithmetic window and solve its dependency ordering and address coloring jointly by branch-and-bound or CP-SAT. Emit and canonically score any feasible program beating the incumbent.

## Selected approach
Exact large-neighborhood scheduling (`window_exact`)

Selection reason — Attempt 97 used neutral_bridge and ended REJECT_UNCHANGED. Switch to window_exact, tried 0 times at ub_score 665 and 0 times across decided experiments.

## Shared Memory Files to Read First
1. `/home/mnau/Projects/sutro-problems/swarm_4x4/CONTRACT.md`
2. `/home/mnau/Projects/sutro-problems/swarm_4x4/BRIEF.md`
3. `/home/mnau/Projects/sutro-problems/swarm_4x4/GAPS.md`
4. `/home/mnau/Projects/sutro-problems/swarm_4x4/BETS.md`
5. `/home/mnau/Projects/sutro-problems/swarm_4x4/DEAD_ENDS.md`
6. `/home/mnau/Projects/sutro-problems/swarm_4x4/PRIOR_ART.md`

## Last 50 Attempts in Lane `ub_outer_tempering`
```text
2026-11-27T20:20:55Z | attempt=0048 | lane=ub_outer_tempering | slug=outer_667_tempering | ctrl=667 | cand=666 | eval=v1.0.0 | decision=KEEP | snapshot=snap_0048_ee3356cc_4a5b4db6 | bounds=[430, 666] | note=Goal reached. candidate/best_4x4.ir scores 666 with 64 mul, 48 add, 24 copy and maximum address 44. SHA-256 ee3356ccb878f9005b17f5b3c8f11fb160abe9cf62f751fc2fa6
2026-11-27T22:21:32Z | attempt=0062 | lane=ub_outer_tempering | slug=incumbent_tempering | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, one unit below the frozen 666. Seed 6201 reached 665 at 26.1003 s.
2026-11-27T22:36:36Z | attempt=0065 | lane=ub_outer_tempering | slug=incumbent_tempering | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-27T22:55:57Z | attempt=0075 | lane=ub_outer_tempering | slug=incumbent_tempering | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-27T23:14:34Z | attempt=0084 | lane=ub_outer_tempering | slug=incumbent_tempering | ctrl=665 | cand=720 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Best checked one-tile proposal scores 720 versus incumbent 665, a net increase of 55 read-cost units. The first probe scored 744 (+79). Multiplications fell fro
2026-11-27T23:25:47Z | attempt=0097 | lane=ub_outer_tempering | slug=incumbent_tempering | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [440, 665]. Latest KEEP was attempt 90 in lb_minimizers at frozen snapshot snap_0090_adeae94f_df67752e.
Read the accepted contribution in attempts/attempt_0090_lb_minimizers_hall_joint_reserve/REPORT.md.
Use 105 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0097, harness decision REJECT_UNCHANGED, report attempts/attempt_0097_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best verified score 665. The neutral graph search found no cheaper exit. candidate/best_4x4.ir remains byte-identical to the frozen incumbent.
DID NOT WORK All four native searches tied 665. The short probe reached 18,612 orders through 293,508 legal proposals. The wider incumbent run reached 110,000 through 17,462,252. The alternate copy tie reached 420,000 through 7,014,043. The early-merge tie reached 115,084 through 3,506,850. The alternate roots shared zero orders in their saved graphs. Exact repricing excluded <=664 for 353 sampled boundary traces across 71 read-cost groups. Joint fixed-route suffix ordering and tier placement tied 665 on 160 distinct 15-slot cases and 90 distinct 20-slot cases, with no 20-slot state cap reached.
NEXT LEVER Keep a second realization of a neutral order when tier-one occupancy at a staging cut differs, then test compound exits from both realizations.

Attempt 0084, harness decision REJECT_NO_GAIN, report attempts/attempt_0084_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best checked one-tile proposal scores 720 versus incumbent 665, a net increase of 55 read-cost units. The first probe scored 744 (+79). Multiplications fell from 64 to 63.
DID NOT WORK Deadline placement scored 744. The static symmetry/shift sweep reached 740. Placement and alias annealing scored 737 and 735 for Winograd, and 757 and 751 for plain Strassen across the two tiles. Context CP-SAT reached 734 with bound 408. Output folding and local placement reached 736 and 728, both without a fold in the best trace. Native runs stayed at seeds 728/736/740/734 across 43,115,552 valid proposals. The copy sweep reached 727, bundle runs reached 725/734/735, and single-operation descent reached 720/725/733. A 114-trace alias sweep tied 720. Three pinned CP-SAT windows tied 720 with respective lower bounds 601/623/577. A 1,949-trace coupled relocation sweep tied 720. See work/*.log for variants and counts.
NEXT LEVER Search for a rank-seven tile whose intermediate output sums can share an existing accumulator at a live cut.

Attempt 0075, harness decision REJECT_UNCHANGED, report attempts/attempt_0075_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best verified score 665, tying the frozen program. No strict improvement emerged, so candidate/best_4x4.ir remains byte-identical to the frozen IR. Elapsed wall time from dispatch through reporting was 571.4 s.
DID NOT WORK Seeds 75, 7501, 7502, 7503, 7504, 7508 and 7509 all tied 665 across 983.178 summed run seconds, overlapping in wall time. They produced 79,502,475 valid proposals including 14,242,722 coupled proposals, and accepted 132,589 neutral coupled moves, 1,094,196 uphill moves and 680 exchanges. Per-seed wall times and exact read costs are in work/run_metrics.tsv. Direct read redirection gave minimum 667 over 460 changed traces. Three CP-SAT cutoff cases returned UNKNOWN. The fixed-slot alias MILP refuted 146 cutoffs and timed out on 15. Adding alternate copy slots refuted 78 cutoffs and timed out on 40. Neither route sweep produced a 664 witness.
NEXT LEVER Couple the two tier-one copy captures with a late read across the last B[3,0] stage, using the 226/265/123/51 tie as the next search seed.
