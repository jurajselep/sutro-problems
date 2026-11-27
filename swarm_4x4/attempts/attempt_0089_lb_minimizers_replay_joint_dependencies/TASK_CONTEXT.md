# Attempt 0089 — Lane `lb_minimizers` (`replay_joint_dependencies`)

- **Created:** 2026-11-27T22:59:44Z
- **Base snapshot:** snap_0073_adeae94f_f19fb804
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0089_lb_minimizers_replay_joint_dependencies`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0089_lb_minimizers_replay_joint_dependencies/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0089_lb_minimizers_replay_joint_dependencies/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0089_lb_minimizers_replay_joint_dependencies/work`

## Assigned Single-Lever Task
Rebuild the 439 combined proof with its matching source dependency from attempt 72 and evaluate the entire candidate from a clean Lean environment.

## Shared Memory Files to Read First
1. `/home/mnau/Projects/sutro-problems/swarm_4x4/CONTRACT.md`
2. `/home/mnau/Projects/sutro-problems/swarm_4x4/BRIEF.md`
3. `/home/mnau/Projects/sutro-problems/swarm_4x4/GAPS.md`
4. `/home/mnau/Projects/sutro-problems/swarm_4x4/BETS.md`
5. `/home/mnau/Projects/sutro-problems/swarm_4x4/DEAD_ENDS.md`
6. `/home/mnau/Projects/sutro-problems/swarm_4x4/PRIOR_ART.md`

## Last 50 Attempts in Lane `lb_minimizers`
```text
2026-11-27T20:04:57Z | attempt=0037 | lane=lb_minimizers | slug=extremal_counts | ctrl=428 | cand=426 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The candidate proves 426 for every valid program, up one from 425. The locked Lean gate reports lb=426, ub=667, gap=241 and axioms_ok=true.
2026-11-27T20:23:30Z | attempt=0045 | lane=lb_minimizers | slug=extremal_counts | ctrl=430 | cand=431 | eval=v1.0.0 | decision=KEEP | snapshot=snap_0045_ee3356cc_59334d2d | bounds=[431, 666] | note=The full Lean theorem raises the unconditional floor from 430 to 431. The original locked gate reports [431,667], gap 236, axioms_ok=true.
2026-11-27T22:21:32Z | attempt=0063 | lane=lb_minimizers | slug=extremal_counts | ctrl=436 | cand=434 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The complete Lean theorem raises the universal lower bound from 433 to 434. The private locked gate with the frozen 666 witness reports [434,666], gap 232, axio
2026-11-27T22:30:17Z | attempt=0070 | lane=lb_minimizers | slug=extremal_counts | ctrl=436 | cand=437 | eval=v1.0.0 | decision=KEEP | snapshot=snap_0070_adeae94f_684dbab9 | bounds=[437, 665] | note=The independent integer model raises the minimum from 436 to 437 when the frozen paired-cover constraints and the proved eight-read floor above address 25 are i
2026-11-27T22:43:32Z | attempt=0078 | lane=lb_minimizers | slug=extremal_counts | decision=REJECT_UNCHANGED | reason=Frozen lb proposal is byte-identical to current control. Scoring skipped.
2026-11-27T22:58:33Z | attempt=0080 | lane=lb_minimizers | slug=joint_reserve_cancellations | decision=REJECT_GATE | reason=d name:   i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲ warning: Matmul4x4/Proofs/CutwidthM1.lean:2112:12: `if_pos` has been deprecated: Use `ite_eq_left` instead  Hint: Replace the deprecated name:   i̵f̵_̵p̵o̵s̵i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲ warning: Matmul4x4/Proofs/CutwidthM1.lean:2113:12: `if_neg` has been deprecated: Use `ite_eq_right` instead  Hint: Replace the deprecated name:   i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲ Some required targets logged failures: - Matmul4x4.Proofs.ResidentCut  error: build failed
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [438, 665]. Latest KEEP was attempt 73 in lb_operand_pairs at frozen snapshot snap_0073_adeae94f_f19fb804.
Read the accepted contribution in attempts/attempt_0073_lb_operand_pairs_four_cell_pairs/REPORT.md.
Use 89 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0080, harness decision REJECT_GATE, report attempts/attempt_0080_lb_minimizers_joint_reserve_cancellations/REPORT.md
RESULT The complete private Lean theorem proves a uniform lower bound of 439. The combined integer projection has no rows at 438 and ten at 439.
DID NOT WORK Either source in isolation retained cap-438 rows. Extending the same coarse paired and combined covers to 16 and 25 cells retains all ten cap-439 tuples.
NEXT LEVER All ten tuples require R16=20 and R25=8 at once. Condition the extra read above 25 on its position relative to the last two unread inputs in the sixteen-cell cut. A joint R16+R25 floor of 29 would remove all ten.

Attempt 0078, harness decision REJECT_UNCHANGED, report attempts/attempt_0078_lb_minimizers_extremal_counts/REPORT.md
RESULT The combined integer model removes 8 of 43 frozen projections at cost 437 and retains 35. Its minimum remains 437.
DID NOT WORK The joint constraints still admit (c,N0,N1,N4,M4,Q4,T0,P,Q1,E4,R9,R16,R25)=(0,47,31,28,11,1,187,36,36,12,36,20,8). Its seventh-write suffix has one expensive quadratic read and zero resident cheap outputs. At the unread-input cut it has one unread input and prefix/suffix counts (15,5) above 16 and (6,2) above 25. Both arrival inequalities hold at equality (3*N4+M4=95 and 95+1=96). The first Z3 run hit a list/tuple TypeError while printing the witness; the corrected replay completed.
NEXT LEVER Tie the surviving singleton source and permanent expensive outputs to the two above-25 reads available after the unread-input cut in the displayed split.

Attempt 0070, harness decision KEEP, report attempts/attempt_0070_lb_minimizers_extremal_counts/REPORT.md
RESULT The independent integer model raises the minimum from 436 to 437 when the frozen paired-cover constraints and the proved eight-read floor above address 25 are imposed on the same trace. The complete locked Lean check verifies LB 437, UB 665, gap 228 and axioms_ok=true.
DID NOT WORK The legacy Rust cases frontend rejects --copy-charge. The two seventh-write cuts remove the same eight cap-436 rows and give no bound gain, so they were kept in the experiment only. The initial Lean overlay lacked LoomisWhitney.olean in its first package directory; the retry populates one complete private package from the frozen cache.
NEXT LEVER Couple the eighth read above address 25 with pre- and post-cut reads in the sixteen-cell arrival bound at cap 437.
