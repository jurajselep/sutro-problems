# Attempt 0096 — Lane `lb_minimizers` (`extremal_counts`)

- **Created:** 2026-11-27T23:14:34Z
- **Base snapshot:** snap_0089_adeae94f_55cbaa4b
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0096_lb_minimizers_extremal_counts`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0096_lb_minimizers_extremal_counts/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0096_lb_minimizers_extremal_counts/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0096_lb_minimizers_extremal_counts/work`

## Assigned Single-Lever Task
Integrate complementary proved lemmas from different lower-bound lanes, including equally scored candidates. Use the peer reports and named source diffs in this brief. Compare both parents' complete Matmul4x4/Proofs source trees against their common frozen baseline. Check that the lemmas apply to the same program trace and variable definitions. Test the conjunction in the integer model, then replay the whole candidate in a clean private Lean build from source. Submit a strict gain to the independent harness.

## Selected approach
Integrate compatible proved lemmas (`same_trace_join`)

Selection reason — Peer proof sources independently tied the current lower bound 439. Compare their constraints against frozen incumbent snap_0089_adeae94f_55cbaa4b.

Attempt #82 • attempts/attempt_0082_lb_operand_pairs_four_cell_pairs/REPORT.md • base snap_0073_adeae94f_f19fb804 • changed sources LowerBound.lean, Proofs/CheapScan.lean

## Peer proof sources
Shared frozen base: snapshots/snap_0073_adeae94f_f19fb804/lean/Matmul4x4.
Attempt 0082 (lb_operand_pairs, REJECT_NO_GAIN, candidate 439). RESULT       Lean proves the unconditional lower bound 439, up from 438. The locked Lean gate on the candidate IR reports UB 665, gap 226 and axioms_ok=true.
Read attempts/attempt_0082_lb_operand_pairs_four_cell_pairs/REPORT.md. Source changes relative to the base: LowerBound.lean, Proofs/CheapScan.lean.
Attempt 0085 (lb_quadratic_lifetimes, REJECT_NO_GAIN, candidate 438). RESULT Lean proves that the dimension of the target output span modulo exact suffix products and free cut values lower-bounds expensive suffix quadratic instruction reads. The terminal cut restricts 13 of 14 cost-438 count rows, and all 14 survive. The unconditional bound remains 438.
Read attempts/attempt_0085_lb_quadratic_lifetimes_terminal_span/REPORT.md. Source changes relative to the base: LowerBound.lean, Proofs/FourUse.lean, Proofs/SuffixQuotient.lean.
Attempt 0081 (lb_cheap_eviction, REJECT_NO_GAIN, candidate 438). RESULT       Lean checks a nested-capacity inequality at one instruction boundary. The occupancy model retains all 14 cost-438 rows and the checked lower bound remains 438.
Read attempts/attempt_0081_lb_cheap_eviction_first_final_output/REPORT.md. Source changes relative to the base: LowerBound.lean, Proofs/NestedResidency.lean.
Attempt 0083 (lb_pair_incidence, REJECT_NO_GAIN, candidate 438). RESULT All 14 cost-438 scalar minima survive every nonnegative rational combination of the 15 binary character-rank inequalities. Both the projected minimum and the candidate bound are 438. A separate nonuniform GF(16) dual excludes P+D≤84 conditional on a positive inactive-loss certificate.
Read attempts/attempt_0083_lb_pair_incidence_shared_pair_masks/REPORT.md. Source changes relative to the base: Proofs/WeightedCharacterProjection.lean.

From swarm_4x4, `scripts/extremal-scan joint-reserve cases 439` prints complete 14-counter rows up to cost 439. Adjust the cap for the current frozen bound.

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
2026-11-27T23:02:23Z | attempt=0089 | lane=lb_minimizers | slug=replay_joint_dependencies | ctrl=438 | cand=439 | eval=v1.0.0 | decision=KEEP | snapshot=snap_0089_adeae94f_55cbaa4b | bounds=[439, 665] | note=Submitted the combined 439 lower-bound statement with its original residency dependency for a clean rebuild.
2026-11-27T23:07:23Z | attempt=0086 | lane=lb_minimizers | slug=extremal_counts | ctrl=439 | cand=439 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The rounded nine-cell budget excludes all 14 cap-438 assignments. Z3 finds minimum 439, and the candidate Lean theorem proves 439 from snapshot 73's 438.
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [439, 665]. Latest KEEP was attempt 89 in lb_minimizers at frozen snapshot snap_0089_adeae94f_55cbaa4b.
Read the accepted contribution in attempts/attempt_0089_lb_minimizers_replay_joint_dependencies/REPORT.md.
Use 96 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0086, harness decision REJECT_NO_GAIN, report attempts/attempt_0086_lb_minimizers_extremal_counts/REPORT.md
RESULT The rounded nine-cell budget excludes all 14 cap-438 assignments. Z3 finds minimum 439, and the candidate Lean theorem proves 439 from snapshot 73's 438.
DID NOT WORK Restoring the raw paired-four, combined-nine, and cheap-nine budgets individually and together kept all 14 cap-438 assignments. The first Lean cache overlay lacked LoomisWhitney.olean. Linking one complete local package fixed it. The same sparse search found no cut separating the sampled fractional equality assignment after the unrounded nine-cell budget, whose rational minimum is 438.
NEXT LEVER Retain the identity of the extra expensive read in the tight sixteen- and twenty-five-cell counts before projecting the shared arrival cut.

Attempt 0089, harness decision KEEP, report attempts/attempt_0089_lb_minimizers_replay_joint_dependencies/REPORT.md
RESULT Submitted the combined 439 lower-bound statement with its original residency dependency for a clean rebuild.
DID NOT WORK Attempt 80 compiled with cached interfaces, then the independent gate rejected its source tree when rebuilding ResidentCut.
NEXT LEVER The ten remaining integer tuples all have R16=20 and R25=8. Test whether these two equalities can hold simultaneously in a valid program.

Attempt 0080, harness decision REJECT_GATE, report attempts/attempt_0080_lb_minimizers_joint_reserve_cancellations/REPORT.md
RESULT The complete private Lean theorem proves a uniform lower bound of 439. The combined integer projection has no rows at 438 and ten at 439.
DID NOT WORK Either source in isolation retained cap-438 rows. Extending the same coarse paired and combined covers to 16 and 25 cells retains all ten cap-439 tuples.
NEXT LEVER All ten tuples require R16=20 and R25=8 at once. Condition the extra read above 25 on its position relative to the last two unread inputs in the sixteen-cell cut. A joint R16+R25 floor of 29 would remove all ten.
