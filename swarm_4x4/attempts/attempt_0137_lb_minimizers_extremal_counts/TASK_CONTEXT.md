# Attempt 0137 — Lane `lb_minimizers` (`extremal_counts`)

- **Created:** 2026-11-28T00:11:38Z
- **Base snapshot:** snap_0100_adeae94f_cd402534
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0137_lb_minimizers_extremal_counts`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0137_lb_minimizers_extremal_counts/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0137_lb_minimizers_extremal_counts/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0137_lb_minimizers_extremal_counts/work`

## Assigned Single-Lever Task
Integrate complementary proved lemmas from different lower-bound lanes, including equally scored candidates. Use the peer reports and named source diffs in this brief. Compare both parents' complete Matmul4x4/Proofs source trees against their common frozen baseline. Check that the lemmas apply to the same program trace and variable definitions. Test the conjunction in the integer model, then replay the whole candidate in a clean private Lean build from source. Submit a strict gain to the independent harness.

## Selected approach
Integrate compatible proved lemmas (`same_trace_join`)

Selection reason — Peer proof sources independently tied the current lower bound 443. Compare their constraints against frozen incumbent snap_0100_adeae94f_cd402534.

Attempt #114 • attempts/attempt_0114_lb_operand_pairs_four_cell_pairs/REPORT.md • base snap_0100_adeae94f_cd402534 • changed sources LowerBound.lean, Proofs/CheapScan.lean
Attempt #120 • attempts/attempt_0120_lb_quadratic_lifetimes_terminal_span/REPORT.md • base snap_0100_adeae94f_cd402534 • changed sources LowerBound.lean, Proofs/ResidualRanks.lean
Attempt #115 • attempts/attempt_0115_lb_cheap_eviction_first_final_output/REPORT.md • base snap_0100_adeae94f_cd402534 • changed sources LowerBound.lean, Proofs/ResidentAutomaton.lean
Attempt #122 • attempts/attempt_0122_lb_operand_pairs_rounded_integer_covers/REPORT.md • base snap_0100_adeae94f_cd402534 • changed sources LowerBound.lean, Proofs/RoundedCovers.lean
Attempt #116 • attempts/attempt_0116_lb_pair_incidence_shared_pair_masks/REPORT.md • base snap_0100_adeae94f_cd402534 • changed sources Proofs/CharacterIntersection.lean, Proofs/CharacterRows.lean
Attempt #113 • attempts/attempt_0113_lb_quadratic_lifetimes_high_original_contractions/REPORT.md • base snap_0100_adeae94f_cd402534 • changed sources LowerBound.lean, Proofs/HighOriginalContractions.lean

## Peer proof sources
Shared frozen base: snapshots/snap_0100_adeae94f_cd402534/lean/Matmul4x4.
Attempt 0114 (lb_operand_pairs, REJECT_NO_GAIN, candidate 443). RESULT       The cap-443 re-entry probe excludes two of 23 rows by coupling bounds on the same Hall cover. All 21 remaining rows have zero-charge schedules in the enriched relaxation. The local locked gate remains [443, 665].
Read attempts/attempt_0114_lb_operand_pairs_four_cell_pairs/REPORT.md. Source changes relative to the base: LowerBound.lean, Proofs/CheapScan.lean.
Attempt 0120 (lb_quadratic_lifetimes, REJECT_NO_GAIN, candidate 443). RESULT       The seventh final write of the score-665 witness leaves nine rank-six residuals. They need 18 expensive boundary reads in the exact support relaxation versus nine by quotient dimension, even with all suffix products free. Charging fresh products by destination yields simultaneous floors of eight cheap and nineteen expensive suffix quadratic reads at threshold four.
Read attempts/attempt_0120_lb_quadratic_lifetimes_terminal_span/REPORT.md. Source changes relative to the base: LowerBound.lean, Proofs/ResidualRanks.lean.
Attempt 0115 (lb_cheap_eviction, REJECT_NO_GAIN, candidate 443). RESULT All 23 cost-443 rows survive the four-cell residency automaton. The imported Lean proposal checks at lower bound 443.
Read attempts/attempt_0115_lb_cheap_eviction_first_final_output/REPORT.md. Source changes relative to the base: LowerBound.lean, Proofs/ResidentAutomaton.lean.
Attempt 0116 (lb_pair_incidence, REJECT_NO_GAIN, candidate 443). RESULT       An inverse-character check finds inverse-zero triples in all 15 nonzero tag supports. At exact incidence saturation this excludes every degree-one operand and contradicts D>P. This applies to 21 of the 23 cost-443 tuples.
Read attempts/attempt_0116_lb_pair_incidence_shared_pair_masks/REPORT.md. Source changes relative to the base: Proofs/CharacterIntersection.lean, Proofs/CharacterRows.lean.

From swarm_4x4, `scripts/extremal-scan joint-reserve count 443 --rounded-covers` counts the 14-counter tuples satisfying the rank-loss and rounded-cover inequalities. Use cases for a small result. Include any newer proved cuts in your probe.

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
2026-11-27T23:17:00Z | attempt=0090 | lane=lb_minimizers | slug=hall_joint_reserve | ctrl=439 | cand=440 | eval=v1.0.0 | decision=KEEP | snapshot=snap_0090_adeae94f_df67752e | bounds=[440, 665] | note=The clean locked evaluator returns an unconditional 440 lower bound, 665 upper bound and gap 225. The four-cell Hall constraint eliminates all ten cost-439 rows
2026-11-27T23:19:50Z | attempt=0096 | lane=lb_minimizers | slug=extremal_counts | ctrl=440 | cand=440 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=A clean private Lean build proves the unconditional lower bound 440, one above snapshot 89. The locked gate reports UB 665, gap 225 and axioms_ok=true.
2026-11-27T23:32:59Z | attempt=0099 | lane=lb_minimizers | slug=hall_two_final_cuts | ctrl=440 | cand=441 | eval=v1.0.0 | decision=KEEP | snapshot=snap_0099_adeae94f_cdc758c2 | bounds=[441, 665] | note=The clean locked evaluator verifies an unconditional 441 lower bound and the 665 upper witness. The gap is 224. No cost-440 projection satisfies both Hall cover
2026-11-27T23:51:02Z | attempt=0107 | lane=lb_minimizers | slug=extremal_counts | ctrl=443 | cand=443 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The clean private Lean build verifies LB 443 and UB 665 with axioms_ok=true, a three-point gain over the dispatch baseline and a tie with the now-accepted snaps
2026-11-28T00:04:47Z | attempt=0118 | lane=lb_minimizers | slug=extremal_counts | ctrl=443 | cand=443 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Clean private Lean replay gives LB 443, UB 665 and axioms_ok=true. All 23 cap-443 tuples survive the joined integer relaxation, so this attempt records no stric
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [443, 665]. Latest KEEP was attempt 100 in lb_quadratic_lifetimes at frozen snapshot snap_0100_adeae94f_cd402534.
Read the accepted contribution in attempts/attempt_0100_lb_quadratic_lifetimes_suffix_rank_separator/REPORT.md.
Use 137 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0118, harness decision REJECT_NO_GAIN, report attempts/attempt_0118_lb_minimizers_extremal_counts/REPORT.md
RESULT Clean private Lean replay gives LB 443, UB 665 and axioms_ok=true. All 23 cap-443 tuples survive the joined integer relaxation, so this attempt records no strict gain.
DID NOT WORK The aggregate join and the ordered cut extension both retain all 23 rows. The shared Rust cache was read-only after a launcher hash change. A private cache reproduced the frontier. An initial saturation proof had a simplifier error and needed an explicit live-set length coercion. Both were fixed.
NEXT LEVER At a saturated rank-loss cut, track the cheap destination that receives each one-shot high input and charge any loss and re-entry of its direction to the later operand cover.

Attempt 0107, harness decision REJECT_NO_GAIN, report attempts/attempt_0107_lb_minimizers_extremal_counts/REPORT.md
RESULT The clean private Lean build verifies LB 443 and UB 665 with axioms_ok=true, a three-point gain over the dispatch baseline and a tie with the now-accepted snapshot 100. The combined integer model excludes all cap-442 rows.
DID NOT WORK The original two parents leave four cap-440 rows. Hall9 rejects them but the resulting 441 ties snapshot 99. The first cache overlay could not resolve LoomisWhitney.olean. The first arithmetic edit omitted a local hypothesis binding. Both issues were fixed. Attempt 100's earlier log showed an allSrcs lookup failure. The direct import compiled against our source tree. The rounded nine-cell, terminal and Hall16/Hall25 tests each retain all 23 cap-443 rows, all with R16=20 and R25=10. See work/frontier443.log. Both full evaluator invocations hit the 120-second timeout. The separate locked IR check passed at 665, and the untimed clean source build passed the same CheckGate at [443, 665].
NEXT LEVER At equality, prove an above-25 read occurs before the last full-span suffix or repeats an address in that suffix.

Attempt 0099, harness decision KEEP, report attempts/attempt_0099_lb_minimizers_hall_two_final_cuts/REPORT.md
RESULT The clean locked evaluator verifies an unconditional 441 lower bound and the 665 upper witness. The gap is 224. No cost-440 projection satisfies both Hall covers and the two-cut finalization bound.
DID NOT WORK At 441, 23 rows survive all proved inequalities. P is 35 in twelve, 36 in ten and 40 in one. The rank and field extensions in attempts 91, 93 and 98 depend on additional program-level arguments.
NEXT LEVER All 23 frontier rows have R25=8. Certify the existence of the last full-rank suffix in attempt 98's replay. R25≥9 would raise this projection to 442. R25≥10 would raise it to 443, where 23 rows remain.
