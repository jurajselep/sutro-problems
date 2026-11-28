# Attempt 0241 — Lane `lb_minimizers` (`extremal_counts`)

- **Created:** 2026-11-28T02:57:41Z
- **Base snapshot:** snap_0196_adeae94f_479ce782
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0241_lb_minimizers_extremal_counts`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0241_lb_minimizers_extremal_counts/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0241_lb_minimizers_extremal_counts/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0241_lb_minimizers_extremal_counts/work`

## Assigned Single-Lever Task
Integrate complementary proved lemmas from different lower-bound lanes, including equally scored candidates. Use the peer reports and named source diffs in this brief. Compare both parents' complete Matmul4x4/Proofs source trees against their common frozen baseline. Check that the lemmas apply to the same program trace and variable definitions. Test the conjunction in the integer model, then replay the whole candidate in a clean private Lean build from source. Submit a strict gain to the independent harness.

## Selected approach
Integrate compatible proved lemmas (`same_trace_join`)

Selection reason — Peer proof sources independently tied the current lower bound 448. Compare their constraints against frozen incumbent snap_0196_adeae94f_479ce782.

Attempt #225 • attempts/attempt_0225_lb_quadratic_lifetimes_terminal_span/REPORT.md • base snap_0196_adeae94f_479ce782 • changed sources LowerBound.lean, Proofs/TaggedCut.lean
Attempt #229 • attempts/attempt_0229_lb_pair_incidence_shared_pair_masks/REPORT.md • base snap_0196_adeae94f_479ce782 • changed sources Proofs/MajorLeafFailureWeights.lean, Proofs/PhysicalFrontierCuts.lean, Proofs/PhysicalMajorCuts.lean
Attempt #227 • attempts/attempt_0227_lb_operand_pairs_four_cell_pairs/REPORT.md • base snap_0196_adeae94f_479ce782 • changed sources Proofs/CheapScan.lean, Proofs/NearTierCovers.lean
Attempt #224 • attempts/attempt_0224_lb_cheap_eviction_first_final_output/REPORT.md • base snap_0196_adeae94f_479ce782 • changed sources LowerBound.lean, Proofs/DependencyPaths.lean, Proofs/EvictionCharge.lean, Proofs/NestedPivotResidency.lean, Proofs/RankLossGates.lean

## Peer proof sources
Shared frozen base: snapshots/snap_0196_adeae94f_479ce782/lean/Matmul4x4.
Attempt 0225 (lb_quadratic_lifetimes, REJECT_NO_GAIN, candidate 448). RESULT       Lean certifies that the rank of the tagged prefix residual modulo cheap cut values and stable exits lower-bounds expensive quadratic instruction reads. A new valid 690-cost stress control raises the exact joint width at the last full-rank cut from 35 to 36 and the above-25 cut read floor from 11 to 12. The cached locked gate gives LB 448, UB 665.
Read attempts/attempt_0225_lb_quadratic_lifetimes_terminal_span/REPORT.md. Source changes relative to the base: LowerBound.lean, Proofs/TaggedCut.lean.
Attempt 0229 (lb_pair_incidence, REJECT_NO_GAIN, candidate 448). RESULT       Lean proves that in the full-span four-major case, a leaf's exactly-two visibility is at most four plus its inverse-pairing failures within the cut. On the physical graph this rules out the full-span four-major branch for (P,D)=(36,51) and for (36,52) with at least one frequent direction. The cost theorem still proves 448.
Read attempts/attempt_0229_lb_pair_incidence_shared_pair_masks/REPORT.md. Source changes relative to the base: Proofs/MajorLeafFailureWeights.lean, Proofs/PhysicalFrontierCuts.lean, Proofs/PhysicalMajorCuts.lean.
Attempt 0227 (lb_operand_pairs, REJECT_NO_GAIN, candidate 448). RESULT At cap 448, three projected rows admit zero last-copy loss charges at both four and nine cells with real ADD/COPY sources. A fourth admits zero charges with one abstract cancellation, and nine remain open after the existing untouched-high filter. The cached locked gate reports [448, 665].
Read attempts/attempt_0227_lb_operand_pairs_four_cell_pairs/REPORT.md. Source changes relative to the base: Proofs/CheapScan.lean, Proofs/NearTierCovers.lean.
Attempt 0224 (lb_cheap_eviction, REJECT_NO_GAIN, candidate 448). RESULT       Lean checks exact occupancy and a separate new-version read charge at one rank-loss boundary. All 21 character-screened cost-448 rows survive, so the checked lower bound is 448.
Read attempts/attempt_0224_lb_cheap_eviction_first_final_output/REPORT.md. Source changes relative to the base: LowerBound.lean, Proofs/DependencyPaths.lean, Proofs/EvictionCharge.lean, Proofs/NestedPivotResidency.lean, Proofs/RankLossGates.lean.

From swarm_4x4, `scripts/extremal-scan joint-reserve count 448 --frequent-surplus` counts the 14-counter tuples under the selected operand and read-tier constraints. Use cases for a small result. Include any newer proved cuts in your probe.

The latest native lower-bound experiment for this proof is /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0219_lb_native_frontier_character_groups/work/frontier.json. Its surviving direction counts are hypotheses for the next proof.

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
2026-11-28T00:19:21Z | attempt=0126 | lane=lb_minimizers | slug=stripe_count_contradiction | ctrl=443 | cand=443 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean proves a support-count obstruction for the two surviving multiplication/direction counts under explicit structural hypotheses. The unconditional endpoint i
2026-11-28T00:28:47Z | attempt=0141 | lane=lb_minimizers | slug=strict_incidence_native | decision=REJECT_UNCHANGED | reason=Frozen lb proposal is byte-identical to current control. Scoring skipped.
2026-11-28T00:32:07Z | attempt=0137 | lane=lb_minimizers | slug=extremal_counts | ctrl=443 | cand=444 | eval=v1.0.0 | decision=KEEP | snapshot=snap_0137_adeae94f_9def7e33 | bounds=[444, 665] | note=The integer conjunction excludes all 23 cap-443 rows. Lean checks the strict-incidence lemma for fewer than 40 exact products. The full 444 candidate is in repl
2026-11-28T00:37:45Z | attempt=0131 | lane=lb_minimizers | slug=rank_one_pair_integration | decision=REJECT_GATE | reason=] Built Matmul4x4.Proofs.DependencyPaths (4.4s) ✔ [86/98] Built Matmul4x4.Proofs.RankLossGates (162ms) ✔ [88/98] Built Matmul4x4.Proofs.RankLossPivots (581ms) ⚠ [90/98] Built Matmul4x4.Proofs.RankLossResult (176ms) warning: Matmul4x4/Proofs/RankLossResult.lean:29:50: `dif_neg` has been deprecated: Use `dite_eq_right` instead  Hint: Replace the deprecated name:   d̵i̵f̵_̵n̵e̵g̵d̲i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲ Some required targets logged failures: - Matmul4x4.Proofs.LeafContraction  error: build failed
2026-11-28T00:43:57Z | attempt=0143 | lane=lb_minimizers | slug=strict_tier_integer_certificate | ctrl=444 | cand=445 | eval=v1.0.0 | decision=KEEP | snapshot=snap_0143_adeae94f_1271ba8f | bounds=[445, 665] | note=Pinned Lean 4.36 checks a universal cost lower bound of 445 on the Sutro 4x4 read-cost model. The independent verifier controls promotion.
2026-11-28T00:52:57Z | attempt=0146 | lane=lb_minimizers | slug=near_saturation_cost_certificate | ctrl=445 | cand=447 | eval=v1.0.0 | decision=KEEP | snapshot=snap_0146_adeae94f_3968f706 | bounds=[447, 665] | note=Pinned Lean 4.36 checks a lower bound of 447 on the Sutro weighted read cost of every valid 4x4 matmul program. The independent evaluator controls promotion.
2026-11-28T00:56:03Z | attempt=0148 | lane=lb_minimizers | slug=frequent_surplus_native | decision=REJECT_UNCHANGED | reason=Frozen lb proposal is byte-identical to snap_0100_adeae94f_cd402534. Scoring skipped.
2026-11-28T00:58:37Z | attempt=0131 | lane=lb_minimizers | slug=rank_one_pair_integration | ctrl=447 | cand=444 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The unconditional Lean lower bound rises from 443 to 444. Every valid program of cost at most 443 would saturate the operand-incidence bound with more direction
2026-11-28T01:03:46Z | attempt=0160 | lane=lb_minimizers | slug=extremal_counts | ctrl=447 | cand=444 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The cached integer scan finds zero cost-at-most-444 rows with strict incidence applied at both tiers.
2026-11-28T01:14:30Z | attempt=0166 | lane=lb_minimizers | slug=independent_exception_catalogue | decision=REJECT_UNCHANGED | reason=Frozen lb proposal is byte-identical to snap_0143_adeae94f_1271ba8f. Scoring skipped.
2026-11-28T01:48:56Z | attempt=0186 | lane=lb_minimizers | slug=extremal_counts | ctrl=447 | cand=447 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The disjoint-band model has minimum 447. It lifts 20 of 23 rows after the proved small-product visibility cut, excluding three rows when original-input obligati
2026-11-28T01:55:56Z | attempt=0190 | lane=lb_minimizers | slug=five_physical_families | decision=REJECT_GATE | reason=.py", line 2155, in _communicate     self._check_timeout(endtime, orig_timeout, stdout, stderr)     ~~~~~~~~~~~~~~~~~~~^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^   File "/home/mnau/.local/share/uv/python/cpython-3.13.14-linux-x86_64-gnu/lib/python3.13/subprocess.py", line 1269, in _check_timeout     raise TimeoutExpired(     ...<2 lines>...             stderr=b''.join(stderr_seq) if stderr_seq else None) subprocess.TimeoutExpired: Command '['lake', 'build', 'Matmul4x4']' timed out after 120 seconds
2026-11-28T02:04:04Z | attempt=0196 | lane=lb_minimizers | slug=parallel_character_replay | ctrl=447 | cand=448 | eval=v1.0.0 | decision=KEEP | snapshot=snap_0196_adeae94f_479ce782 | bounds=[448, 665] | note=A clean build of the complete 448 proof and the frozen 665 program finished in 84.77 seconds across 188 jobs. The original build of the 448 supporting modules t
2026-11-28T02:19:35Z | attempt=0212 | lane=lb_minimizers | slug=extremal_counts | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Clean pinned Lean proves cost ≥448, a one-point gain over frozen 447. The locked checker reports [448,665], gap 217, and axioms_ok=true.
2026-11-28T02:36:43Z | attempt=0226 | lane=lb_minimizers | slug=extremal_counts | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Nine complete cap-448 tuples remain after two kernel-checked same-trace exclusions. One is (0,47,31,28,11,2,193,38,35,12,37,20,10,0) with (P,c,D)=(38,0,46).
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [448, 665]. Latest KEEP was attempt 196 in lb_minimizers at frozen snapshot snap_0196_adeae94f_479ce782.
Read the accepted contribution in attempts/attempt_0196_lb_minimizers_parallel_character_replay/REPORT.md.
Use 241 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0226, harness decision REJECT_NO_GAIN, report attempts/attempt_0226_lb_minimizers_extremal_counts/REPORT.md
RESULT Nine complete cap-448 tuples remain after two kernel-checked same-trace exclusions. One is (0,47,31,28,11,2,193,38,35,12,37,20,10,0) with (P,c,D)=(38,0,46).
DID NOT WORK The graph filter alone leaves 21 rows. The bands alone remove one of the 12 joined rows. Exact endpoint Hall removes both (36,0,51) rows, each with N0+R9+d=88 versus the proved floor 89.
NEXT LEVER Check the local census for the two remaining families and connect it to the exact physical stars.

Attempt 0212, harness decision REJECT_NO_GAIN, report attempts/attempt_0212_lb_minimizers_extremal_counts/REPORT.md
RESULT Clean pinned Lean proves cost ≥448, a one-point gain over frozen 447. The locked checker reports [448,665], gap 217, and axioms_ok=true.
DID NOT WORK Attempt 180 by itself leaves ten cost-447 rows. At cap 448 the joined screen retains 13 of the 21 previously screened read rows across four physical families, with 24 of 45 peer profiles retained. An inline omega proof failed to connect the counter expressions; the final proof uses a separately checked scalar lemma with explicit trace arguments.
NEXT LEVER Test the four surviving cap-448 families with the physical Walsh endpoint bounds and certify coverage of the relevant character masks.

Attempt 0196, harness decision KEEP, report attempts/attempt_0196_lb_minimizers_parallel_character_replay/REPORT.md
RESULT A clean build of the complete 448 proof and the frozen 665 program finished in 84.77 seconds across 188 jobs. The original build of the 448 supporting modules took 124.96 seconds on this host under concurrent use.
DID NOT WORK The original dependency chain serialized the finite lookup and the graph semantics. A full replay of the supporting modules alone took over 120 seconds under concurrent load.
NEXT LEVER Check the thirty-leaf family at cost 448 against all invertible output matrices and replay the resulting inequalities on the actual program.
