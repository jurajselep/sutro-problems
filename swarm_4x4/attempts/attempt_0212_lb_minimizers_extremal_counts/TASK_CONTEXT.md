# Attempt 0212 — Lane `lb_minimizers` (`extremal_counts`)

- **Created:** 2026-11-28T01:51:01Z
- **Base snapshot:** snap_0146_adeae94f_3968f706
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0212_lb_minimizers_extremal_counts`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0212_lb_minimizers_extremal_counts/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0212_lb_minimizers_extremal_counts/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0212_lb_minimizers_extremal_counts/work`

## Assigned Single-Lever Task
Integrate complementary proved lemmas from different lower-bound lanes, including equally scored candidates. Use the peer reports and named source diffs in this brief. Compare both parents' complete Matmul4x4/Proofs source trees against their common frozen baseline. Check that the lemmas apply to the same program trace and variable definitions. Test the conjunction in the integer model, then replay the whole candidate in a clean private Lean build from source. Submit a strict gain to the independent harness.

## Selected approach
Integrate compatible proved lemmas (`same_trace_join`)

Selection reason — Peer proof sources independently tied the current lower bound 447. Compare their constraints against frozen incumbent snap_0146_adeae94f_3968f706.

Attempt #180 • attempts/attempt_0180_lb_operand_pairs_four_cell_pairs/REPORT.md • base snap_0146_adeae94f_3968f706 • changed sources LowerBound.lean, Proofs/CopyCharge.lean, Proofs/FourCellHall.lean, Proofs/HighOperandLog.lean, Proofs/NearTierCovers.lean, Proofs/UntouchedRank.lean
Attempt #182 • attempts/attempt_0182_lb_quadratic_lifetimes_terminal_span/REPORT.md • base snap_0146_adeae94f_3968f706 • changed sources LowerBound.lean, Proofs/ComponentLifetime.lean, Proofs/DependencyPaths.lean, Proofs/RankLossResult.lean
Attempt #179 • attempts/attempt_0179_lb_cheap_eviction_first_final_output/REPORT.md • base snap_0146_adeae94f_3968f706 • changed sources LowerBound.lean, Proofs/DependencyPaths.lean, Proofs/EvictionCharge.lean, Proofs/RankLossGates.lean
Attempt #188 • attempts/attempt_0188_lb_pair_incidence_global_endpoint_budget/REPORT.md • base snap_0146_adeae94f_3968f706 • changed sources LowerBound.lean, Proofs/AllLeafFailures.lean, Proofs/ConnectedLeafBudget.lean, Proofs/ContractedEndpointBudget.lean, Proofs/EndpointStarBudget.lean, Proofs/GlobalEndpointBudget.lean, Proofs/InversePairingCharacter.lean, Proofs/LeafEndpointProfile.lean, Proofs/LocalBranch.lean, Proofs/MatrixLeafBudget.lean, Proofs/NullConfinement.lean, Proofs/PhysicalBranchTotals.lean, Proofs/PhysicalCharacterBudget.lean, Proofs/SharedImageLeaf.lean, Proofs/TaggedAdjacency.lean
Attempt #178 • attempts/attempt_0178_lb_operand_pairs_full_rank_degree_four_capacity/REPORT.md • base snap_0146_adeae94f_3968f706 • changed sources Proofs/LocalBranch.lean
Attempt #171 • attempts/attempt_0171_lb_operand_pairs_small_product_tier_visibility/REPORT.md • base snap_0143_adeae94f_1271ba8f • changed sources LowerBound.lean, Proofs/CharacterCount.lean, Proofs/FrequentCoverResult.lean, Proofs/FrequentLeafSurplus.lean, Proofs/InverseTripleSurplus.lean, Proofs/LeafCharacterInverses.lean, Proofs/LeafSurplusBudget.lean, Proofs/NearTierCovers.lean, Proofs/SaturatedLeafRows.lean, Proofs/SmallProductTierCovers.lean, Proofs/SurplusCounts.lean

## Peer proof sources
Shared frozen base: snapshots/snap_0146_adeae94f_3968f706/lean/Matmul4x4.
Attempt 0180 (lb_operand_pairs, REJECT_NO_GAIN, candidate 447). RESULT       A Lean-checked matching compression eliminates 13 of 32 cost-447 rows. With the separately proved small-product visibility filter it leaves 10 of 23 rows at 447 and 182 of 502 at 448. Candidate LB remains 447.
Read attempts/attempt_0180_lb_operand_pairs_four_cell_pairs/REPORT.md. Source changes relative to the base: LowerBound.lean, Proofs/CopyCharge.lean, Proofs/FourCellHall.lean, Proofs/HighOperandLog.lean, Proofs/NearTierCovers.lean, Proofs/UntouchedRank.lean.
Attempt 0182 (lb_quadratic_lifetimes, REJECT_NO_GAIN, candidate 447). RESULT       Lean proves a conditional cost floor of 448 for an extra above-25 read at a width-35 cut and 449 for an unread discarded multiplication. The locked local check gives LB 447, UB 665, axioms_ok true.
Read attempts/attempt_0182_lb_quadratic_lifetimes_terminal_span/REPORT.md. Source changes relative to the base: LowerBound.lean, Proofs/ComponentLifetime.lean, Proofs/DependencyPaths.lean, Proofs/RankLossResult.lean.
Attempt 0179 (lb_cheap_eviction, REJECT_NO_GAIN, candidate 447). RESULT       Lean checks a necessary equality case for ten reads above address 25. The rank-loss instruction must be a live multiplication that overwrites one of its own cheap operands. All 25 cheap addresses are live there, and every expensive address is read exactly once if used. The integrated lower bound remains 447.
Read attempts/attempt_0179_lb_cheap_eviction_first_final_output/REPORT.md. Source changes relative to the base: LowerBound.lean, Proofs/DependencyPaths.lean, Proofs/EvictionCharge.lean, Proofs/RankLossGates.lean.
Attempt 0188 (lb_pair_incidence, REJECT_NO_GAIN, candidate 447). RESULT       Lean proves the global endpoint-degree identity, all short-degree visibility ceilings, the zero-tag leaf charge, and the joint bound on failed physical leaves across all characters with 33 active endpoints. The contracted profile uses the exact count F of attempt 187 and certifies the six inequalities submitted for the cost-447 frontier. The inherited cost theorem 
Read attempts/attempt_0188_lb_pair_incidence_global_endpoint_budget/REPORT.md. Source changes relative to the base: LowerBound.lean, Proofs/AllLeafFailures.lean, Proofs/ConnectedLeafBudget.lean, Proofs/ContractedEndpointBudget.lean, Proofs/EndpointStarBudget.lean, Proofs/GlobalEndpointBudget.lean, Proofs/InversePairingCharacter.lean, Proofs/LeafEndpointProfile.lean, Proofs/LocalBranch.lean, Proofs/MatrixLeafBudget.lean, Proofs/NullConfinement.lean, Proofs/PhysicalBranchTotals.lean, Proofs/PhysicalCharacterBudget.lean, Proofs/SharedImageLeaf.lean, Proofs/TaggedAdjacency.lean.

From swarm_4x4, `scripts/extremal-scan joint-reserve count 447 --frequent-surplus` counts the 14-counter tuples under the selected operand and read-tier constraints. Use cases for a small result. Include any newer proved cuts in your probe.

The latest native lower-bound experiment for this proof is /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0175_lb_native_frontier_character_groups/work/frontier.json. Its surviving direction counts are hypotheses for the next proof.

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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [447, 665]. Latest KEEP was attempt 146 in lb_minimizers at frozen snapshot snap_0146_adeae94f_3968f706.
Read the accepted contribution in attempts/attempt_0146_lb_minimizers_near_saturation_cost_certificate/REPORT.md.
Use 212 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0186, harness decision REJECT_NO_GAIN, report attempts/attempt_0186_lb_minimizers_extremal_counts/REPORT.md
RESULT The disjoint-band model has minimum 447. It lifts 20 of 23 rows after the proved small-product visibility cut, excluding three rows when original-input obligations are assigned to their physical bands.
DID NOT WORK Dropping the original-input band obligations restores all 23 lifts. Dropping only the four-read charge for untouched inputs gives 21 lifts. Dropping the older operand-mixing and cutwidth cuts retains the same 20. The strengthened bands still leave 20 rows at cost 447.
NEXT LEVER Couple original-input charges to distinct live addresses and high source reads at the rank-loss cut.

Attempt 0166, harness decision REJECT_UNCHANGED, report attempts/attempt_0166_lb_minimizers_independent_exception_catalogue/REPORT.md
RESULT Independently reproduced zero survivors for all five cost-447 (P,D,c) triples in the proposed 448 exclusion. No counterexample emerged in the physical audit.
DID NOT WORK Extending exclusion to the positive control (38,46,0) leaves 920 combinations. The frozen tier model and the P≤38-strengthened model have different cost-447 frontiers.
NEXT LEVER Integrate the component exception capacity and the frozen form inverse-functional identity in Lean, then connect the 0,0,23 strengthened tier projection to the five endpoint triples.

Attempt 0160, harness decision REJECT_NO_GAIN, report attempts/attempt_0160_lb_minimizers_extremal_counts/REPORT.md
RESULT The cached integer scan finds zero cost-at-most-444 rows with strict incidence applied at both tiers.
DID NOT WORK The incumbent's checked endpoint is 444. The new integer conclusion still needs a Lean replay.
NEXT LEVER Connect the tier-wide covers to a checked cap-444 contradiction.
