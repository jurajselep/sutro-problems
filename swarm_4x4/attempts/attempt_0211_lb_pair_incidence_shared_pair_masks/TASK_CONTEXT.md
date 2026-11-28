# Attempt 0211 — Lane `lb_pair_incidence` (`shared_pair_masks`)

- **Created:** 2026-11-28T01:51:00Z
- **Base snapshot:** snap_0146_adeae94f_3968f706
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0211_lb_pair_incidence_shared_pair_masks`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0211_lb_pair_incidence_shared_pair_masks/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0211_lb_pair_incidence_shared_pair_masks/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0211_lb_pair_incidence_shared_pair_masks/work`

## Assigned Single-Lever Task
Use the common operand map across all fifteen characters. In attempts 149 and 153, all fifteen adjacency ranks equal 32 but the image of each matrix constrains the inverses at physical leaves. Lift this exclusion from one matched graph to every realization of a surviving count tuple. Record any counterexample with tags and multiplicities.

## Selected approach
Intersections of character subspaces (`subspace_intersection`)

Selection reason — Attempt 181 used parity_support and ended REJECT_GATE. Switch to subspace_intersection, tried 0 times at lb_score 447 and 1 times across decided experiments.

Previous experiment using this method. Change the mathematical case, lemma, or search neighborhood; identify the difference in your report.
#116 Intersections of character subspaces (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0116_lb_pair_incidence_shared_pair_masks/REPORT.md
RESULT An inverse-character check finds inverse-zero triples in all 15 nonzero tag supports. At exact incidence saturation this excludes every degree-one operand and contradicts D>P. This applies to 21 of the 23 cost-443 tuples.
DID NOT WORK A restriction to exact saturation alone leaves two cap-443 tuples.
NEXT LEVER Charge a nonbasis active support to the inverse-zero triples for each shared leaf edge.

The latest native lower-bound experiment for this proof is /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0175_lb_native_frontier_character_groups/work/frontier.json. Its surviving direction counts are hypotheses for the next proof.

## Shared Memory Files to Read First
1. `/home/mnau/Projects/sutro-problems/swarm_4x4/CONTRACT.md`
2. `/home/mnau/Projects/sutro-problems/swarm_4x4/BRIEF.md`
3. `/home/mnau/Projects/sutro-problems/swarm_4x4/GAPS.md`
4. `/home/mnau/Projects/sutro-problems/swarm_4x4/BETS.md`
5. `/home/mnau/Projects/sutro-problems/swarm_4x4/DEAD_ENDS.md`
6. `/home/mnau/Projects/sutro-problems/swarm_4x4/PRIOR_ART.md`

## Last 50 Attempts in Lane `lb_pair_incidence`
```text
2026-11-27T20:01:35Z | attempt=0038 | lane=lb_pair_incidence | slug=shared_pair_masks | ctrl=428 | cand=425 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Exact binary pair masks retain the relaxation minimum 425. A GF(16) saturation cut raises the scalar minimum to 426 by a mathematical argument. The integrated L
2026-11-27T20:28:44Z | attempt=0044 | lane=lb_pair_incidence | slug=shared_pair_masks | ctrl=431 | cand=430 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Native saturation eliminates all 7 cap-430 rows. Lean proves that every valid program at cost ≤430 has (P,D)=(38,44) or (39,42), checks the exact-list character
2026-11-27T22:25:01Z | attempt=0058 | lane=lb_pair_incidence | slug=shared_pair_masks | ctrl=436 | cand=433 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Native replay reproduces 7→0 projected rows at cap 430 and 88→43 projected rows at cap 431 with saturation (43 surviving (row,D) pairs as well). The current cap
2026-11-27T22:41:48Z | attempt=0066 | lane=lb_pair_incidence | slug=shared_pair_masks | ctrl=437 | cand=436 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Native replay gives 7→0 projected rows at cap 430. At cap 436 the 0038 cut removes 7 of 3156 (row,D) pairs and retains all 2213 D-compatible projected rows. Lea
2026-11-27T22:57:41Z | attempt=0074 | lane=lb_pair_incidence | slug=shared_pair_masks | ctrl=438 | cand=437 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The native 0038 cut removes 7 of 7 cap-430 rows and leaves 43 of 88 at cap 431. At cap 437 all 43 frozen scalar rows survive even if exact saturation is forbidd
2026-11-27T23:09:13Z | attempt=0083 | lane=lb_pair_incidence | slug=shared_pair_masks | ctrl=439 | cand=438 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=All 14 cost-438 scalar minima survive every nonnegative rational combination of the 15 binary character-rank inequalities. Both the projected minimum and the ca
2026-11-27T23:27:38Z | attempt=0093 | lane=lb_pair_incidence | slug=shared_pair_masks | ctrl=440 | cand=439 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Rank eight holds for all 21,675 GF(4) rank-one specializations of the incumbent's ordered 64-product list and transfers to arbitrary valid traces. The GF(16) gr
2026-11-27T23:46:32Z | attempt=0103 | lane=lb_pair_incidence | slug=shared_pair_masks | ctrl=443 | cand=440 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The exact GF(2) parity argument rules out all 41 projected cap-440 minima on paper. At P=35 it forces D≥51, and at P=36 it forces D≥49, exceeding both surviving
2026-11-28T00:00:01Z | attempt=0116 | lane=lb_pair_incidence | slug=shared_pair_masks | ctrl=443 | cand=443 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=An inverse-character check finds inverse-zero triples in all 15 nonzero tag supports. At exact incidence saturation this excludes every degree-one operand and c
2026-11-28T00:14:03Z | attempt=0127 | lane=lb_pair_incidence | slug=rank_one_incidence_weights | ctrl=443 | cand=443 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The generic degree-one and degree-two incidence weight identity compiled with Lean. The numerical claim remains 443.
2026-11-28T00:16:36Z | attempt=0123 | lane=lb_pair_incidence | slug=spread_tag_rank | ctrl=443 | cand=443 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The kernel classifies every full binary tag detected by all GF(16) left translates as rank one. The verified lower bound is 443.
2026-11-28T00:24:03Z | attempt=0130 | lane=lb_pair_incidence | slug=saturated_leaf_rows | ctrl=443 | cand=443 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean verifies three saturation consequences. This helper retains the 443 claim pending the independent inverse-action contradiction.
2026-11-28T00:26:19Z | attempt=0133 | lane=lb_pair_incidence | slug=shared_pair_masks | ctrl=443 | cand=443 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Explicit (P,D)=(35,50) and (36,48) assignments cover all 18 rounded-cover count tuples at cost 443. Both survive every nonnegative rational combination of the 1
2026-11-28T00:46:06Z | attempt=0128 | lane=lb_pair_incidence | slug=inverse_leaf_exclusion | ctrl=445 | cand=443 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean verifies that for every product list spanning all sixteen outputs, every covering list of directions of size D greater than the number P of products satisf
2026-11-28T00:48:42Z | attempt=0144 | lane=lb_pair_incidence | slug=spanning_leaf_directions | ctrl=445 | cand=443 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean establishes 485+5c ≤ 4D+8P for all spanning physical operand covers when P≤38 or 4P<152+3c+ceil(c/4). This includes the six remaining cost-446 tuples on th
2026-11-28T00:58:37Z | attempt=0153 | lane=lb_pair_incidence | slug=matched_character_graph | decision=REJECT_UNCHANGED | reason=Frozen lb proposal is byte-identical to snap_0137_adeae94f_9def7e33. Scoring skipped.
2026-11-28T01:14:30Z | attempt=0156 | lane=lb_pair_incidence | slug=shared_pair_masks | ctrl=447 | cand=444 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The GF(16) projection transfer requires weighted defect at least 6+2L for the surviving (P,D)=(36,50) count, where L is the inactive projection defect. The cach
2026-11-28T01:14:30Z | attempt=0165 | lane=lb_pair_incidence | slug=near_character_leaf_capacity | decision=REJECT_UNCHANGED | reason=Frozen lb proposal is byte-identical to snap_0143_adeae94f_1271ba8f. Scoring skipped.
2026-11-28T01:17:03Z | attempt=0168 | lane=lb_pair_incidence | slug=connected_leaf_budget | ctrl=447 | cand=445 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean proves that failed degree-one vertices on the nonzero kernel vector of a binary adjacency of nullity one number at most two plus total ambient physical bra
2026-11-28T01:19:44Z | attempt=0172 | lane=lb_pair_incidence | slug=null_component_confinement | ctrl=447 | cand=445 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean proves the failed-leaf bound for every symmetric zero-diagonal 33-vertex character adjacency with an invertible physical compression. The bound is two plus
2026-11-28T01:32:51Z | attempt=0188 | lane=lb_pair_incidence | slug=global_endpoint_budget | ctrl=447 | cand=447 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean proves the global endpoint-degree identity, all short-degree visibility ceilings, the zero-tag leaf charge, and the joint bound on failed physical leaves a
2026-11-28T01:51:00Z | attempt=0181 | lane=lb_pair_incidence | slug=shared_pair_masks | decision=REJECT_GATE | reason= Use `ite_eq_left` instead  Hint: Replace the deprecated name:   i̵f̵_̵p̵o̵s̵i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲ warning: Matmul4x4/Proofs/LeafSurplusBudget.lean:143:10: `if_neg` has been deprecated: Use `ite_eq_right` instead  Hint: Replace the deprecated name:   i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲ ✔ [90/100] Built Matmul4x4.Proofs.FrequentCoverResult (185ms) ✔ [92/100] Built Matmul4x4.Proofs.NearTierCovers (748ms) Some required targets logged failures: - Matmul4x4.Proofs.ParitySupport  error: build failed
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [447, 665]. Latest KEEP was attempt 146 in lb_minimizers at frozen snapshot snap_0146_adeae94f_3968f706.
Read the accepted contribution in attempts/attempt_0146_lb_minimizers_near_saturation_cost_certificate/REPORT.md.
Use 211 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0181, harness decision REJECT_GATE, report attempts/attempt_0181_lb_pair_incidence_shared_pair_masks/REPORT.md
RESULT The component argument excludes the surviving cap-448 (P,D,frequent)=(39,43,0) group. The weighted adjacency nullity δ and summed inactive projection loss L would satisfy both 30δ ≤ 387+4L and 30δ ≥ 390+4L. The imported cost theorem still proves 447.
DID NOT WORK Attempt 103's saturation equality does not apply at positive slack. The first cache overlay missed ExactProducts, and NetworkX was unavailable. Linking the matching cache and using a standard-library graph enumeration resolved those failures.
NEXT LEVER Kernel-check the branch certificate and use the actual parity adjacency to discharge the component rank hypotheses.

Attempt 0188, harness decision REJECT_NO_GAIN, report attempts/attempt_0188_lb_pair_incidence_global_endpoint_budget/REPORT.md
RESULT Lean proves the global endpoint-degree identity, all short-degree visibility ceilings, the zero-tag leaf charge, and the joint bound on failed physical leaves across all characters with 33 active endpoints. The contracted profile uses the exact count F of attempt 187 and certifies the six inequalities submitted for the cost-447 frontier. The inherited cost theorem claims 447.
DID NOT WORK The generic per-character cap (degree minus two) times U is too large at four full-rank tags. Incidence equality forces all fifteen nonzero characters to see this vertex, activating the joint min(2U,U+1) bound from attempt 178.
NEXT LEVER Apply ContractedEndpointBudget.leaf_profile rs ks nd he cover used c hc with the canonical set of physical directions and frequent-count witness. Combine with the high-character annihilator bounds and the scalar integer certificate. ContractedEndpointBudget.degree_eq matches the physical multiplicity in attempt 187.

Attempt 0172, harness decision REJECT_NO_GAIN, report attempts/attempt_0172_lb_pair_incidence_null_component_confinement/REPORT.md
RESULT Lean proves the failed-leaf bound for every symmetric zero-diagonal 33-vertex character adjacency with an invertible physical compression. The bound is two plus total branch excess. The proof constructs its own nonzero null vector.
DID NOT WORK The graph rank tests in isolation admit attempt 153's fixed graph. A 34-vertex support can even fail on all 34 degree-one endpoints. The combined program-facing theorem here uses exactly 33 active vertices.
NEXT LEVER Combine the physical activeKeys factorization in 170 with the selected edge list, then sum the failed-leaf inequalities at all 33-vertex characters for the five remaining cost-447 count families.
