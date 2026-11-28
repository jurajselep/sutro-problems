# Attempt 0181 — Lane `lb_pair_incidence` (`shared_pair_masks`)

- **Created:** 2026-11-28T01:14:30Z
- **Base snapshot:** snap_0146_adeae94f_3968f706
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0181_lb_pair_incidence_shared_pair_masks`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0181_lb_pair_incidence_shared_pair_masks/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0181_lb_pair_incidence_shared_pair_masks/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0181_lb_pair_incidence_shared_pair_masks/work`

## Assigned Single-Lever Task
Use attempt 103’s ParitySupport.lean and work/parity_argument.md to connect one missing graph-component inequality to the actual tagged operand list. For a surviving (35,50) or (36,48) product/direction pair, carry the scalar argument through the path and cycle bounds. If those pairs have been excluded, apply the same check to a current tuple. Account for repeated product slots and zero tags.

## Selected approach
Parity of operand incidence (`parity_support`)

Selection reason — Attempt 156 used field_specialization and ended REJECT_NO_GAIN. Switch to parity_support, tried 0 times at lb_score 447 and 1 times across decided experiments.

Previous experiment using this method. Change the mathematical case, lemma, or search neighborhood; identify the difference in your report.
#103 Parity of operand incidence (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0103_lb_pair_incidence_shared_pair_masks/REPORT.md
RESULT The exact GF(2) parity argument rules out all 41 projected cap-440 minima on paper. At P=35 it forces D≥51, and at P=36 it forces D≥49, exceeding both surviving covers. The kernel-checked score stays 440.
DID NOT WORK Scalar cover intersection alone removes zero rows. The mixed-version cache missed UntouchedRank.missed_directions_exact when checking LowerBound; a private cache from the matching frozen sources was used for the retry.
NEXT LEVER Formalize the component decomposition of the actual exact tagged graph and connect the weighted projection-defect inequality to the checked path and cycle bounds.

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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [447, 665]. Latest KEEP was attempt 146 in lb_minimizers at frozen snapshot snap_0146_adeae94f_3968f706.
Read the accepted contribution in attempts/attempt_0146_lb_minimizers_near_saturation_cost_certificate/REPORT.md.
Use 181 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0165, harness decision REJECT_UNCHANGED, report attempts/attempt_0165_lb_pair_incidence_near_character_leaf_capacity/REPORT.md
RESULT With the common graph and inverse-pairing conditions the five remaining physical count families at cost 447 have zero survivors. Cost 448 has 21 aggregate rows and cost 449 has 481. This is a candidate lower-bound argument awaiting a program-level Lean proof.
DID NOT WORK The (38 products, 46 directions, zero frequent) control admits 920 configurations under this search alone. Applying the new filter to 502 earlier rows at cap 448 leaves 21. No schedule realizing any of those rows is known.
NEXT LEVER On the same graph, charge inverse failures to connected components at support size 34, and test whether the 21 survivors at 448 can all be ruled out. The separate priority for 447 is the universal proof bridge in work/argument.md.

Attempt 0156, harness decision REJECT_NO_GAIN, report attempts/attempt_0156_lb_pair_incidence_shared_pair_masks/REPORT.md
RESULT The GF(16) projection transfer requires weighted defect at least 6+2L for the surviving (P,D)=(36,50) count, where L is the inactive projection defect. The cached cost-447 probe finds ten such rows.
DID NOT WORK The shared cache lacked ExactProducts; a private overlay of attempt 137's complete cache supplied it. Higher-order rewriting did not exchange nested sums, so the proof uses explicit sum equalities. Lean 4.36 bv_decide emitted native axioms, so field laws now use finite kernel decide.
NEXT LEVER Bound the weighted defect of the near-saturated (36,50) graphs using the aggregate binary rank deficit across characters.

Attempt 0153, harness decision REJECT_UNCHANGED, report attempts/attempt_0153_lb_pair_incidence_matched_character_graph/REPORT.md
RESULT A 36-product, 50-direction matching passes all fifteen binary rank tests. Its 28 leaf operands require at least 56 failed inverse pairings, but the fifteen adjacency images allow only 14. This excludes the saved graph as a representation of the physical forms.
DID NOT WORK The fifteen separate rank tests admit the graph. Enforcing one physical operand map across characters rules it out.
NEXT LEVER Prove a bound on exceptional leaves in any degree-two graph from its kernel dimension, and transfer it to the program's common operand map.
