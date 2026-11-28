# Attempt 0405 — Lane `lb_pair_incidence` (`shared_pair_masks`)

- **Created:** 2026-11-28T09:48:32Z
- **Base snapshot:** snap_0196_adeae94f_479ce782
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0405_lb_pair_incidence_shared_pair_masks`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0405_lb_pair_incidence_shared_pair_masks/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0405_lb_pair_incidence_shared_pair_masks/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0405_lb_pair_incidence_shared_pair_masks/work`

## Assigned Single-Lever Task
Propose and test one mathematical mechanism outside this lane's four registered methods. Read the four completed experiments and previous open proposals below. Consult PRIOR_ART.md if a related result could supply the mechanism. Before the probe, write work/APPROACH.md with TITLE and MECHANISM lines identifying a specific hypothesis and how it differs from each relevant prior approach. State a cheap test that can refute it, run it, and report a concrete result and NEXT LEVER. A seed or parameter change alone repeats the same mechanism.

## Selected approach
Open research in lb pair incidence (`open_lb_pair_incidence_0405`)

Selection reason — All 4 methods returned unsuccessful results at lb_score 448. Fund one new hypothesis.

Completed methods on this bound:
#348 Weighted character count (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0348_lb_pair_incidence_shared_pair_masks/REPORT.md
RESULT Lean checks visibility ≤ eligible-leaf cap + min(2, on-cut inverse failures) for every four-major set, tag and functional. The universal cost lower bound remains 448.
DID NOT WORK Charging one unit for any number of on-cut failures plus one per off-cut failure gives 1,920 counterexamples, all preserved in work/counterexamples.json. For major {1,8,10,12}, tag 1 and functional 11, visibility is six, the cap is four, and the only outside-major failures are characters 3 and 13 on the cut.
NEXT LEVER Bound the number of distinct leaves exceeding the cap by packing their pairs of cut failures into the actual near-character components.
#364 Extension-field specialization (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0364_lb_pair_incidence_shared_pair_masks/REPORT.md
RESULT Lean excludes all three zero-major cap-448 profiles in the (40 products, 44 directions, 2 frequent) family. The archived program-level census shrinks from 45 to 42 profiles. The certified universal bound remains 448.
DID NOT WORK Failure-mask packing without incidence parity retains 25 representative mask and branch-center combinations, including near {1,4,5,6,8,10}. This is a failure-only control, with no program realization asserted. Early Lean drafts failed to match the let-bound support in a rewrite and left the degree-four indicator unevaluated in omega. Explicit norma
NEXT LEVER Apply affine-hyperplane parity to the tight two-major, two-near profile, where the majors have even support.
#375 Parity of operand incidence (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0375_lb_pair_incidence_shared_pair_masks/REPORT.md
RESULT Lean checks that k disjoint singular components of rank-r actual tagged adjacency require at least r+k active directions. At archived cap-448 (37,48), the derived rank-slack implication feeds attempt 103's path/cycle argument, whose weighted floor 240 exceeds its ceiling 234. The universal bound is 448.
DID NOT WORK Early Lean drafts hit dependent Fin elimination and a dependent rewrite. Explicit coordinate maps and congruence at fixed matrix size resolved both. Binary rank filtering alone retained 222 short representatives, including 180 eight-cycles.
NEXT LEVER Extract connected components of the effective parity adjacency and derive their leaf capacities on the exact list.
#390 Intersections of character subspaces (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0390_lb_pair_incidence_shared_pair_masks/REPORT.md
RESULT A simultaneous inverse-triple rank charge excludes every realization of the archived cap-448 (products,directions,frequent) tuples (36,51,0), (36,52,1), (37,48,0), and (38,46,0) in the mathematical argument. The universal Lean lower bound remains 448.
DID NOT WORK Separate adjacency ranks retain all three counterexamples. The initial scalar cut alone leaves equality at (38,46,0). Equality forces every physical leaf onto an isolated edge and eliminates every missing image coordinate, contradicting the triple demand. The initial Lean elaboration needed explicit Fin eliminator motives and a Boolean cancellation
NEXT LEVER Derive the per-character missing-coordinate bound from the connected components of the exact selected slot list in Lean.
Earlier open proposals:
#275 Inverse-zero triples on common adjacency images (REJECT_NO_GAIN). NEXT LEVER Test whether each clean eight- and ten-cycle forces positive inactive projection loss when one exceptional path spends the two available nullity units at (36,51).. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0275_lb_pair_incidence_shared_pair_masks/REPORT.md
#338 Symbolic Pfaffian span of tagged operand graphs (REJECT_NO_GAIN). NEXT LEVER Impose Plücker exchange relations on the coefficients of the 36-product Pfaffian system, so the coefficients come from minors of one operand matrix.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0338_lb_pair_incidence_shared_pair_masks/REPORT.md

The latest native lower-bound experiment for this proof is /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0219_lb_native_frontier_character_groups/work/frontier.json. Its surviving direction counts are hypotheses for the next proof.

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
2026-11-28T02:07:33Z | attempt=0211 | lane=lb_pair_incidence | slug=shared_pair_masks | ctrl=448 | cand=447 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean refines the cap-448 physical frontier from 45 profiles to 37 and excludes every realization of (P,D,frequent)=(39,43,0) and (38,47,1), allowing higher adja
2026-11-28T02:52:39Z | attempt=0229 | lane=lb_pair_incidence | slug=shared_pair_masks | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean proves that in the full-span four-major case, a leaf's exactly-two visibility is at most four plus its inverse-pairing failures within the cut. On the phys
2026-11-28T03:11:42Z | attempt=0239 | lane=lb_pair_incidence | slug=shared_pair_masks | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean reduces the archived cost-448 frontier from 45 profiles to 27. Both 36-product groups require at least five characters of support size at least 34. The uni
2026-11-28T03:56:18Z | attempt=0252 | lane=lb_pair_incidence | slug=shared_pair_masks | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The mathematical graph argument excludes the surviving cap-448 (P,D)=(37,48) tuple, including branching. The rank-major leaf cuts force zero binary slack, then 
2026-11-28T04:16:05Z | attempt=0262 | lane=lb_pair_incidence | slug=shared_pair_masks | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The mathematical common-map argument excludes every realization of the surviving cap-448 (P,D,frequent)=(38,46,0) tuple, including higher binary ranks. The kern
2026-11-28T04:53:00Z | attempt=0275 | lane=lb_pair_incidence | slug=shared_pair_masks | ctrl=448 | cand=448 | eval=v1.0.0 | approach=open_lb_pair_incidence_0275 | decision=REJECT_NO_GAIN | note=Shared-image inverse-zero triples reject all three archived rank-feasible graphs and a new leaf-free 40-product control. The rank-surplus version rules out the 
2026-11-28T05:02:18Z | attempt=0287 | lane=lb_pair_incidence | slug=shared_pair_masks | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The joint annihilator and exactly-two cut fails a unit-charge bound in 37,560 annihilator-branch leaf/functional cases. The replay preserves every witness.
2026-11-28T05:32:07Z | attempt=0299 | lane=lb_pair_incidence | slug=shared_pair_masks | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Exact positive-integer visibility cuts exclude all 3,003 major masks of the five-major (36,52) family in the independent-star relaxation. The certified cost rem
2026-11-28T06:25:31Z | attempt=0309 | lane=lb_pair_incidence | slug=shared_pair_masks | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The mathematical argument excludes (36,51) with at least five rank-major characters, including a branching direction. Weighted nullity must be at least five and
2026-11-28T07:00:17Z | attempt=0324 | lane=lb_pair_incidence | slug=shared_pair_masks | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The common operand map excludes every realization of the surviving cap-448 (36,51,0) and (36,52,1) tuples on paper. The certified universal bound remains 448.
2026-11-28T07:26:10Z | attempt=0338 | lane=lb_pair_incidence | slug=shared_pair_masks | ctrl=448 | cand=448 | eval=v1.0.0 | approach=open_lb_pair_incidence_0338 | decision=REJECT_NO_GAIN | note=The symbolic Pfaffian span rejects one of four cap-frontier rank controls and attempt 275's leaf-free graph. It retains the classical graph, three 36-product co
2026-11-28T08:01:50Z | attempt=0348 | lane=lb_pair_incidence | slug=shared_pair_masks | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean checks visibility ≤ eligible-leaf cap + min(2, on-cut inverse failures) for every four-major set, tag and functional. The universal cost lower bound remain
2026-11-28T08:26:03Z | attempt=0364 | lane=lb_pair_incidence | slug=shared_pair_masks | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean excludes all three zero-major cap-448 profiles in the (40 products, 44 directions, 2 frequent) family. The archived program-level census shrinks from 45 to
2026-11-28T08:59:16Z | attempt=0375 | lane=lb_pair_incidence | slug=shared_pair_masks | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean checks that k disjoint singular components of rank-r actual tagged adjacency require at least r+k active directions. At archived cap-448 (37,48), the deriv
2026-11-28T09:38:21Z | attempt=0390 | lane=lb_pair_incidence | slug=shared_pair_masks | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=A simultaneous inverse-triple rank charge excludes every realization of the archived cap-448 (products,directions,frequent) tuples (36,51,0), (36,52,1), (37,48,
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [448, 665]. Latest KEEP was attempt 196 in lb_minimizers at frozen snapshot snap_0196_adeae94f_479ce782.
Read the accepted contribution in attempts/attempt_0196_lb_minimizers_parallel_character_replay/REPORT.md.
Use 405 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0390, harness decision REJECT_NO_GAIN, report attempts/attempt_0390_lb_pair_incidence_shared_pair_masks/REPORT.md
RESULT A simultaneous inverse-triple rank charge excludes every realization of the archived cap-448 (products,directions,frequent) tuples (36,51,0), (36,52,1), (37,48,0), and (38,46,0) in the mathematical argument. The universal Lean lower bound remains 448.
DID NOT WORK Separate adjacency ranks retain all three counterexamples. The initial scalar cut alone leaves equality at (38,46,0). Equality forces every physical leaf onto an isolated edge and eliminates every missing image coordinate, contradicting the triple demand. The initial Lean elaboration needed explicit Fin eliminator motives and a Boolean cancellation lemma.
NEXT LEVER Derive the per-character missing-coordinate bound from the connected components of the exact selected slot list in Lean.

Attempt 0375, harness decision REJECT_NO_GAIN, report attempts/attempt_0375_lb_pair_incidence_shared_pair_masks/REPORT.md
RESULT Lean checks that k disjoint singular components of rank-r actual tagged adjacency require at least r+k active directions. At archived cap-448 (37,48), the derived rank-slack implication feeds attempt 103's path/cycle argument, whose weighted floor 240 exceeds its ceiling 234. The universal bound is 448.
DID NOT WORK Early Lean drafts hit dependent Fin elimination and a dependent rewrite. Explicit coordinate maps and congruence at fixed matrix size resolved both. Binary rank filtering alone retained 222 short representatives, including 180 eight-cycles.
NEXT LEVER Extract connected components of the effective parity adjacency and derive their leaf capacities on the exact list.

Attempt 0364, harness decision REJECT_NO_GAIN, report attempts/attempt_0364_lb_pair_incidence_shared_pair_masks/REPORT.md
RESULT Lean excludes all three zero-major cap-448 profiles in the (40 products, 44 directions, 2 frequent) family. The archived program-level census shrinks from 45 to 42 profiles. The certified universal bound remains 448.
DID NOT WORK Failure-mask packing without incidence parity retains 25 representative mask and branch-center combinations, including near {1,4,5,6,8,10}. This is a failure-only control, with no program realization asserted. Early Lean drafts failed to match the let-bound support in a rewrite and left the degree-four indicator unevaluated in omega. Explicit normalization fixed both.
NEXT LEVER Apply affine-hyperplane parity to the tight two-major, two-near profile, where the majors have even support.
