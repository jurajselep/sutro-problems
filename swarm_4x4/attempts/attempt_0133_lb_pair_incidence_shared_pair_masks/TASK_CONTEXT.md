# Attempt 0133 — Lane `lb_pair_incidence` (`shared_pair_masks`)

- **Created:** 2026-11-28T00:11:38Z
- **Base snapshot:** snap_0100_adeae94f_cd402534
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0133_lb_pair_incidence_shared_pair_masks`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0133_lb_pair_incidence_shared_pair_masks/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0133_lb_pair_incidence_shared_pair_masks/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0133_lb_pair_incidence_shared_pair_masks/work`

## Assigned Single-Lever Task
Use exact rational dual multipliers to combine the individual character-rank inequalities with nonuniform weights. Produce a checked integer combination excluding a current minimum or an explicit assignment surviving all multipliers tried.

## Selected approach
Weighted character count (`weighted_characters`)

Selection reason — Attempt 116 used subspace_intersection and ended REJECT_NO_GAIN. Switch to weighted_characters, tried 0 times at lb_score 443 and 1 times across decided experiments.

Previous experiment using this method. Change the mathematical case, lemma, or search neighborhood; identify the difference in your report.
#83 Weighted character count (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0083_lb_pair_incidence_shared_pair_masks/REPORT.md
RESULT All 14 cost-438 scalar minima survive every nonnegative rational combination of the 15 binary character-rank inequalities. Both the projected minimum and the candidate bound are 438. A separate nonuniform GF(16) dual excludes P+D≤84 conditional on a positive inactive-loss certificate.
DID NOT WORK Nonuniform weights on the 15 binary rows exclude 0 of 14 minima. The explicit assignments give rank 32 at the GF(16) specialization where the target pencil has rank 8. The typed program-level saturation integration reached its 115-second compile limit. The initial split Lean cache failed to resolve CharacterCount.olean and a single private cache fi
NEXT LEVER Apply the field-specialization cut to the exact cap-438 saturated list using the weighted losses on components inactive for each character.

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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [443, 665]. Latest KEEP was attempt 100 in lb_quadratic_lifetimes at frozen snapshot snap_0100_adeae94f_cd402534.
Read the accepted contribution in attempts/attempt_0100_lb_quadratic_lifetimes_suffix_rank_separator/REPORT.md.
Use 133 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0116, harness decision REJECT_NO_GAIN, report attempts/attempt_0116_lb_pair_incidence_shared_pair_masks/REPORT.md
RESULT An inverse-character check finds inverse-zero triples in all 15 nonzero tag supports. At exact incidence saturation this excludes every degree-one operand and contradicts D>P. This applies to 21 of the 23 cost-443 tuples.
DID NOT WORK A restriction to exact saturation alone leaves two cap-443 tuples.
NEXT LEVER Charge a nonbasis active support to the inverse-zero triples for each shared leaf edge.

Attempt 0103, harness decision REJECT_NO_GAIN, report attempts/attempt_0103_lb_pair_incidence_shared_pair_masks/REPORT.md
RESULT The exact GF(2) parity argument rules out all 41 projected cap-440 minima on paper. At P=35 it forces D≥51, and at P=36 it forces D≥49, exceeding both surviving covers. The kernel-checked score stays 440.
DID NOT WORK Scalar cover intersection alone removes zero rows. The mixed-version cache missed UntouchedRank.missed_directions_exact when checking LowerBound; a private cache from the matching frozen sources was used for the retry.
NEXT LEVER Formalize the component decomposition of the actual exact tagged graph and connect the weighted projection-defect inequality to the checked path and cycle bounds.

Attempt 0093, harness decision REJECT_NO_GAIN, report attempts/attempt_0093_lb_pair_incidence_shared_pair_masks/REPORT.md
RESULT Rank eight holds for all 21,675 GF(4) rank-one specializations of the incumbent's ordered 64-product list and transfers to arbitrary valid traces. The GF(16) graph argument proves P+D≥85 at binary saturation and excludes all ten rows in the cap-439 projection.
DID NOT WORK The first Python elimination loop used stale row entries and failed the first rank assertion. Reading the current row fixed it. Initial Lean proofs needed explicit Boolean XOR and finite-index simplifications, and both now compile.
NEXT LEVER Formalize the additive component defect and inactive-projection argument for the exact tagged graph, then apply it to the ten cap-439 rows.
