# Attempt 0156 — Lane `lb_pair_incidence` (`shared_pair_masks`)

- **Created:** 2026-11-28T00:39:58Z
- **Base snapshot:** snap_0137_adeae94f_9def7e33
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0156_lb_pair_incidence_shared_pair_masks`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0156_lb_pair_incidence_shared_pair_masks/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0156_lb_pair_incidence_shared_pair_masks/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0156_lb_pair_incidence_shared_pair_masks/work`

## Assigned Single-Lever Task
Use the tagged expansion in attempt 103 and its work/parity_argument.md. Prove one transfer step for the GF(16) specialization: relate the rank of the weighted operand graph after projection to the exact matrix-multiplication tensor. Apply it to a surviving product count and make the Lean lemma reusable.

## Selected approach
Extension-field specialization (`field_specialization`)

Selection reason — Attempt 133 used weighted_characters and ended REJECT_NO_GAIN. Switch to field_specialization, tried 0 times at lb_score 444 and 1 times across decided experiments.

Previous experiment using this method. Change the mathematical case, lemma, or search neighborhood; identify the difference in your report.
#93 Extension-field specialization (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0093_lb_pair_incidence_shared_pair_masks/REPORT.md
RESULT Rank eight holds for all 21,675 GF(4) rank-one specializations of the incumbent's ordered 64-product list and transfers to arbitrary valid traces. The GF(16) graph argument proves P+D≥85 at binary saturation and excludes all ten rows in the cap-439 projection.
DID NOT WORK The first Python elimination loop used stale row entries and failed the first rank assertion. Reading the current row fixed it. Initial Lean proofs needed explicit Boolean XOR and finite-index simplifications, and both now compile.
NEXT LEVER Formalize the additive component defect and inactive-projection argument for the exact tagged graph, then apply it to the ten cap-439 rows.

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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [444, 665]. Latest KEEP was attempt 137 in lb_minimizers at frozen snapshot snap_0137_adeae94f_9def7e33.
Read the accepted contribution in attempts/attempt_0137_lb_minimizers_extremal_counts/REPORT.md.
Use 156 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0133, harness decision REJECT_NO_GAIN, report attempts/attempt_0133_lb_pair_incidence_shared_pair_masks/REPORT.md
RESULT Explicit (P,D)=(35,50) and (36,48) assignments cover all 18 rounded-cover count tuples at cost 443. Both survive every nonnegative rational combination of the 15 individual binary character-rank inequalities.
DID NOT WORK The initial probe demanded exactly 16 active edges per character. It failed because three-edge paths can attain full rank on four vertices. Independent eight-dimensional complement searches found no splice. A mixed 16-dimensional search succeeded. The first Lean weighted equality needed an explicit pattern match on each weight pair. The scalar audit needed the scanner's fixed 31-read term.
NEXT LEVER Apply the inverse-triple identities of the prescribed pencil to a leaf edge at exact incidence saturation.

Attempt 0130, harness decision REJECT_NO_GAIN, report attempts/attempt_0130_lb_pair_incidence_saturated_leaf_rows/REPORT.md
RESULT Lean verifies three saturation consequences. This helper retains the 443 claim pending the independent inverse-action contradiction.
DID NOT WORK D>P alone gives no guarantee that a leaf direction is a standard input basis vector. The theorem applies to every physical endpoint without this assumption.
NEXT LEVER Use invertibility to test the neighbor shared by three characters selecting the leaf row.

Attempt 0123, harness decision REJECT_NO_GAIN, report attempts/attempt_0123_lb_pair_incidence_spread_tag_rank/REPORT.md
RESULT The kernel classifies every full binary tag detected by all GF(16) left translates as rank one. The verified lower bound is 443.
DID NOT WORK The fixed spread alone admits 65,536 − 4,096 = 61,440 tags. Different translates are required for full rank-one classification.
NEXT LEVER Connect translated full tags to restricted four-bit stars and apply the classifier to each degree-two star's adjacent XOR.
