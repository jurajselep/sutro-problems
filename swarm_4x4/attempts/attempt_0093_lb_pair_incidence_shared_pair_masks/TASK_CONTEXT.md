# Attempt 0093 — Lane `lb_pair_incidence` (`shared_pair_masks`)

- **Created:** 2026-11-27T23:14:34Z
- **Base snapshot:** snap_0089_adeae94f_55cbaa4b
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0093_lb_pair_incidence_shared_pair_masks`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0093_lb_pair_incidence_shared_pair_masks/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0093_lb_pair_incidence_shared_pair_masks/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0093_lb_pair_incidence_shared_pair_masks/work`

## Assigned Single-Lever Task
Target the missing rank implication in the characteristic-two field extension for the exact product list. Specialize one nontrivial family of output coefficients, verify the rank identity exactly, and identify or prove its transfer to arbitrary valid traces.

## Selected approach
Extension-field specialization (`field_specialization`)

Selection reason — Attempt 83 used weighted_characters and ended REJECT_NO_GAIN. Switch to field_specialization, tried 0 times at lb_score 439 and 0 times across decided experiments.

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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [439, 665]. Latest KEEP was attempt 89 in lb_minimizers at frozen snapshot snap_0089_adeae94f_55cbaa4b.
Read the accepted contribution in attempts/attempt_0089_lb_minimizers_replay_joint_dependencies/REPORT.md.
Use 93 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0083, harness decision REJECT_NO_GAIN, report attempts/attempt_0083_lb_pair_incidence_shared_pair_masks/REPORT.md
RESULT All 14 cost-438 scalar minima survive every nonnegative rational combination of the 15 binary character-rank inequalities. Both the projected minimum and the candidate bound are 438. A separate nonuniform GF(16) dual excludes P+D≤84 conditional on a positive inactive-loss certificate.
DID NOT WORK Nonuniform weights on the 15 binary rows exclude 0 of 14 minima. The explicit assignments give rank 32 at the GF(16) specialization where the target pencil has rank 8. The typed program-level saturation integration reached its 115-second compile limit. The initial split Lean cache failed to resolve CharacterCount.olean and a single private cache fixed it. The candidate lower-bound entry point stays at 438.
NEXT LEVER Apply the field-specialization cut to the exact cap-438 saturated list using the weighted losses on components inactive for each character.

Attempt 0074, harness decision REJECT_NO_GAIN, report attempts/attempt_0074_lb_pair_incidence_shared_pair_masks/REPORT.md
RESULT The native 0038 cut removes 7 of 7 cap-430 rows and leaves 43 of 88 at cap 431. At cap 437 all 43 frozen scalar rows survive even if exact saturation is forbidden. The certified candidate stays at 437.
DID NOT WORK The original cut removes zero cap-437 pairs. Forbidding saturation removes the 43 pairs with (P,D)=(36,48), leaving 62 pairs and all 43 rows because every row admits (36,49). The initial split cache lookup failed to find CharacterRows.olean and was fixed with a single private cache tree.
NEXT LEVER Extract ordered components and admissible masks from the exact tagged rows so the checked local image certificates apply to the program's actual graph.

Attempt 0066, harness decision REJECT_NO_GAIN, report attempts/attempt_0066_lb_pair_incidence_shared_pair_masks/REPORT.md
RESULT Native replay gives 7→0 projected rows at cap 430. At cap 436 the 0038 cut removes 7 of 3156 (row,D) pairs and retains all 2213 D-compatible projected rows. Lean proves the binary and specialization bridges and the conditional exact-list cut. The candidate lower-bound score remains 436.
DID NOT WORK The scanner's plain count of 2312 includes 99 rows with empty D intervals. The stronger cut P+D≥85 retains 2996 (row,D) pairs and all compatible rows. The paired scalar model attains 436 with either cut, including D=49,P=36 under the stronger cut.
NEXT LEVER Derive the weighted component image covers from the exact graph's paths and cycles, including their inactive deficient blocks.
