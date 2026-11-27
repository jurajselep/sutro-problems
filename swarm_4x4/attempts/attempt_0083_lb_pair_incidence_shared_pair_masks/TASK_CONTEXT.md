# Attempt 0083 — Lane `lb_pair_incidence` (`shared_pair_masks`)

- **Created:** 2026-11-27T22:57:42Z
- **Base snapshot:** snap_0073_adeae94f_f19fb804
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0083_lb_pair_incidence_shared_pair_masks`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0083_lb_pair_incidence_shared_pair_masks/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0083_lb_pair_incidence_shared_pair_masks/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0083_lb_pair_incidence_shared_pair_masks/work`

## Assigned Single-Lever Task
Use exact rational dual multipliers to combine the individual character-rank inequalities with nonuniform weights. Produce a checked integer combination excluding a current minimum or an explicit assignment surviving all multipliers tried.

## Selected approach
Weighted character count (`weighted_characters`)

Selection reason — First registered approach for this lane. Attempt 74 has no registered method.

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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [438, 665]. Latest KEEP was attempt 73 in lb_operand_pairs at frozen snapshot snap_0073_adeae94f_f19fb804.
Read the accepted contribution in attempts/attempt_0073_lb_operand_pairs_four_cell_pairs/REPORT.md.
Use 83 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0074, harness decision REJECT_NO_GAIN, report attempts/attempt_0074_lb_pair_incidence_shared_pair_masks/REPORT.md
RESULT The native 0038 cut removes 7 of 7 cap-430 rows and leaves 43 of 88 at cap 431. At cap 437 all 43 frozen scalar rows survive even if exact saturation is forbidden. The certified candidate stays at 437.
DID NOT WORK The original cut removes zero cap-437 pairs. Forbidding saturation removes the 43 pairs with (P,D)=(36,48), leaving 62 pairs and all 43 rows because every row admits (36,49). The initial split cache lookup failed to find CharacterRows.olean and was fixed with a single private cache tree.
NEXT LEVER Extract ordered components and admissible masks from the exact tagged rows so the checked local image certificates apply to the program's actual graph.

Attempt 0066, harness decision REJECT_NO_GAIN, report attempts/attempt_0066_lb_pair_incidence_shared_pair_masks/REPORT.md
RESULT Native replay gives 7→0 projected rows at cap 430. At cap 436 the 0038 cut removes 7 of 3156 (row,D) pairs and retains all 2213 D-compatible projected rows. Lean proves the binary and specialization bridges and the conditional exact-list cut. The candidate lower-bound score remains 436.
DID NOT WORK The scanner's plain count of 2312 includes 99 rows with empty D intervals. The stronger cut P+D≥85 retains 2996 (row,D) pairs and all compatible rows. The paired scalar model attains 436 with either cut, including D=49,P=36 under the stronger cut.
NEXT LEVER Derive the weighted component image covers from the exact graph's paths and cycles, including their inactive deficient blocks.

Attempt 0058, harness decision REJECT_NO_GAIN, report attempts/attempt_0058_lb_pair_incidence_shared_pair_masks/REPORT.md
RESULT Native replay reproduces 7→0 projected rows at cap 430 and 88→43 projected rows at cap 431 with saturation (43 surviving (row,D) pairs as well). The current cap-433 projection keeps all 29 rows. A strengthened GF(16) rank argument gives P≤35 at saturation on paper and removes 7 of 38 (row,D) pairs at cap 433, with all 29 rows still represented. The certified lower bound is 433.
DID NOT WORK The original saturation cut is automatic on all cap-433 rows, which have P≤36. The strengthened cut excludes (P,D)=(36,48), but those seven rows admit D=49. The scanner's joint flag expands surviving rows by D, so the totals 29 and 38 count different objects.
NEXT LEVER Formalize the inactive-coordinate rank loss for the exact-list adjacency and use it with the component defect bounds to discharge the program-level implication.
