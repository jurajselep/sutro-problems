# Attempt 0066 — Lane `lb_pair_incidence` (`shared_pair_masks`)

- **Created:** 2026-11-27T22:25:01Z
- **Base snapshot:** snap_0056_adeae94f_a2c20a9e
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0066_lb_pair_incidence_shared_pair_masks`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0066_lb_pair_incidence_shared_pair_masks/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0066_lb_pair_incidence_shared_pair_masks/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0066_lb_pair_incidence_shared_pair_masks/work`

## Assigned Single-Lever Task
Test the provisional saturation condition from attempt 0038 using the native scanner, then bridge its character and rank hypotheses to the exact-product list for all valid programs. A conditional or finite result should name the missing program-level implication.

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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [436, 665]. Latest KEEP was attempt 56 in lb_operand_pairs at frozen snapshot snap_0056_adeae94f_a2c20a9e.
Read the accepted contribution in attempts/attempt_0056_lb_operand_pairs_four_cell_pairs/REPORT.md.
Use 66 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Start with the most recent actionable NEXT LEVER below that is still open at this snapshot. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0058, harness decision REJECT_NO_GAIN, report attempts/attempt_0058_lb_pair_incidence_shared_pair_masks/REPORT.md
RESULT Native replay reproduces 7→0 projected rows at cap 430 and 88→43 projected rows at cap 431 with saturation (43 surviving (row,D) pairs as well). The current cap-433 projection keeps all 29 rows. A strengthened GF(16) rank argument gives P≤35 at saturation on paper and removes 7 of 38 (row,D) pairs at cap 433, with all 29 rows still represented. The certified lower bound is 433.
DID NOT WORK The original saturation cut is automatic on all cap-433 rows, which have P≤36. The strengthened cut excludes (P,D)=(36,48), but those seven rows admit D=49. The scanner's joint flag expands surviving rows by D, so the totals 29 and 38 count different objects.
NEXT LEVER Formalize the inactive-coordinate rank loss for the exact-list adjacency and use it with the component defect bounds to discharge the program-level implication.

Attempt 0044, harness decision REJECT_NO_GAIN, report attempts/attempt_0044_lb_pair_incidence_shared_pair_masks/REPORT.md
RESULT Native saturation eliminates all 7 cap-430 rows. Lean proves that every valid program at cost ≤430 has (P,D)=(38,44) or (39,42), checks the exact-list character and specialization identities, and proves 431 conditional on the graph rank cut. Certified bound remains 430.
DID NOT WORK Omitting saturation leaves seven projected rows at 430. Treating every admissible four-cycle as rank four fails on 60 of 420 cases. A cache-only compile hit stale modules, and the initial scalar omega call required explicit product-count cases.
NEXT LEVER Formalize the weighted adjacency rank and inactive-coordinate projection lemma for the exact tagged graph and use it to discharge lower_bound_431_of_saturation.

Attempt 0038, harness decision REJECT_NO_GAIN, report attempts/attempt_0038_lb_pair_incidence_shared_pair_masks/REPORT.md
RESULT Exact binary pair masks retain the relaxation minimum 425. A GF(16) saturation cut raises the scalar minimum to 426 by a mathematical argument. The integrated Lean bound remains 425.
DID NOT WORK Distinct pairs and exact binary alternating rank still attained 425. The first extension rank bound incorrectly assumed every four-cycle is nonsingular; tags (1,12,1,13) refute it. The revised bound accounts for singular four-cycles by averaging over inactive characters.
NEXT LEVER Kernel-formalize the projection loss bound using an inactive direction set and the singular four-cycle blocks.
