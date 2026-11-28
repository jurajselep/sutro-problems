# Attempt 0180 — Lane `lb_operand_pairs` (`four_cell_pairs`)

- **Created:** 2026-11-28T01:14:30Z
- **Base snapshot:** snap_0146_adeae94f_3968f706
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0180_lb_operand_pairs_four_cell_pairs`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0180_lb_operand_pairs_four_cell_pairs/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0180_lb_operand_pairs_four_cell_pairs/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0180_lb_operand_pairs_four_cell_pairs/work`

## Assigned Single-Lever Task
Build a bipartite graph between required exact-product operand uses and events capable of supplying them from four cheap cells. Test Hall deficits on the current minimum rows. To claim an unconditional deficit, prove every valid trace yields a matching in the proposed relaxation.

## Selected approach
Operand matching (`hall_matching`)

Selection reason — Attempt 155 used quotient_rank and ended REJECT_NO_GAIN. Switch to hall_matching, tried 0 times at lb_score 447 and 1 times across decided experiments.

Previous experiment using this method. Change the mathematical case, lemma, or search neighborhood; identify the difference in your report.
#82 Operand matching (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0082_lb_operand_pairs_four_cell_pairs/REPORT.md
RESULT Lean proves the unconditional lower bound 439, up from 438. The locked Lean gate on the candidate IR reports UB 665, gap 226 and axioms_ok=true.
DID NOT WORK Anonymous full/cheap matching leaves all 14 cost-438 rows. The exploratory mixed-seed scan did not pass Lean and was superseded by the disjoint-slot cut, which charges no clean-basis touch to quadratic cancellations.
NEXT LEVER Add address-one eligibility to the competing-source graph and test the 50 surviving cost-439 rows.

The latest native lower-bound experiment for this proof is /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0175_lb_native_frontier_character_groups/work/frontier.json. Its surviving direction counts are hypotheses for the next proof.

## Shared Memory Files to Read First
1. `/home/mnau/Projects/sutro-problems/swarm_4x4/CONTRACT.md`
2. `/home/mnau/Projects/sutro-problems/swarm_4x4/BRIEF.md`
3. `/home/mnau/Projects/sutro-problems/swarm_4x4/GAPS.md`
4. `/home/mnau/Projects/sutro-problems/swarm_4x4/BETS.md`
5. `/home/mnau/Projects/sutro-problems/swarm_4x4/DEAD_ENDS.md`
6. `/home/mnau/Projects/sutro-problems/swarm_4x4/PRIOR_ART.md`

## Last 50 Attempts in Lane `lb_operand_pairs`
```text
2026-11-27T20:03:16Z | attempt=0034 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=428 | cand=426 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The candidate Lean theorem raises the universal lower bound from 425 to 426. The locked gate reports LB 426, UB 667, gap 241 and axioms_ok=true.
2026-11-27T20:26:57Z | attempt=0043 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=431 | cand=431 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean proves the universal lower bound 431, up from 430. The locked local gate reports UB 667, gap 236, and axioms_ok=true.
2026-11-27T22:18:02Z | attempt=0056 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=433 | cand=436 | eval=v1.0.0 | decision=KEEP | snapshot=snap_0056_adeae94f_a2c20a9e | bounds=[436, 665] | note=The candidate Lean theorem raises the universal lower bound from 433 to 436. The full locked evaluator reports LB 436, UB 666, gap 230 and axioms_ok=true.
2026-11-27T22:38:19Z | attempt=0064 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=437 | cand=436 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean proves 437 if a direction incurs two four-cell cover charges. All 43 projected cost-436 rows have zero allowance for a repeated or unused charge. The uncon
2026-11-27T22:52:27Z | attempt=0073 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=437 | cand=438 | eval=v1.0.0 | decision=KEEP | snapshot=snap_0073_adeae94f_f19fb804 | bounds=[438, 665] | note=Lean proves the unconditional lower bound 438, up from 437. The full locked evaluator reports LB 438, UB 665, gap 227, with only permitted axioms.
2026-11-27T23:10:58Z | attempt=0082 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=439 | cand=439 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean proves the unconditional lower bound 439, up from 438. The locked Lean gate on the candidate IR reports UB 665, gap 226 and axioms_ok=true.
2026-11-27T23:29:25Z | attempt=0091 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=440 | cand=439 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The retained-prefix quotient-rank probe excludes all ten cost-439 rows. The candidate Lean lower bound is 439 because the finite rank argument still needs a ker
2026-11-27T23:42:03Z | attempt=0102 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=443 | cand=440 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean proves cost ≥441 for any valid program with five distinct cheap operand directions crossing one instruction cut. All 41 cap-440 projected rows exhaust the 
2026-11-27T23:44:17Z | attempt=0109 | lane=lb_operand_pairs | slug=isolated_high_inputs | ctrl=443 | cand=443 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The candidate retains unconditional LB 443 and proves that distinct original inputs cannot have their sole reads at the same ADD or SUB, including when the dest
2026-11-28T00:02:36Z | attempt=0122 | lane=lb_operand_pairs | slug=rounded_integer_covers | ctrl=443 | cand=443 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Two universal Lean lemmas sharpen 10 tier-4/tier-9 constraints on operand covers. They exclude 5 of the 23 cap-443 count tuples from snapshot 100. The certified
2026-11-28T00:11:36Z | attempt=0114 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=443 | cand=443 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The cap-443 re-entry probe excludes two of 23 rows by coupling bounds on the same Hall cover. All 21 remaining rows have zero-charge schedules in the enriched r
2026-11-28T00:21:49Z | attempt=0129 | lane=lb_operand_pairs | slug=leaf_character_inverses | ctrl=443 | cand=443 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean proves that each of the 15 nonzero product tags selects three invertible output forms whose inverse matrices XOR to zero. The certified score in this stand
2026-11-28T00:28:47Z | attempt=0142 | lane=lb_operand_pairs | slug=strict_tier_covers | ctrl=443 | cand=443 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=StrictTierCovers.at_tier and StrictTierCovers.creation_reserve compile for every valid program. The candidate retains the existing certified cost of 443 pending
2026-11-28T00:34:19Z | attempt=0135 | lane=lb_operand_pairs | slug=four_cell_pairs | decision=EVALUATOR_LIMIT | reason=evaluator exceeded its 11G memory limit. systemd recorded oom-kill.
2026-11-28T00:56:03Z | attempt=0147 | lane=lb_operand_pairs | slug=stronger_tier_incidence | ctrl=447 | cand=443 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The stronger field-character floor now holds unconditionally in all three operand-cover and all three creation-reserve inequalities at every positive tier. The 
2026-11-28T01:09:04Z | attempt=0155 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=447 | cand=444 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The anchored quotient-rank scan leaves 4 of 31 snapshot-137 cost-444 rows and 1 of 32 frequent-surplus cost-447 rows. The candidate's certified LB remains 444.
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [447, 665]. Latest KEEP was attempt 146 in lb_minimizers at frozen snapshot snap_0146_adeae94f_3968f706.
Read the accepted contribution in attempts/attempt_0146_lb_minimizers_near_saturation_cost_certificate/REPORT.md.
Use 180 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0155, harness decision REJECT_NO_GAIN, report attempts/attempt_0155_lb_operand_pairs_four_cell_pairs/REPORT.md
RESULT The anchored quotient-rank scan leaves 4 of 31 snapshot-137 cost-444 rows and 1 of 32 frequent-surplus cost-447 rows. The candidate's certified LB remains 444.
DID NOT WORK The uncoupled seventh-write test leaves all 31 snapshot-137 rows. Coupled and anchored-only variants leave 30. Adding the common kernel ranks at the seventh write leaves 21. All 16 cuts leave four. The initial gate replay read a stale cached LB of 443. Rebuilding the candidate LowerBound corrected it to 444.
NEXT LEVER At the fifth permanent write, test whether representing the already available pure quadratic output forces one of the hybrid slots to be reserved explicitly.

Attempt 0147, harness decision REJECT_NO_GAIN, report attempts/attempt_0147_lb_operand_pairs_stronger_tier_incidence/REPORT.md
RESULT The stronger field-character floor now holds unconditionally in all three operand-cover and all three creation-reserve inequalities at every positive tier. The candidate retains the base score of 443.
DID NOT WORK CleanBasis.cover exposes the clean count without the underlying directions. CleanBasis.frequency supplies the duplicate-free list and the four-occurrence proofs needed to apply the stronger cover separately.
NEXT LEVER Combine the new four- and nine-cell inequalities with attempt 146's integer certificate.

Attempt 0135, harness decision EVALUATOR_LIMIT, report attempts/attempt_0135_lb_operand_pairs_four_cell_pairs/REPORT.md
RESULT The address-one typed four-cell Hall probe leaves all tested minimum rows matched. The lower bound remains 443.
DID NOT WORK Restricting primary eligibility to above-one sources does not yield a new deficit on the initial scan.
NEXT LEVER Couple the two arrival tokens to the same supplying instruction before checking the projected rows.
