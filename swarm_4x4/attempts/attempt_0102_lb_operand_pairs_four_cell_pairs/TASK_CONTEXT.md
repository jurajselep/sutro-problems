# Attempt 0102 — Lane `lb_operand_pairs` (`four_cell_pairs`)

- **Created:** 2026-11-27T23:30:22Z
- **Base snapshot:** snap_0090_adeae94f_df67752e
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0102_lb_operand_pairs_four_cell_pairs`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0102_lb_operand_pairs_four_cell_pairs/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0102_lb_operand_pairs_four_cell_pairs/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0102_lb_operand_pairs_four_cell_pairs/work`

## Assigned Single-Lever Task
Partition a product order into intervals in which an operand must remain available. Look for five distinct overlapping obligations with only four cheap cells. Handle recomputation explicitly when lifting any finite obstruction to a valid-program lemma.

## Selected approach
Overlapping operand lifetimes (`disjoint_intervals`)

Selection reason — Attempt 91 used quotient_rank and ended REJECT_NO_GAIN. Switch to disjoint_intervals, tried 0 times at lb_score 440 and 0 times across decided experiments.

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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [440, 665]. Latest KEEP was attempt 90 in lb_minimizers at frozen snapshot snap_0090_adeae94f_df67752e.
Read the accepted contribution in attempts/attempt_0090_lb_minimizers_hall_joint_reserve/REPORT.md.
Use 102 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0091, harness decision REJECT_NO_GAIN, report attempts/attempt_0091_lb_operand_pairs_four_cell_pairs/REPORT.md
RESULT The retained-prefix quotient-rank probe excludes all ten cost-439 rows. The candidate Lean lower bound is 439 because the finite rank argument still needs a kernel proof.
DID NOT WORK The initial rank bound and the rectangle-size-only check across all 16 cuts each left all ten rows. The first gate replay loaded a cached UB of 666. Regenerating from candidate IR recovered 665. Attempt 82 matched individual read slots. This experiment uses linear rank and preserves cut-specific prefix coordinates.
NEXT LEVER Prove the panel contraction rank bound over the kernel of the external correction map in Lean, including the two-output equality case.

Attempt 0082, harness decision REJECT_NO_GAIN, report attempts/attempt_0082_lb_operand_pairs_four_cell_pairs/REPORT.md
RESULT Lean proves the unconditional lower bound 439, up from 438. The locked Lean gate on the candidate IR reports UB 665, gap 226 and axioms_ok=true.
DID NOT WORK Anonymous full/cheap matching leaves all 14 cost-438 rows. The exploratory mixed-seed scan did not pass Lean and was superseded by the disjoint-slot cut, which charges no clean-basis touch to quadratic cancellations.
NEXT LEVER Add address-one eligibility to the competing-source graph and test the 50 surviving cost-439 rows.

Attempt 0073, harness decision KEEP, report attempts/attempt_0073_lb_operand_pairs_four_cell_pairs/REPORT.md
RESULT Lean proves the unconditional lower bound 438, up from 437. The full locked evaluator reports LB 438, UB 665, gap 227, with only permitted axioms.
DID NOT WORK The conditional original-source and address-one partner filters leave seven cost-437 rows. The no-cancellation and combined four-cell filters leave 11 before the nine-cell cover. The first Lean integration omitted the tier-zero two-way read split and failed in omega. Adding the accepted split closes the goal.
NEXT LEVER Test whether the 14 remaining rows force either operand to return after its last cheap copy is overwritten.
