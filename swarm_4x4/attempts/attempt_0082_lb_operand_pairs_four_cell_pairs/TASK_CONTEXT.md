# Attempt 0082 — Lane `lb_operand_pairs` (`four_cell_pairs`)

- **Created:** 2026-11-27T22:57:42Z
- **Base snapshot:** snap_0073_adeae94f_f19fb804
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0082_lb_operand_pairs_four_cell_pairs`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0082_lb_operand_pairs_four_cell_pairs/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0082_lb_operand_pairs_four_cell_pairs/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0082_lb_operand_pairs_four_cell_pairs/work`

## Assigned Single-Lever Task
Build a bipartite graph between required exact-product operand uses and events capable of supplying them from four cheap cells. Test Hall deficits on the current minimum rows. To claim an unconditional deficit, prove every valid trace yields a matching in the proposed relaxation.

## Selected approach
Operand matching (`hall_matching`)

Selection reason — First registered approach for this lane. Attempt 73 has no registered method.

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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [438, 665]. Latest KEEP was attempt 73 in lb_operand_pairs at frozen snapshot snap_0073_adeae94f_f19fb804.
Read the accepted contribution in attempts/attempt_0073_lb_operand_pairs_four_cell_pairs/REPORT.md.
Use 82 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0073, harness decision KEEP, report attempts/attempt_0073_lb_operand_pairs_four_cell_pairs/REPORT.md
RESULT Lean proves the unconditional lower bound 438, up from 437. The full locked evaluator reports LB 438, UB 665, gap 227, with only permitted axioms.
DID NOT WORK The conditional original-source and address-one partner filters leave seven cost-437 rows. The no-cancellation and combined four-cell filters leave 11 before the nine-cell cover. The first Lean integration omitted the tier-zero two-way read split and failed in omega. Adding the accepted split closes the goal.
NEXT LEVER Test whether the 14 remaining rows force either operand to return after its last cheap copy is overwritten.

Attempt 0064, harness decision REJECT_NO_GAIN, report attempts/attempt_0064_lb_operand_pairs_four_cell_pairs/REPORT.md
RESULT Lean proves 437 if a direction incurs two four-cell cover charges. All 43 projected cost-436 rows have zero allowance for a repeated or unused charge. The unconditional bound remains 436.
DID NOT WORK The conditional nine-cell initial-operand capacity filter retains 13 rows. Adding the conditional address-one source allowance retains seven. Neither supplies a universal contradiction. The initial cache layout failed to resolve CopyChargeCounts. A private symlink overlay of the accepted cache fixed module resolution.
NEXT LEVER Use the tight above-25 budget to reserve all seven reads for first arrivals of original inputs. Then prove the first nontrivial overwrite either loses an initial direction before its required uses or forces a repeated charge.

Attempt 0056, harness decision KEEP, report attempts/attempt_0056_lb_operand_pairs_four_cell_pairs/REPORT.md
RESULT The candidate Lean theorem raises the universal lower bound from 433 to 436. The full locked evaluator reports LB 436, UB 666, gap 230 and axioms_ok=true.
DID NOT WORK Raising T0+M4 alone to 206 left one explicit cost-433 assignment. The old extremal-scan cases frontend rejected --copy-charge. The older installed Lean project cache lacked missed_directions_exact. The accepted attempt-51 cache and the full clean build both passed.
NEXT LEVER Charge repeated above-four reads of a previously covered direction after its last cheap replica is overwritten.
