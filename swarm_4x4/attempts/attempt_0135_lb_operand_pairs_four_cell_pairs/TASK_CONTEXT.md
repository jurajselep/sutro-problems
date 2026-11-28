# Attempt 0135 — Lane `lb_operand_pairs` (`four_cell_pairs`)

- **Created:** 2026-11-28T00:11:38Z
- **Base snapshot:** snap_0100_adeae94f_cd402534
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0135_lb_operand_pairs_four_cell_pairs`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0135_lb_operand_pairs_four_cell_pairs/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0135_lb_operand_pairs_four_cell_pairs/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0135_lb_operand_pairs_four_cell_pairs/work`

## Assigned Single-Lever Task
Build a bipartite graph between required exact-product operand uses and events capable of supplying them from four cheap cells. Test Hall deficits on the current minimum rows. To claim an unconditional deficit, prove every valid trace yields a matching in the proposed relaxation.

## Selected approach
Operand matching (`hall_matching`)

Selection reason — Attempt 114 used reentry_potential and ended REJECT_NO_GAIN. Switch to hall_matching, tried 0 times at lb_score 443 and 1 times across decided experiments.

Previous experiment using this method. Change the mathematical case, lemma, or search neighborhood; identify the difference in your report.
#82 Operand matching (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0082_lb_operand_pairs_four_cell_pairs/REPORT.md
RESULT Lean proves the unconditional lower bound 439, up from 438. The locked Lean gate on the candidate IR reports UB 665, gap 226 and axioms_ok=true.
DID NOT WORK Anonymous full/cheap matching leaves all 14 cost-438 rows. The exploratory mixed-seed scan did not pass Lean and was superseded by the disjoint-slot cut, which charges no clean-basis touch to quadratic cancellations.
NEXT LEVER Add address-one eligibility to the competing-source graph and test the 50 surviving cost-439 rows.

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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [443, 665]. Latest KEEP was attempt 100 in lb_quadratic_lifetimes at frozen snapshot snap_0100_adeae94f_cd402534.
Read the accepted contribution in attempts/attempt_0100_lb_quadratic_lifetimes_suffix_rank_separator/REPORT.md.
Use 135 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0114, harness decision REJECT_NO_GAIN, report attempts/attempt_0114_lb_operand_pairs_four_cell_pairs/REPORT.md
RESULT The cap-443 re-entry probe excludes two of 23 rows by coupling bounds on the same Hall cover. All 21 remaining rows have zero-charge schedules in the enriched relaxation. The local locked gate remains [443, 665].
DID NOT WORK The initial untagged path construction failed on the 40-product row. The shared-cover test excludes that row and the other positive-frequency row. Per-row greedy basis search exhausted its retries on row 15; reusing one basis per product count and changing coordinates verified all 21 rows. For the 21 survivors, the maximum redundant-token pairs (four, nine) are (0,0) in 15 rows, (1,0) in five, and (1,1) in one.
NEXT LEVER Require the tagged births to be generated from the operands available at the original inputs' mandatory ADD/SUB reads and retest last-copy loss.

Attempt 0122, harness decision REJECT_NO_GAIN, report attempts/attempt_0122_lb_operand_pairs_rounded_integer_covers/REPORT.md
RESULT Two universal Lean lemmas sharpen 10 tier-4/tier-9 constraints on operand covers. They exclude 5 of the 23 cap-443 count tuples from snapshot 100. The certified lower bound remains 443.
DID NOT WORK Paired 4- and 9-cell covers remove zero cap-443 rows alone. The rounded creation charges do not remove any additional cap-443 rows. Nine slots of each of (c,P,D)=(0,35,50),(0,36,48) survive all ten constraints.
NEXT LEVER Formalize #103's parity support cycle saturation at P=35 and P=36. Given that bridge, the unconditional cover cuts and conditional parity argument jointly eliminate the entire cost-443 scalar relaxation.

Attempt 0109, harness decision REJECT_NO_GAIN, report attempts/attempt_0109_lb_operand_pairs_isolated_high_inputs/REPORT.md
RESULT The independent evaluator returned control 443, candidate 443 (REJECT_NO_GAIN). The candidate proves that distinct original inputs cannot have their sole reads at the same ADD or SUB, including when the destination aliases an input.
DID NOT WORK Seven original addresses above 25 force at least seven separate nonmultiplication instructions in the equality case. The projected N4 counter has enough source occurrences in all 23 rows, and it records no co-read labels.
NEXT LEVER Charge each high input's separate mandatory import to a cheap destination that becomes available during the rank-loss suffix, tracking when its previous occupant was last read.
