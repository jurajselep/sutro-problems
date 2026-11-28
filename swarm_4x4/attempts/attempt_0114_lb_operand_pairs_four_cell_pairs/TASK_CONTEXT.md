# Attempt 0114 — Lane `lb_operand_pairs` (`four_cell_pairs`)

- **Created:** 2026-11-27T23:53:12Z
- **Base snapshot:** snap_0100_adeae94f_cd402534
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0114_lb_operand_pairs_four_cell_pairs`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0114_lb_operand_pairs_four_cell_pairs/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0114_lb_operand_pairs_four_cell_pairs/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0114_lb_operand_pairs_four_cell_pairs/work`

## Assigned Single-Lever Task
Define a potential for an operand that was cheap, lost its last cheap copy, and is required again by an exact product. Charge one later expensive use or an actual re-entry event, then test whether any minimum assignments force this situation.

## Selected approach
Cost of operand re-entry (`reentry_potential`)

Selection reason — Attempt 102 used disjoint_intervals and ended REJECT_NO_GAIN. Switch to reentry_potential, tried 0 times at lb_score 443 and 0 times across decided experiments.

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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [443, 665]. Latest KEEP was attempt 100 in lb_quadratic_lifetimes at frozen snapshot snap_0100_adeae94f_cd402534.
Read the accepted contribution in attempts/attempt_0100_lb_quadratic_lifetimes_suffix_rank_separator/REPORT.md.
Use 114 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0109, harness decision REJECT_NO_GAIN, report attempts/attempt_0109_lb_operand_pairs_isolated_high_inputs/REPORT.md
RESULT The independent evaluator returned control 443, candidate 443 (REJECT_NO_GAIN). The candidate proves that distinct original inputs cannot have their sole reads at the same ADD or SUB, including when the destination aliases an input.
DID NOT WORK Seven original addresses above 25 force at least seven separate nonmultiplication instructions in the equality case. The projected N4 counter has enough source occurrences in all 23 rows, and it records no co-read labels.
NEXT LEVER Charge each high input's separate mandatory import to a cheap destination that becomes available during the rank-loss suffix, tracking when its previous occupant was last read.

Attempt 0102, harness decision REJECT_NO_GAIN, report attempts/attempt_0102_lb_operand_pairs_four_cell_pairs/REPORT.md
RESULT Lean proves cost ≥441 for any valid program with five distinct cheap operand directions crossing one instruction cut. All 41 cap-440 projected rows exhaust the Hall budget, but each admits an interval model when only product and arrival counts are retained. The locked candidate remains [440,665].
DID NOT WORK The frozen 665 trace has 81 consecutive cheap-use intervals, zero gaps and peak overlap 4. The classical panel inequality allows 32 of the 41 count rows and assumes classical products. work/row_intervals.py constructs disjoint-path witnesses for all 41 rows, each with peak 4 including initial placement.
NEXT LEVER Use Hall equality to identify which initial operands produce each linear ADD/SUB direction, then constrain the order of those births and uses in the interval model.

Attempt 0091, harness decision REJECT_NO_GAIN, report attempts/attempt_0091_lb_operand_pairs_four_cell_pairs/REPORT.md
RESULT The retained-prefix quotient-rank probe excludes all ten cost-439 rows. The candidate Lean lower bound is 439 because the finite rank argument still needs a kernel proof.
DID NOT WORK The initial rank bound and the rectangle-size-only check across all 16 cuts each left all ten rows. The first gate replay loaded a cached UB of 666. Regenerating from candidate IR recovered 665. Attempt 82 matched individual read slots. This experiment uses linear rank and preserves cut-specific prefix coordinates.
NEXT LEVER Prove the panel contraction rank bound over the kernel of the external correction map in Lean, including the two-output equality case.
