# Attempt 0208 — Lane `lb_operand_pairs` (`four_cell_pairs`)

- **Created:** 2026-11-28T01:51:00Z
- **Base snapshot:** snap_0146_adeae94f_3968f706
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0208_lb_operand_pairs_four_cell_pairs`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0208_lb_operand_pairs_four_cell_pairs/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0208_lb_operand_pairs_four_cell_pairs/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0208_lb_operand_pairs_four_cell_pairs/work`

## Assigned Single-Lever Task
Partition a product order into intervals in which an operand must remain available. Look for five distinct overlapping obligations with only four cheap cells. Handle recomputation explicitly when lifting any finite obstruction to a valid-program lemma.

## Selected approach
Overlapping operand lifetimes (`disjoint_intervals`)

Selection reason — Attempt 180 used hall_matching and ended REJECT_NO_GAIN. Switch to disjoint_intervals, tried 0 times at lb_score 447 and 1 times across decided experiments.

Previous experiment using this method. Change the mathematical case, lemma, or search neighborhood; identify the difference in your report.
#102 Overlapping operand lifetimes (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0102_lb_operand_pairs_four_cell_pairs/REPORT.md
RESULT Lean proves cost ≥441 for any valid program with five distinct cheap operand directions crossing one instruction cut. All 41 cap-440 projected rows exhaust the Hall budget, but each admits an interval model when only product and arrival counts are retained. The locked candidate remains [440,665].
DID NOT WORK The frozen 665 trace has 81 consecutive cheap-use intervals, zero gaps and peak overlap 4. The classical panel inequality allows 32 of the 41 count rows and assumes classical products. work/row_intervals.py constructs disjoint-path witnesses for all 41 rows, each with peak 4 including initial placement.
NEXT LEVER Use Hall equality to identify which initial operands produce each linear ADD/SUB direction, then constrain the order of those births and uses in the interval model.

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
2026-11-28T01:24:10Z | attempt=0171 | lane=lb_operand_pairs | slug=small_product_tier_visibility | ctrl=447 | cand=447 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Cost ≥447 passes a clean 93-job Lean build. A stronger necessary tier floor removes nine of 32 cap-447 counter rows.
2026-11-28T01:28:14Z | attempt=0178 | lane=lb_operand_pairs | slug=full_rank_degree_four_capacity | ctrl=447 | cand=447 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean verifies the U+1 bound on the joint excess of four full-rank incident tags over any U distinct near characters. This discharges the degree-four refinement 
2026-11-28T01:44:45Z | attempt=0180 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=447 | cand=447 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=A Lean-checked matching compression eliminates 13 of 32 cost-447 rows. With the separately proved small-product visibility filter it leaves 10 of 23 rows at 447
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [447, 665]. Latest KEEP was attempt 146 in lb_minimizers at frozen snapshot snap_0146_adeae94f_3968f706.
Read the accepted contribution in attempts/attempt_0146_lb_minimizers_near_saturation_cost_certificate/REPORT.md.
Use 208 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0180, harness decision REJECT_NO_GAIN, report attempts/attempt_0180_lb_operand_pairs_four_cell_pairs/REPORT.md
RESULT A Lean-checked matching compression eliminates 13 of 32 cost-447 rows. With the separately proved small-product visibility filter it leaves 10 of 23 rows at 447 and 182 of 502 at 448. Candidate LB remains 447.
DID NOT WORK The baseline shared-port graph and the first instruction-bundled version permit all rows at 447. The checked compression leaves the ten visibility-filtered rows with 36 products, zero missed directions and 50 required directions.
NEXT LEVER In the surviving 36-product rows, exploit saturation of the nine-cell paired cover to make sources using address one compete with actual first-add touches of the initial basis directions.

Attempt 0178, harness decision REJECT_NO_GAIN, report attempts/attempt_0178_lb_operand_pairs_full_rank_degree_four_capacity/REPORT.md
RESULT Lean verifies the U+1 bound on the joint excess of four full-rank incident tags over any U distinct near characters. This discharges the degree-four refinement in the Rust count for the cost-447 frontier.
DID NOT WORK Counting two branch units independently for each near character gives 2U. At four near characters this permits eight units where the actual maximum is five.
NEXT LEVER Prove that zero spare incidence forces each degree-four vertex to realize all fifteen character visibilities, then combine four_sum with the program's total failed-leaf budget.

Attempt 0171, harness decision REJECT_NO_GAIN, report attempts/attempt_0171_lb_operand_pairs_small_product_tier_visibility/REPORT.md
RESULT Cost ≥447 passes a clean 93-job Lean build. A stronger necessary tier floor removes nine of 32 cap-447 counter rows.
DID NOT WORK This floor changes only at (0,38), by one. There are still 23 rows at 447, so the stronger tier theorem alone gives the same numeric score.
NEXT LEVER Apply a physical incidence obstruction to the five remaining (P,D,c) profiles and certify that obstruction before using it in a higher cost theorem.
