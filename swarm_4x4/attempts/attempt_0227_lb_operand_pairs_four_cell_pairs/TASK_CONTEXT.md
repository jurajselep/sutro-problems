# Attempt 0227 — Lane `lb_operand_pairs` (`four_cell_pairs`)

- **Created:** 2026-11-28T02:23:08Z
- **Base snapshot:** snap_0196_adeae94f_479ce782
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0227_lb_operand_pairs_four_cell_pairs`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0227_lb_operand_pairs_four_cell_pairs/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0227_lb_operand_pairs_four_cell_pairs/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0227_lb_operand_pairs_four_cell_pairs/work`

## Assigned Single-Lever Task
Define a potential for an operand that was cheap, lost its last cheap copy, and is required again by an exact product. Charge one later expensive use or an actual re-entry event, then test whether any minimum assignments force this situation.

## Selected approach
Cost of operand re-entry (`reentry_potential`)

Selection reason — Attempt 208 used disjoint_intervals and ended REJECT_NO_GAIN. Switch to reentry_potential, tried 0 times at lb_score 448 and 1 times across decided experiments.

Previous experiment using this method. Change the mathematical case, lemma, or search neighborhood; identify the difference in your report.
#114 Cost of operand re-entry (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0114_lb_operand_pairs_four_cell_pairs/REPORT.md
RESULT The cap-443 re-entry probe excludes two of 23 rows by coupling bounds on the same Hall cover. All 21 remaining rows have zero-charge schedules in the enriched relaxation. The local locked gate remains [443, 665].
DID NOT WORK The initial untagged path construction failed on the 40-product row. The shared-cover test excludes that row and the other positive-frequency row. Per-row greedy basis search exhausted its retries on row 15; reusing one basis per product count and changing coordinates verified all 21 rows. For the 21 survivors, the maximum redundant-token pairs (fo
NEXT LEVER Require the tagged births to be generated from the operands available at the original inputs' mandatory ADD/SUB reads and retest last-copy loss.

The latest native lower-bound experiment for this proof is /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0219_lb_native_frontier_character_groups/work/frontier.json. Its surviving direction counts are hypotheses for the next proof.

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
2026-11-28T02:23:07Z | attempt=0208 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=448 | cand=447 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean proves cost ≥448 whenever disjoint four-cell windows have total crossing deficit ≥2. One six-direction cut or two disjoint five-direction windows suffice. 
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [448, 665]. Latest KEEP was attempt 196 in lb_minimizers at frozen snapshot snap_0196_adeae94f_479ce782.
Read the accepted contribution in attempts/attempt_0196_lb_minimizers_parallel_character_replay/REPORT.md.
Use 227 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0208, harness decision REJECT_NO_GAIN, report attempts/attempt_0208_lb_operand_pairs_four_cell_pairs/REPORT.md
RESULT Lean proves cost ≥448 whenever disjoint four-cell windows have total crossing deficit ≥2. One six-direction cut or two disjoint five-direction windows suffice. The unconditional bound remains 447.
DID NOT WORK Requiring one four-cell return leaves five of 32 rows, or four of 23 with small-product visibility. The frozen physical trace supplies no return. The K4,4 probe assumes a classical panel and does not constrain the low-product families.
NEXT LEVER On the surviving near-frontier operand graphs, force two disjoint overloaded windows after accounting for the slow product endpoints.

Attempt 0180, harness decision REJECT_NO_GAIN, report attempts/attempt_0180_lb_operand_pairs_four_cell_pairs/REPORT.md
RESULT A Lean-checked matching compression eliminates 13 of 32 cost-447 rows. With the separately proved small-product visibility filter it leaves 10 of 23 rows at 447 and 182 of 502 at 448. Candidate LB remains 447.
DID NOT WORK The baseline shared-port graph and the first instruction-bundled version permit all rows at 447. The checked compression leaves the ten visibility-filtered rows with 36 products, zero missed directions and 50 required directions.
NEXT LEVER In the surviving 36-product rows, exploit saturation of the nine-cell paired cover to make sources using address one compete with actual first-add touches of the initial basis directions.

Attempt 0178, harness decision REJECT_NO_GAIN, report attempts/attempt_0178_lb_operand_pairs_full_rank_degree_four_capacity/REPORT.md
RESULT Lean verifies the U+1 bound on the joint excess of four full-rank incident tags over any U distinct near characters. This discharges the degree-four refinement in the Rust count for the cost-447 frontier.
DID NOT WORK Counting two branch units independently for each near character gives 2U. At four near characters this permits eight units where the actual maximum is five.
NEXT LEVER Prove that zero spare incidence forces each degree-four vertex to realize all fifteen character visibilities, then combine four_sum with the program's total failed-leaf budget.
