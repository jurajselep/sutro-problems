# Measured Gap Table (`GAPS.md`)

**Date:** 2026-11-27  
The [snapshot ledger](SNAPSHOTS.jsonl) records each certified interval. The historical tables profile the 667 witness against the 378 proof. The newest measurements appear first.

## Snapshot 146

At 00:52:57 UTC on November 28, the independent gate certified **447 ≤ optimum ≤ 665**. The first 24-hour window started at 433–666. Its gap has fallen from 233 to 218. The accepted proof counts the extra incidences that frequent multiplication operands force at both address tiers. The 665 upper bound has a scored program witness. [Frozen proof](snapshots/snap_0146_adeae94f_3968f706/lean/Matmul4x4/LowerBound.lean) · [Program witness](snapshots/snap_0146_adeae94f_3968f706/best_4x4.ir)

To certify 448 the team must connect the actual product graph, its low-dimensional null space and the five finite eliminations to a universal program-cost theorem. Lean has locally checked the physical character factorization, the exact inverse functional, the existence and uniqueness of a null vector at support size 33, and the bound on failures in its component. The remaining work is to sum these inequalities on one physical graph and verify the five finite eliminations. The native experiment and independent replay agree on the five zero counts. [Proof dependencies and experiment](attempts/attempt_0165_lb_pair_incidence_near_character_leaf_capacity/work/argument.md) · [Independent audit](attempts/attempt_0166_lb_minimizers_independent_exception_catalogue/work/AUDIT.md)

## Snapshot 143

At 00:43 UTC the independent verifier accepted **445 ≤ optimum ≤ 665**. The strict physical operand count applies at both the four-cell and nine-cell tiers. Its integer certificate rules out every program of cost 444. [Accepted proof](snapshots/snap_0143_adeae94f_1271ba8f/lean/Matmul4x4/LowerBound.lean)

The latest frontier experiment tests whether all fifteen character graphs can use the same physical operands. At cost 447, 32 tuples satisfy the 447 proof's projection and 23 survive its additional small-product visibility condition. Those 23 fall into five physical count families. Two independent implementations exclude every family under the proposed graph conditions. At 448, 21 of 502 tuples survive. The program-to-graph bridge and the finite count proof are still needed for a certified increase to 448. [Rust experiment](attempts/attempt_0165_lb_pair_incidence_near_character_leaf_capacity/work/frontier.rs) · [Cap sweep](attempts/attempt_0165_lb_pair_incidence_near_character_leaf_capacity/work/caps.json) · [Mathematical argument](attempts/attempt_0165_lb_pair_incidence_near_character_leaf_capacity/work/argument.md)

## Snapshot 137

At 00:32 UTC on November 28 the independent evaluator accepted **444 ≤ optimum ≤ 665**. The wave's relaxation-audit worker combined the rounded covers with the inverse-character obstruction on the actual multiplication operands. The two cuts together exclude every cost-443 count tuple. [Frozen lower bound](snapshots/snap_0137_adeae94f_9def7e33/lean/Matmul4x4/LowerBound.lean) · [Worker report](attempts/attempt_0137_lb_minimizers_extremal_counts/REPORT.md)

Attempt 146 additionally charges the operand directions that appear frequently. The resulting program-level cost theorem compiles at 447. Its exact integer projection has no survivors through 446 and 32 at 447. Extending the model with the separately proved visibility case for up to 38 products leaves 23 at 447. The two projections agree on the first feasible cost. [Program-level proof](attempts/attempt_0146_lb_minimizers_near_saturation_cost_certificate/candidate/lean/Matmul4x4/LowerBound.lean) · [Exact and extended projections](scripts/joint_reserve_frequent_surplus_benchmark.json)

## Strict operand incidence at snapshot 100

Lean proves that a list of essential products spanning all sixteen outputs, with more covering operand directions than product slots, requires at least 121 when the number of directions is added to twice the number of slots. Equality at 120 would create a direction used once. For its row tag, the other operand must pair to one with three inverse images. Two of those images add to the third over the binary field, so the three pairings cannot all equal one. This excludes both product-and-direction pairs at cost 443. [Checked theorem](attempts/attempt_0128_lb_pair_incidence_inverse_leaf_exclusion/candidate/lean/Matmul4x4/Proofs/StrictIncidence.lean) · [Lean axiom audit](attempts/attempt_0128_lb_pair_incidence_inverse_leaf_exclusion/work/strict_audit.log)

| Total cost cap | Rounded cover tuples | Strict cover tuples |
| --- | ---: | ---: |
| 443 | 18 | 0 |
| 444 | 305 | 0 |
| 445 | 2,635 | 38 |

Rust and CP-SAT agree on every surviving tuple. The 38 tuples constrain aggregate read counts. Realizing one would require an instruction trace. Attempts 131 and 143 connect the counter exclusions at 443 and 444 to the universal read-cost statement. The snapshot ledger governs the certified interval. [Tier inequalities](attempts/attempt_0142_lb_operand_pairs_strict_tier_covers/candidate/lean/Matmul4x4/Proofs/StrictTierCovers.lean) · [Rust and CP-SAT measurements](scripts/joint_reserve_strict_incidence_benchmark.json)

## Snapshot 100

On November 27 at 23:37 UTC the independent gate certified **443 ≤ optimum ≤ 665**, a gap of 222. Attempt 100 located the last instruction boundary where the remaining quadratic-free reads span all 32 input directions. At that cut, 32 input coordinates and four contracted output coordinates must come from the live cells and at most one new product. Thus at least 35 cells must supply values. At most 25 can have addresses 1 through 25, forcing at least ten reads above address 25 in every valid program. [Accepted theorem](snapshots/snap_0100_adeae94f_cd402534/lean/Matmul4x4/Proofs/RankLossResult.lean) · [Attempt 100 report](attempts/attempt_0100_lb_quadratic_lifetimes_suffix_rank_separator/REPORT.md)

| Cost cap | Tuples after the proved ten-read bound | Tuples if eleven were proved |
| --- | ---: | ---: |
| 441 | 0 | 0 |
| 442 | 0 | 0 |
| 443 | 23 | 0 |
| 444 | 466 | 23 |

The table applies snapshot 99's joint Hall and final-write conditions to the complete Rust projection, then filters the column for reads above 25. At cap 444 this gives 443 tuples with ten such reads and 23 with eleven. A proof of an eleventh read would gain exactly one point in this projection. At cap 443 the Rust executable took a median 1.45 ms, and CP-SAT took 59.26 ms. [Matched tuple hashes and timings](scripts/joint_reserve_rank_loss_benchmark.json) · [Measured runs through 443](attempts/attempt_0099_lb_minimizers_hall_two_final_cuts/work/intersection.log) · [Joint predicates](attempts/attempt_0099_lb_minimizers_hall_two_final_cuts/work/intersection.py) · [Rust scanner](scripts/joint_reserve.rs)

**Current blocker.** A cost-443 program would have exactly ten reads above address 25. Equality in the rank-loss argument requires exactly 35 live cells there, with all 25 cheap cells live. Each of the ten high cells must supply its value once in the suffix or at exit, leaving zero high reads before the boundary. The frozen 665 witness reaches 35 live cells before instruction 4 and has zero earlier high reads. At that point only 24 cheap cells are live and 11 high cells are live. Its suffix and exits together use 20 high reads. The next probe follows untouched high-address inputs across the cut to see whether all the equalities can hold at once. [Witness IR](snapshots/snap_0100_adeae94f_cd402534/best_4x4.ir) · [Cut replay](attempts/attempt_0098_lb_quadratic_lifetimes_terminal_span/work/rank_loss_cut.py) · [Measured cuts](attempts/attempt_0098_lb_quadratic_lifetimes_terminal_span/work/rank_loss_cut.log)

Attempt 109 checked an additional restriction on these 23 tuples. If two distinct original inputs are each read only once, they cannot share the same addition or subtraction. Under the proposed equality case, the seven original inputs above 25 therefore require separate nonmultiplication instructions. The current projection has room for all seven in every tuple. A stronger counting argument would have to charge where the resulting values live or which later operations use them. [Lean lemma](attempts/attempt_0109_lb_operand_pairs_isolated_high_inputs/candidate/lean/Matmul4x4/Proofs/OneShotPair.lean) · [Attempt and independent decision](attempts/attempt_0109_lb_operand_pairs_isolated_high_inputs/REPORT.md)

Attempt 111 replayed 332 rank drops across twelve valid schedules. In the 667 program, instructions 20, 23, 41 and 45 all have projected width 35 and zero prior reads above 25. A pair of width-35 cuts alone therefore cannot force an intervening high-address read. In the 665 program the projected width reaches 41 at instruction 14. [Trace-specific cut measurements](attempts/attempt_0111_lb_quadratic_lifetimes_multi_cut_annihilator/work/cuts.csv) · [Conditional argument and scope](attempts/attempt_0111_lb_quadratic_lifetimes_multi_cut_annihilator/work/conditional.md)

Attempt 103 gives a separate route through the operand counts. Its two proposed parity exclusions would remove 21 of the 23 cost-443 tuples. The remaining two have 36 and 40 product slots. The graph inequalities needed to certify those exclusions remain open. [Projection replay](attempts/attempt_0103_lb_pair_incidence_shared_pair_masks/work/frontier_443.py) · [Parity argument](attempts/attempt_0103_lb_pair_incidence_shared_pair_masks/work/parity_argument.md)

Attempt 122 tightened the projection without changing the certified cost. Each integer cover must independently meet the rounded operand-incidence bound. The tier-four and tier-nine tests, including the reserve needed for high-rank creations, remove five tuples, including both exceptions left by the proposed parity argument. Among the 18 survivors, nine require 35 products with exactly 50 distinct directions, and nine require 36 with exactly 48. Proving the two parity exclusions for the actual program graph would rule out cost 443. [Rounded covers theorem](attempts/attempt_0122_lb_operand_pairs_rounded_integer_covers/candidate/lean/Matmul4x4/Proofs/RoundedCovers.lean) · [All 23 tuples with individual checks](attempts/attempt_0122_lb_operand_pairs_rounded_integer_covers/work/rounded_rows.json)

Attempt 112 narrowed the range for high-address reads alone. Every valid program needs at least ten reads above address 25. A symbolically checked 1038-cost program uses thirteen, including zero exit reads. Ten read original inputs and three read partial sums. This gives **10 ≤ minimum high-address reads ≤ 13** across all valid programs. The 665 witness optimizes total read cost. [Thirteen-read witness](attempts/attempt_0112_lb_cheap_eviction_high_read_counterexample/work/best_r25.ir) · [Counted reads](attempts/attempt_0112_lb_cheap_eviction_high_read_counterexample/work/witness.json)

## Snapshot 99

On November 27 at 23:32 UTC the gate certified **441 ≤ optimum ≤ 665**, a gap of 224. Attempt 99 combined the four- and nine-cell operand covers with the final-write interval from attempt 92. At cap 440 the four-cell cover alone leaves 41 tuples. Adding the nine-cell cover leaves 17, while adding the final-write interval instead leaves four. Enforcing all three leaves zero. [Frozen proof](snapshots/snap_0099_adeae94f_cdc758c2/lean/Matmul4x4/LowerBound.lean) · [Measured intersections](attempts/attempt_0099_lb_minimizers_hall_two_final_cuts/work/intersection.log)

At cap 441 all 23 surviving tuples require exactly eight reads above address 25. Twelve use 35 essential products, ten use 36, and one uses 40. This identifies the cost of strengthening the read bound in that projection. Raising it to nine would exclude cap 441 and leave 23 tuples at 442. Raising it to ten would also exclude 442 and leave 23 at 443. [Attempt 99 report](attempts/attempt_0099_lb_minimizers_hall_two_final_cuts/REPORT.md) · [Rust and CP-SAT comparison](scripts/joint_reserve_two_final_benchmark.json) · [Projection script](attempts/attempt_0099_lb_minimizers_hall_two_final_cuts/work/intersection.py)

## Snapshot 90

On November 27 at 23:17 UTC the gate certified **440 ≤ optimum ≤ 665**, a gap of 225. Attempt 90 integrated the four-cell Hall operand-cover argument from attempt 82 into snapshot 89's joint proof. It excludes every cost-439 tuple. [Accepted proof](snapshots/snap_0090_adeae94f_df67752e/lean/Matmul4x4/LowerBound.lean) · [Attempt 90 report](attempts/attempt_0090_lb_minimizers_hall_joint_reserve/REPORT.md)

| Cost cap | Complete tuples after the four-cell Hall condition | Tuples with R16 + R25 ≥ 29 |
| --- | ---: | ---: |
| 439 | 0 | 0 |
| 440 | 41 | 0 |
| 441 | 616 | 82 |

R16 and R25 count reads above addresses 16 and 25. All 41 cost-440 tuples have R16=20 and R25=8. Proving a sum of at least 29 for every valid program would therefore gain exactly one unit in this projection. The direct Rust executable enumerated cap 440 in a median 1.03 ms over 15 runs. The independent CP-SAT enumeration with the four-cell Hall predicate took 189.01 ms over three runs and produced the same tuple set. [Benchmark and tuple hashes](scripts/joint_hall_benchmark.json) · [Reference predicate](scripts/benchmark_joint_reserve.py)

An exploratory nine-cell Hall condition retained 17 of the 41 tuples at 440. Each has N4=28 and 35 or 36 essential products. The next probe tracks the identities of four-cell sources charged for nine-cell arrivals. Snapshot 99 later incorporated the nine-cell condition alongside the final-write interval. [Intersection and all 17 tuples](attempts/attempt_0090_lb_minimizers_hall_joint_reserve/work/intersection.log) · [Scope and next step](attempts/attempt_0090_lb_minimizers_hall_joint_reserve/REPORT.md)

## Snapshot 89

On November 27 at 23:02 UTC the clean gate certified **439 ≤ optimum ≤ 665**, a gap of 226. Attempt 89 rebuilt the combined residency and operand-count proof with its source dependencies. Its nine-cell exit-or-spill condition rules out the remaining cost-438 rows from snapshot 73. [Frozen proof](snapshots/snap_0089_adeae94f_55cbaa4b/lean/Matmul4x4/LowerBound.lean) · [Attempt 89 report](attempts/attempt_0089_lb_minimizers_replay_joint_dependencies/REPORT.md)

The Rust scan and an independent CP-SAT enumeration agreed on every tuple at caps 437 through 441. At 438 both returned zero tuples. At 439 both returned ten complete tuples, each with exactly 20 reads above address 16 and eight reads above address 25. At 440 they returned 223 tuples. For cap 439 the Rust executable took a median 1.04 ms over 15 runs and CP-SAT took 21.68 ms over three runs. These timings include starting the executable for Rust and invoking the in-process solver for CP-SAT. [Benchmark and tuple hashes](scripts/joint_reserve_benchmark.json) · [Timing method](scripts/benchmark_joint_reserve.py) · [CP-SAT model](attempts/attempt_0080_lb_minimizers_joint_reserve_cancellations/work/joint_439.py) · [Ten tuples](attempts/attempt_0080_lb_minimizers_joint_reserve_cancellations/work/joint_439.log)

**Question at snapshot 89.** Can both counts occur together in an actual program? A universal proof that their sum is at least 29 would exclude all ten tuples. At cap 440, 203 tuples have sum 28 and the remaining 20 have sum 29. Adding that inequality alone would therefore gain exactly one unit in this projection. At cap 441 the counts for sums 28, 29 and 30 are 1,733, 406 and 30. These counts can be replayed with `scripts/extremal-scan joint-reserve cases CAP` from the swarm directory. The proposed probe tracks the last two unread inputs in the sixteen-cell argument and the position of the extra read above address 25. The certified result at that snapshot was 439. [Next probe](attempts/attempt_0089_lb_minimizers_replay_joint_dependencies/REPORT.md)

## Snapshot 73

On November 27 at 22:52 UTC the gate certified **438 ≤ optimum ≤ 665**, a gap of 227. Attempt 73 combined simultaneous multiplication-operand counts across the full memory and four cheapest cells with the quadratic cancellation reserve and the nine-cell cover. [Frozen proof](snapshots/snap_0073_adeae94f_f19fb804/lean/Matmul4x4/LowerBound.lean) · [Frozen program](snapshots/snap_0073_adeae94f_f19fb804/best_4x4.ir)

| Side | Measured limit | Remaining question | Evidence |
| --- | --- | --- | --- |
| Lower | The joint projection has zero rows at cost 437 and 14 at 438. | Could all required operands still be read after the last cheap copy of one is overwritten? The 14 rows contain counts only. | [Enumeration](attempts/attempt_0073_lb_operand_pairs_four_cell_pairs/work/joint_probe.log) · [Attempt 73 report](attempts/attempt_0073_lb_operand_pairs_four_cell_pairs/REPORT.md) |
| Upper | The frozen program spends 226 on multiplications, 262 on additions, 126 on copies and 51 at exit. Seven seeds and 310 exact fixed-trace colorings reached 665. | Two schedules tie 665 with different copy costs. Can both tier-one captures share a later B[3,0] read? | [Attempt 75 run metrics](attempts/attempt_0075_ub_outer_tempering_incumbent_tempering/work/run_metrics.tsv) · [Search scope](attempts/attempt_0075_ub_outer_tempering_incumbent_tempering/REPORT.md) |
| Upper | Four pinned windows excluded cost 664. Four wider windows and three active-tier windows returned UNKNOWN at 664. | Wider route and schedule choices remain open. | [Attempt 79 report](attempts/attempt_0079_ub_outer_schedule_joint_panel_order/REPORT.md) |

## First gains in the 24-hour run

Attempts 56 and 60 tightened the interval to **436–665**, a 229-unit gap. The proof charges the sources needed to introduce a new multiplication operand into the cheapest four cells, accounting for reads already charged to other operations. The 665 program keeps overlapping copies of one input across different products. Subsequent waves use the latest entry in the snapshot ledger. [Frozen proof and program](snapshots/snap_0056_adeae94f_a2c20a9e) · [Schedule search](attempts/attempt_0060_ub_paired_routes_joint_copy_slots/REPORT.md)

## Snapshot 51

The shared evaluator verified 433 ≤ optimum ≤ 666. The gap fell from 237 to 233 units this wave. The lower proof charges copies of isolated input directions at the four- and nine-cell thresholds. The Rust count relaxation admits 29 aggregate rows at 433 and none at 432. The later proof in attempt 56 excludes every cost-433 execution. [Certified snapshot](snapshots/snap_0051_ee3356cc_94a34d28/lean/Matmul4x4/LowerBound.lean)

## The 666 program

The native search in attempt 48 changed the contraction order and the placement of copies on a second, independently found 667 program. The evaluator verified 64 multiplications, 48 additions and 24 copies. Both seven-tier and eight-tier optimal colorings of its fixed trace give 666.

| Read cost | Independent 667 seed | 666 witness | Change |
| --- | ---: | ---: | ---: |
| Multiplication | 222 | 228 | +6 |
| Addition | 267 | 262 | −5 |
| Copy | 126 | 125 | −1 |
| Exit | 52 | 51 | −1 |
| **Total** | **667** | **666** | **−1** |

[Witness](snapshots/snap_0048_ee3356cc_4a5b4db6/best_4x4.ir) · [Search and verification](attempts/attempt_0048_ub_outer_tempering_outer_667_tempering/REPORT.md)

## Part 1: Upper Bound (`UB`) Stage Breakdown on `best_667.ir` (Score = `667`)

Every instruction/exit read in `best_667.ir` (64 `mul`, 48 `add`, 20 `copy`, 16 `exit`, 260 total reads, max address `37`):

| Stage | Current Cost (`best_667`) | Comparison value | Stage Gap | Mechanism Where Slack Lives |
| --- | ---: | ---: | ---: | --- |
| Fixed-SSA Address Coloring | `667` | `667` (HiGHS exact MILP) | `0` | Coloring is already exact for `best_667`'s fixed SSA trace; gains require changing trace/trees/copies/order |
| `mul` operand reads (128 reads) | `319` (`2.492`/read) | `239` (measured in `attempt_0015` `fam_outer_k`!) | `80` | Dual-staged `k`-outer panels reach `mul=239` & `exit=54`, but trade `+88` on `add` (`266` vs `178`) keeping 16 sums live |
| `add` operand reads (96 reads) | `178` (`1.854`/read) | `144` (`48 × (1+2)` distinct-src floor) | `34` | `best_667` uses `16/16` left-linear chains (`0/16` `(2+2)` balanced trees!); parked partial sums reread at tiers 3–5 |
| `copy` source reads (20 reads) | `102` (`5.100`/read) | `~75` (if fewer/cheaper splits) | `~27` | 1 read spills to addr `37` (tier 7, cost 7, peak live = 37 vs tier-6 cap 36!); multi-hop relays barely explored |
| `exit` output reads (16 reads) | `68` (`4.250`/read) | `50` (addrs `1..16` packed) | `18` | Early-completed row-0/row-1 outputs sit in tiers 5–6 (`34,35,36,29,27,26,17,18`) until exit |

## Part 2: Lower Bound (`LB`) Exact Abel Tier Decomposition (`cost = ∑_{t≥0} R_{>t²}`)

For every valid program, cost is the sum over all square thresholds of the reads above each threshold. The 667 witness uses addresses through 37, so exactly the seven thresholds shown contribute.

| Read threshold | 667 witness | Standalone lower bound from the snapshot 17 lemmas | Source of the bound |
| --- | ---: | ---: | --- |
| Above 0 | 260 | 140 | At least 60 multiplication-operand reads, 64 quadratic reads and 16 exit reads |
| Above 1 | 182 | 77 | At least 30 multiplication-operand reads, 32 quadratic reads and 15 exit reads |
| Above 4 | 104 | 44 | Input-arrival cut |
| Above 9 | 67 | 34 | Input-arrival cut |
| Above 16 | 38 | 20 | Input-arrival cut |
| Above 25 | 15 | 7 | Initially at least seven inputs lie above address 25 |
| Above 36 | 1 | 0 | The witness uses address 37 |

These individual estimates sum to 322. The historical 378 proof uses additional inequalities that couple read counts across tiers. The proof files under the accepted snapshot identify the full set of constraints.

## What tightened the proof after 378

- **379.** Splitting at five and thirteen completed outputs forces `3 N₄ + M₄ + QNZ₄ ≥ 89`. Attempt 19 independently reached the same bound using a three-output split.
- **385.** If an input is never read by a nonmultiplication instruction, four essential products share its input direction and at least 29 further products remain. Otherwise all 32 input addresses contribute nonmultiplication reads.
- **388.** A trace with exactly 30 essential products needs 60 distinct operand directions. At least 28 must be created from the 32 initial inputs. Counting those operations gives a floor of 180 operand reads in that branch.
- **400.** Fifteen full-rank combinations of the outputs each require 32 active directions. Counting appearances of the same direction across those combinations proves `D + 2P ≥ 120` for an operand cover of size `D` and `P` essential products. Combining this with the creation and address-tier inequalities raises the universal bound.
- **403.** An untouched input direction participates in at least four products. Its limited number of appearances across the fifteen combinations strengthens the inequality to `480 + 5c ≤ 4D + 8P`, where `c` counts the untouched directions.
- **423.** Keep two lists of available operand directions. One begins with the 32 inputs, the other with the four lowest-address cells. A new linear form extends both lists. A copy can extend the second, and a product reading an operand above address four pays to reach it. Charging both lists across every valid trace yields the 423 lower bound. The integer relaxation still permits 41 essential products, eight costly multiplication-operand reads above four, and one quadratic-nonzero read above four.
- **Upper-bound search.** The independent outer-product witness fell from 678 to 671 and then to 670. Attempt 20 found a restricted dual bound of 667 on each of 160 schedule trials around the incumbent. Attempt 29 found a different 667 program that pays one more unit for product reads and one fewer for exit reads. These neighborhood results depend on the arithmetic order and allowed copy placements.
- **425.** Charging a low-rank quadratic read for each essential product, in addition to the 32 high-rank reads, raised the lower bound by two. The relaxation admits a 38-product assignment with 70 quadratic reads. [Checked proof](snapshots/snap_0032_7bf91daf_54b92a2d/lean/Matmul4x4/LowerBound.lean)

## Eight-role experiment

The independent outer-product program moved from 670 to 667. It spends 222 on multiplication reads, 267 on addition reads, 126 on copies and 52 at exit. Its fixed-trace allocation attained 667 across seven and eight address tiers. This trace and the incumbent have different arithmetic schedules. [New 667 program](attempts/attempt_0040_ub_outer_schedule_early_output/work/best_early_outer.ir)

The native count search reproduces all seven projected rows at cost 430 under the exact-product, residency and operand-charge conditions. Adding the provisional saturation condition eliminates these seven. Its implication for arbitrary programs remains open. The reference and native implementations printed identical ordered output in 112 cap/flag comparisons. [Paired timings and output hashes](scripts/extremal_benchmark.json)
