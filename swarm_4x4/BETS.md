# Ranked Portfolio of Bets (`BETS.md`)

Ranked by `(Expected Gain × Probability) / Cost`. Every funded bet has an explicit kill rule.

## Current research priorities

These questions come from measured limits of a particular proof or program. Each card names its source attempt and snapshot. The dashboard retires a card when the corresponding proof or program changes. The attempt ledger records formal decisions.

```text
BET LB-42   Can distance-four component codes rule out every program of cost 452?
BOTTLENECK  The short 452 proof passed the unchanged clean evaluator in 89.14 seconds. At the next cap, component and leaf inequalities reduced 836,678 direction assignments to 20 in three families. The finite class-packing model excludes all three.
MECHANISM   In each coordinate class count both ports and distinct directions. Shorten the distance-four code on repeated column types and pack radius-one Hamming balls after puncturing. At most two spare ports are available across the partition.
EXPECTED    An unconditional 453 theorem by mapping all physical cost-452 programs to the bounded classes in 668/work/ComponentDimensionCuts.lean.
PROBE       Run 668/work/frontier.py, coupled.py, code_bounds.py and check_dimensions.py. The three families require 58, 57 and 46 directions against 46, 46 and 44 available. Prove the shortening and packing implications for actual ports and formalize coverage of the cap.
KILL RULE   A physical exception to the proposed local bound invalidates that cut. Preserve its class and generator matrix. Numerical exclusion alone cannot promote 453.
OWNER       attempt/668
SNAPSHOT    snap_0617_69f8b429_15edbb36
MEASUREMENT attempts/attempt_0668_lb_frontier_453_exact_leaf_and_component_screen_at_the_next_cap/work/independent.json
STATUS      open

BET UB-22   Which change in arithmetic order or dataflow can beat 664 after optimal copy placement?
BOTTLENECK  For the exact ordered arithmetic DAG of the 664 incumbent, the 887-byte price certificate in 652 gives 664 even with arbitrary numbers of copies, overlapping replicas and an unlimited bucket for addresses costing seven or more.
MECHANISM   Cache the exact single-value lower bounds by birth and use times. Screen different arithmetic orders before spending time routing copies or exact-coloring a program. Different price lists can be combined by taking the maximum of their certified lower bounds.
EXPECTED    A change in arithmetic with a verified whole-program score below 664.
PROBE       Run 652/work/replay.py for the independently implemented certificate. Its first screen tested 119,019 distinct orders at 20,882/s. The lowest single-price bound was 647; the best of the 32 exact-colored shortlisted traces cost 680.
KILL RULE   Retire pure copy changes on this ordered incumbent. Keep searching different orders or graphs when their proved lower bound permits a gain.
OWNER       attempt/652
SNAPSHOT    snap_0617_69f8b429_15edbb36
MEASUREMENT attempts/attempt_0652_ub_joint_replication_flexible_copies_on_a_fixed_arithmetic_order/work/replay.json
STATUS      open

BET LB-41   Can the cost-449 physical programs be mapped into the already refuted endpoint models?
BOTTLENECK  The eight low-product integer profiles now have checkable exclusions. The last, 36 products and mask 1738, has an independently replayed LRAT certificate. A finite-model result still needs a Lean implication from physical traces.
MECHANISM   For the hard 36-product H1738 case, attempt 649 replayed a 163-row contradiction using no selector ranks, no tag checksums and no global edge total. Attempt 645 proves two tag-inventory equations and the inverse-label stub balance on the same physical product graph. Derive the degree-one/two shape, selector spectrum and admissible physical labels needed by these rows.
EXPECTED    A physical-to-model theorem that reuses the finite refutation. Certifying 450 requires coverage of every cost-449 profile, including the profiles outside this hard case.
PROBE       Run 649/work/replay_subset.py to rebuild and check the 163 selected rows. Match each remaining row family to a physical theorem and track other profiles separately. For the smaller 205-row certificate, run 649/work/replay_package.py. Its 961,492-byte XZ proof reuses and renumbers the original proof dependencies.
KILL RULE   Record any physical graph violating a proposed row. Repeat a solved arithmetic search only when testing a substantially smaller proof or faster verification.
OWNER       attempt/649
SNAPSHOT    snap_0607_69f8b429_475e3c7b
MEASUREMENT attempts/attempt_0649_lb_structural_core_remove_rank_and_checksum_obligations_from_h1738/work/row-families.json
STATUS      open
```

```text
BET LB-40   Can a shared affine arithmetic interpreter certify both 449 and the next cost in less source and less kernel time?
BOTTLENECK  Attempt 627 has 1,646 weighted contradiction leaves but only 641 distinct normalized certificates. The clean proof is smaller, while the measured gate time increased relative to 604.
MECHANISM   Prove the soundness of one interpreter for weighted integer inequalities, share normalized certificates across contexts, and finish each arithmetic contradiction by checking coefficient vectors.
EXPECTED    A clean certified bound of at least 449 with fewer transitive lines and compressed bytes and a shorter clean runtime. A new bound still requires every physical case.
PROBE       Start from the checked proof in attempt 627. Compare the transitive source and clean gates against 604 and 627. Screen structural changes on distinct certificates before running the complete locked gate.
KILL RULE   Discard any certificate whose integer coefficients or import closure cannot be checked independently. Retain verified tradeoffs with their measurements.
OWNER       attempt/627
SNAPSHOT    snap_0607_69f8b429_475e3c7b
MEASUREMENT attempts/attempt_0627_lb_short_proof_structural_certificate_interpreter/work/footprints.jsonl
STATUS      open

BET UB-21   Can a mixed tensor schedule preserve the cheap accesses that a whole-tensor permutation loses?
BOTTLENECK  Across 1,572,864 whole-program candidates from 626 the best direct cost was 799 and the polished cost was 678. The certified incumbent costs 664.
MECHANISM   Search independently permuted blocks or bilinear decompositions, then eliminate dominated replica placements with tier-aware allocation.
EXPECTED    A complete independent symbolic check and a Lean upper certificate for any candidate below 664.
PROBE       Compare matched budgets across different global seeds. Record unique generated schedules, elapsed time, complete symbolic checks, and native trajectory steps separately.
KILL RULE   A family whose rigorously optimistic read cost already exceeds the incumbent needs no additional layout search.
OWNER       attempt/626
SNAPSHOT    snap_0607_69f8b429_475e3c7b
MEASUREMENT attempts/attempt_0626_ub_tensor_duals_cyclic_duality_whole_program_batch/work/full.txt
STATUS      open
```

```text
BET LB-39   Can the cost-449 arithmetic and physical exclusions be replayed in Lean to prove 450?
BOTTLENECK  The unmodified evaluator accepted 449 in attempt 602. The external scan for cost 449 has no surviving configuration. Its physical reductions and solver proofs still need an end-to-end Lean proof from a valid program.
MECHANISM   Attempt 590 gives the arithmetic frontier. Attempt 601 crosses it with degree partitions and selector masks. Attempt 606 inverts the local occupancies. Attempt 609 supplies 118 integer separating inequalities and 58 infeasible paired branch models. Attempt 613 proves the leafless exclusion from each valid program and raises the universal incidence floor to 121. Attempt 615 supplies independently checkable sparse bounds and integer splits for the branch models.
EXPECTED    A kernel-checked proof that no valid cost-449 program exists would certify 450.
PROBE       Use 613 for the leafless graph and its cost-independent read-tier cuts. Build the cap-449 physical endpoint census for the other 85 profiles. Connect its rows to the inequalities in 615/work/integer-models.jsonl.gz. Use 615/work/verified.json to identify any remaining integer proof gaps, and handle the eight low-product models separately.
KILL RULE   A valid physical counterexample refutes the numerical exclusion. An integral witness to a relaxation requires refining that model. A timeout leaves a case open.
OWNER       attempt/609
SNAPSHOT    snap_0602_adeae94f_475e3c7b
MEASUREMENT attempts/attempt_0609_lb_floor449_basis_endpoints_pair_the_two_39_product_bases/work/summary.json
STATUS      open

BET LB-38   Can a finite Lean checker exclude the endpoint lists that any cost-448 program must supply?
BOTTLENECK  In attempt 570, PhysicalEndpointCensus.of_program proves the entire reduction to lists of pairs of four-bit labels from one physical trace. Its proof uses the existing four profiles and counts both ends of each product. The remaining obstruction contains no program, graph or matrix variables.
MECHANISM   Use Admissible.shape, leaf_count, floor, local_bits and even_ends to replay the 627 integer inequalities and 31 binary parity certificates from attempt 567. SaturatedLeafCoverage.necessary gives an inexpensive leaf test that rejects 22,800 of 38,220 assignments in independent enumeration.
EXPECTED    An unconditional proof that Admissible is empty discharges cost_ge_449_of_exclusion and gives a lower bound of 449.
PROBE       Continue from the complete 570 candidate. First check one whole four-exception profile. Use the existing exact Python checker for differential tests and compare mask conventions at every step.
KILL RULE   If an admissible endpoint list survives despite the certificates, save its four-bit labels and the precise failed hypothesis. Retire each verified profile as its Lean theorem is obtained.
OWNER       attempt/570
SNAPSHOT    snap_0196_adeae94f_479ce782
MEASUREMENT attempts/attempt_0570_lb_incident_matching_physical_matching_parity/candidate/lean/Matmul4x4/Proofs/PhysicalEndpointCensus.lean
STATUS      verifying (the proof in 582 discharged all four profiles. Independent evaluation exceeded its 11 GiB ceiling. Attempt 602 sorted the quadruples and fit in memory. The final 604 candidate passed the unchanged clean evaluator in 99.50 seconds at 8.9 GiB. Its replicated promotion is pending.)

BET LB-37   Can the exact endpoint exclusions in attempt 567 be replayed on every physical cost-448 program in Lean?
BOTTLENECK  Exact arithmetic excludes every assignment in the four profiles of attempt 540. The scorer needs an unconditional Lean theorem connecting a valid physical trace to the checked counts.
MECHANISM   At an occupied vertex of a selector with support 32, the diagonal of the inverse identity gives an odd number of selected product ends. Each edge has a common four-bit inverse label at its two ends. The certificate checks leaf and degree-two counts across all selectors.
EXPECTED    A proof covering all four cases would raise the certified lower bound to 449.
PROBE       Start from SaturatedIncidence.diagonal in 567 and JointDualCycle.inverse_columns in 565. Replay the 627 integer and 31 parity certificates in the kernel. Match their coordinate conventions to the physical row list from 540. The standard-library checker covers all 38,220 assignments.
KILL RULE   If one checker hypothesis fails on the actual physical row list, isolate and archive the counterexample before using the exclusion. Retire this finite search once its physical proof is certified.
OWNER       attempt/567
SNAPSHOT    snap_0196_adeae94f_479ce782
MEASUREMENT attempts/attempt_0567_lb_component_catalogue_shared_exception_path_cover/work/argument.md
STATUS      superseded by LB-38 (attempt 570 proved the physical reduction)

BET LB-36   Can the first reads after the forced multiplication exclude the remaining cost-448 profiles?
BOTTLENECK  Attempt 540 joined the suffix matching obligation to the same physical product list and cut used by the read-budget proof. All four aggregate profiles still have feasible assignments.
MECHANISM   Order the first suffix reads of the untouched original inputs. Charge a character-active product touching one of those inputs to its first physical read, tracking when a single multiplication can serve two obligations.
EXPECTED    Excluding all four profiles, with a proof that every valid cost-448 program belongs to one of them, would raise the certified lower bound to 449.
PROBE       Start from the four saved Z3 witnesses and enumerate admissible first-use orders under the same prefix and suffix counters. Replay each proposed charge on the scored 665, 686 and 1018 controls before lifting it to Lean.
KILL RULE   If an admissible order meets all four profiles' budgets, save the orders and retire this counting argument. Report partial exclusions by profile.
OWNER       attempt/540
SNAPSHOT    snap_0196_adeae94f_479ce782
MEASUREMENT attempts/attempt_0540_lb_minimizers_extremal_counts/work/cut_probe.json
STATUS      open (four aggregate profiles survive the preceding probe)

BET UB-16   Can reordering a multiplication and an addition open a cheaper schedule join?
BOTTLENECK  A single additional ADD between archived prefix and suffix computations attained 665 in attempt 555. It checked 9,009,383 eligible operand pairs across 1,089,028 seam states, allowing the destination to reuse a consumed source.
MECHANISM   Move a multiplication across a partial-sum addition at the join. Allow the intermediate product to occupy a fresh tier even when the archive has no cut with that live-value layout. Account for the lifetime and reads of the intermediate, the two source operations, and the exits.
EXPECTED    A physical witness of cost at most 664 advances the upper bound.
PROBE       Start from the cost-665 addition witness and graph distances in attempts 548 and 555. Price the two instruction orders with explicit overwritten cells. Emit the cheapest feasible complete trace and replay it with the canonical scorer.
KILL RULE   If both orders have a verified floor of 665 throughout the chosen neighborhood, record its exact endpoints and switch arithmetic decompositions.
OWNER       attempt/555
SNAPSHOT    snap_0196_adeae94f_479ce782
MEASUREMENT attempts/attempt_0555_ub_archive_addition_form_partial_sum_at_cut/work/result-24740.json
STATUS      open (single-addition search finished)

BET UB-15   Can a different addition at the join between two archived schedules save a read?
BOTTLENECK  Attempts 546 and 548 found a minimum of 665 for the tested single-join and multiple-join constructions. Attempts 550 and 552 allowed an address-tier move, a dropped value, or a fork. Attempt 553 then deleted unused prefix producers before choosing a join. Its best reconstructed score was 665 across 1,022,823 prefix and address cases.
MECHANISM   Construct a partial sum required by the suffix from two disjoint partial sums of the same output already present in the prefix. The old and new cuts can then have different arithmetic values. Charge both operand reads and choose a destination that the remaining live values can spare.
EXPECTED    A complete, symbolically valid program scoring 664 or less would improve the upper bound. The archived graphs supply shortest prefix and suffix costs for pricing a proposed join.
PROBE       Enumerate one new ADD at a cut, first allowing its destination to overwrite a consumed source. Reconstruct the full IR and canonically score any promising path. Reuse the graph and physical replay in attempts 548 and 550.
KILL RULE   If all matched ADDs cost at least 665, preserve the closest pair of partial sums and switch to a different arithmetic identity or order.
OWNER       attempt/553
SNAPSHOT    snap_0196_adeae94f_479ce782
MEASUREMENT attempts/attempt_0553_ub_archive_pruning_price_dead_producers/work/result-24740.json
STATUS      closed (attempt 555 reconstructed a minimum of 665 in the specified graph)

BET LB-34   Will the integrated cost-448 proof pass independent verification?
BOTTLENECK  Every valid program at cost 447 or below has one of five physical endpoint profiles. Lean checked that none can realize all fifteen character matrices on the same tagged products. The full candidate is queued for the independent clean-build evaluator.
MECHANISM   Attempts 187 and 188 counted failed degree-one endpoints over the same matrices. Attempt 189 certified all 1,941 possible exceptional-character sets. Attempt 191 applied the finite cuts to physical operands. Attempt 190 combined these with the integer classification and proved the universal bound.
EXPECTED    A passing candidate raises the certified lower bound from 447 to 448. The Rust screen for the next point leaves 21 of 502 rows.
PROBE       Check the full theorem against the frozen control in the normal independent gate. Search the 21 next-cost rows for endpoint tags that cannot be paired across the two ends of each product.
KILL RULE   A failed clean replay leaves the score at 447. Retain any graph satisfying a proposed next-cost cut as a positive control.
OWNER       attempt/190
SNAPSHOT    snap_0146_adeae94f_3968f706
MEASUREMENT attempts/attempt_0190_lb_minimizers_five_physical_families/work/axioms.log
STATUS      open (unconditional proof checked locally, independent promotion pending)

BET LB-35   Can a valid program cost exactly 448?
BOTTLENECK  The first Rust screen leaves 21 of 502 rows. A shared-endpoint census reduces them to six rows with ten character patterns. Both the all-matrix failure count and independent saturated-star parity search exclude those patterns experimentally. The remaining work is a kernel-checkable certificate covering every local case.
MECHANISM   Attempt 193 preserves the local witnesses and exact arithmetic certificates. Attempt 197 adds a parity equation at each saturated vertex and matches both endpoint tags and inverse functionals. Attempt 198 supplies an independent global count using 20,160 invertible matrices. Lean checks that every program has a common sixteen-bit tag per product across all pencils.
EXPECTED    A complete replay of either route and the cap-448 counter classification would raise the lower bound to 449.
PROBE       Certify the finite star census, start with the five eligible tags admitting at most 21 of the 22 required leaves in the 37-product case. Use the Walsh identity in attempt 201 and the rank-one inverse-pairing counts in attempt 200. Preserve the positive 38-product local witness when testing new constraints.
KILL RULE   If an admissible program contradicts a necessary condition, discard that exclusion and retain its witness. All six rows remain part of the certified frontier until the complete proof passes the evaluator.
OWNER       attempt/193
SNAPSHOT    snap_0146_adeae94f_3968f706
MEASUREMENT attempts/attempt_0193_lb_pair_incidence_paired_endpoint_census/work/summary.json
STATUS      open (two independent experimental exclusions, full program proof in progress)

BET LB-33   Which of the remaining 447-cost count tuples can a real instruction trace realize?
BOTTLENECK  Lean locally checks 447 using the fifteen invertible character forms, five excess incidences and read-tier costs. The predicate used for this cost proof leaves 32 tuples at 447. A separate model using the additional visibility condition for at most 38 products leaves 23. All 23 require exactly ten reads above address 25.
MECHANISM   Test the joint budgets for addresses above 16 and above 25 on the same trace. Separately test the 40-product case with seven characters that ignore the leaves. Integrate only the inequalities derived from a valid program.
EXPECTED    Excluding the full current frontier would prove at least 448. A numerical exclusion awaits its universal proof.
PROBE       Replay the 32 tuples in the frequent-surplus Rust mode. Derive the 23-tuple subset under the additional character condition, then measure which cases each new inequality removes.
KILL RULE   Record any valid program contradicting the proposed joint high-read cut. A surviving count tuple leaves that projection open.
OWNER       attempt/146
SNAPSHOT    snap_0137_adeae94f_9def7e33
MEASUREMENT scripts/joint_reserve_frequent_surplus_benchmark.json
STATUS      open (444 certified, complete 445 and 447 proofs locally checked, independent checks queued)

BET LB-32   What is the lowest remaining cost after the strict operand count?
BOTTLENECK  Attempt 128 proved that any spanning list of P products covered by D directions with D greater than P has D + 2P at least 121. This rules out both surviving cost-443 counts. Charging that extra unit in each tier leaves zero tuples at cost 444 and 38 at cost 445 in two independent enumerators.
MECHANISM   Connect the verified operand inequality and the four- and nine-cell read budgets to a kernel-checked integer certificate for the total cost.
EXPECTED    A complete cost proof would raise the certified lower bound from 443 to 445.
PROBE       Independently check attempt 131 at 444 and attempt 143 at 445. Trace the 38 survivors at 445 to the character supports and high-address reads.
KILL RULE   If an actual program violates a proposed tier inequality, retain the program and withdraw that inequality. A failed proof build leaves the official interval at the last independently accepted snapshot.
OWNER       attempt/143
SNAPSHOT    snap_0100_adeae94f_cd402534
STATUS      open (the operand theorem and the per-tier lemmas compile; total-cost integration in progress)

BET LB-31   Can the parity proof rule out the last two product-and-direction counts?
BOTTLENECK  Rounding the two operand covers separately removes five of the 23 cost-443 tuples. Nine remaining tuples require 35 products with 50 distinct operand directions, and nine require 36 products with 48 directions. Attempt 103 has a proposed mathematical exclusion for each pair. Its Lean theorem still needs the hypotheses about components of the actual operand graph.
MECHANISM   Connect the tagged product list for a valid program to the cycle and path inequalities, then combine those inequalities with the rounded covers.
EXPECTED    Proof of both exclusions would remove all 18 tuples and raise the certified lower bound to at least 444.
PROBE       Start with the 36-product case. Derive the projection loss and cycle-vertex budget from the actual tagged graph and feed them to ParitySupport.cap_pairs. Check the 35-product equality case separately.
KILL RULE   An admissible tagged graph that violates a required component inequality refutes that proof step. Retain its exact tags and incidence counts.
OWNER       attempt/122
SNAPSHOT    snap_0100_adeae94f_cd402534
MEASUREMENT scripts/joint_reserve_rounded_covers_benchmark.json
STATUS      open (18 tuples and two outstanding parity exclusions)

BET LB-29   Can all 25 cheap cells be live with exactly ten high-address reads at the rank-loss cut?
BOTTLENECK  All 23 cost-443 tuples have exactly ten reads above address 25. Equality at the critical boundary requires 35 live cells, with all 25 cheap cells occupied, zero earlier high-address reads and one later read per high live cell. The 665 program uses 20 high reads. A different valid program costs 1038 overall and uses 13 high reads: ten original inputs and three partial sums.
MECHANISM   Track which untouched high-address inputs can supply the contracted output directions and which later operations need their values again.
EXPECTED    A universal eleventh read above address 25 would exclude all 23 tuples at 443. The same projection still has 23 tuples at 444 with eleven such reads.
PROBE       Under the 25-cheap, ten-high equality conditions, test whether the incoming values force one earlier high read or one repeated later read. Compare the proposed implication against the fourth instruction of the frozen 665 program.
KILL RULE   A valid program with exactly ten total reads above address 25 refutes the proposed universal eleventh read. Record which of the cut equalities it satisfies.
OWNER       attempt/100
SNAPSHOT    snap_0100_adeae94f_cd402534
MEASUREMENT scripts/joint_reserve_rank_loss_benchmark.json
STATUS      open (23 count tuples at 443)

BET LB-30   Can the exact parity argument and a repeated-input bound cover all 23 tuples?
BOTTLENECK  Attempt 103 proposed exclusions for 35 products with exactly 50 distinct operand directions and 36 products with exactly 48. They apply to 21 of the current 23 tuples if proved. The other two have one or four frequent original directions.
MECHANISM   Complete the kernel proof of the weighted component inequality, then use repeated original directions to charge the remaining two cases.
EXPECTED    Removing all 23 would raise the lower bound to at least 444.
PROBE       Replay attempt 103's frontier_443.py. Test one shared read-count inequality on the two remaining rows, which have 36 and 40 essential products.
KILL RULE   A surviving tuple keeps the 443 frontier open. A failed graph lemma retires only its proposed proof.
OWNER       attempt/103
SNAPSHOT    snap_0100_adeae94f_cd402534
STATUS      superseded (the rounded covers from attempt 122 exclude both exceptional tuples)

BET UB-13   Can two tier-one captures share a later B[3,0] read?
BOTTLENECK  Seven native runs tried 79,502,475 valid proposals, including repeated schedules. Exact coloring of 310 distinct fixed traces gave a best score of 665. Two changed programs reached 665 with different addition and copy costs.
MECHANISM   Couple both tier-one copy captures with a later read in the last B[3,0] stage.
EXPECTED    A verified complete program at 664 would improve the upper bound by one.
PROBE       Start from the tie with multiplication, addition, copy and exit costs of 226, 265, 123 and 51. Score the complete changed program.
KILL RULE   A bounded run ending at 665 closes that set of seeds and copy choices. Record exact costs and tested scope.
OWNER       attempt/75
SNAPSHOT    snap_0070_adeae94f_684dbab9
STATUS      open (measured on the 665 witness)

BET UB-14   Can two adjacent outputs both merge early and reach 664?
BOTTLENECK  Attempt 79 proved that four pinned schedule windows exclude 664. Four wider windows and three windows with flexible cost tiers returned UNKNOWN. One changed schedule with an early C[1,2] merge tied 665.
MECHANISM   Allow the C[2,2] reduction to merge early alongside C[1,2] and adjust the late reads sharing their A inputs.
EXPECTED    A complete verified program scoring 664 would lower the upper bound by one.
PROBE       Start from the early C[1,2] merge and change both the neighboring output tree and the two late reads served by the second A copy.
KILL RULE   Record the best checked program and which tested windows exhausted their finite domains or timed out.
OWNER       attempt/79
SNAPSHOT    snap_0070_adeae94f_684dbab9
STATUS      open (seven wider cutoffs remain undecided)
```

[Attempt 100 report](attempts/attempt_0100_lb_quadratic_lifetimes_suffix_rank_separator/REPORT.md) · [Frozen rank-loss read theorem](snapshots/snap_0100_adeae94f_cd402534/lean/Matmul4x4/Proofs/RankLossResult.lean) · [Measured 665 cut](attempts/attempt_0098_lb_quadratic_lifetimes_terminal_span/work/rank_loss_cut.log) · [Independent Rust and CP-SAT counts](scripts/joint_reserve_rank_loss_benchmark.json) · [Attempt 75 timings](attempts/attempt_0075_ub_outer_tempering_incumbent_tempering/work/run_metrics.tsv) · [Attempt 75 scope and checks](attempts/attempt_0075_ub_outer_tempering_incumbent_tempering/REPORT.md) · [Attempt 79 windows](attempts/attempt_0079_ub_outer_schedule_joint_panel_order/REPORT.md)

## Historical research priorities

```text
BET LB-28   Can the rank-loss cut force ten reads above address 25?
BOTTLENECK  The 23 cost-441 tuples in the joint Hall and final-write projection all have eight reads above 25. The rank-loss replay found at least 35 live values in each of four tested programs.
MECHANISM   Prove that every valid program has a last full-rank suffix and construct one separating functional for the later reads.
EXPECTED    A universal ten-read bound would exclude every tuple at 441 and 442.
PROBE       Apply the checked suffix replay at the critical boundary and run the full gate.
KILL RULE   Retain the checked bound or record the first unproved arbitrary-trace implication.
OWNER       attempt/99
SNAPSHOT    snap_0099_adeae94f_cdc758c2
MEASUREMENT scripts/joint_reserve_two_final_benchmark.json
STATUS      kept (attempt 100 proved ten reads and raised the certified lower bound to 443)

BET LB-27   Can 20 reads above address 16 and eight above address 25 occur together at cost 440?
BOTTLENECK  The four-cell Hall bound excludes all ten cost-439 tuples. Its Rust projection leaves 41 tuples at 440, all with R16=20 and R25=8. At cap 441, 82 of 616 tuples have a sum of at least 29. The count tuples omit operand identity and read order.
MECHANISM   Test whether the last two unread inputs at the sixteen-cell cut force another read above address 16 or 25.
EXPECTED    A universal proof of R16 + R25 ≥ 29 would exclude all 41 tuples and leave 82 at 441. That would gain one unit in this projection.
PROBE       Test the paired read counts against a valid program. An exploratory nine-cell Hall condition narrows the 41 tuples to 17. Track which four-cell source pays for each nine-cell arrival in those 17.
KILL RULE   A valid trace attaining both read counts refutes that proposed universal inequality. A chronology for some projected counts alone does not establish a valid program.
OWNER       attempt/90
SNAPSHOT    snap_0090_adeae94f_df67752e
MEASUREMENT scripts/joint_hall_benchmark.json
STATUS      superseded (attempt 99 excludes all cost-440 tuples with both Hall covers and a final-write interval)

BET LB-26   Must reads above addresses 16 and 25 total at least 29?
BOTTLENECK  Rust and independent CP-SAT enumeration agree on all ten cost-439 count tuples. Every tuple has exactly 20 reads above address 16 (R16) and 8 above address 25 (R25). Their sum is 28 in all ten rows. At cap 440, 20 of 223 rows have sum 29. Whether a valid program can attain both minimum counts remains open.
MECHANISM   Track when the reads above address 25 occur relative to the last two unread inputs in the sixteen-cell argument.
EXPECTED    A Lean proof that R16 + R25 ≥ 29 for all valid programs would close cost 439. It would leave 20 count tuples at 440, gaining exactly one unit in this projection.
PROBE       Test whether R16 + R25 ≥ 29 follows from the order of those input reads. Check the proposed inequality against valid traces before attempting a universal proof.
KILL RULE   A valid trace with R16=20 and R25=8 refutes this proposed universal cut. Retain the measured tuples for other refinements.
OWNER       attempt/89
SNAPSHOT    snap_0089_adeae94f_55cbaa4b
MEASUREMENT scripts/joint_reserve_benchmark.json
STATUS      superseded (attempt 90 excluded every cost-439 tuple with its four-cell Hall bound)

BET LB-25   Do all 14 cost-438 rows survive a cheap-cell overwrite?
BOTTLENECK  Attempt 73 rules out every cost-437 count row. The joint constraints leave 14 rows at 438. Their counts omit when a particular multiplication operand last occupied a cheap cell.
MECHANISM   Track the last cheap copy of each exact product operand across overwrites.
EXPECTED    Excluding all 14 rows in a universal proof would raise the lower bound.
PROBE       Test the overwrite condition on the 14 remaining rows and check its hypotheses against a valid trace.
KILL RULE   A valid trace contradicting the proposed overwrite rule ends that rule.
OWNER       attempt/73
SNAPSHOT    snap_0073_adeae94f_f19fb804
STATUS      superseded (the joint proof in attempt 89 excludes every cost-438 row)

BET LB-24   Can all 433-cost counts occur in the same instruction trace?
BOTTLENECK  The copy-charge counter retains 29 projected rows at cost 433. Each row omits operand identity and the time at which a cheap cell is occupied.
MECHANISM   Charge copies and first additions to their actual instruction and tier. Preserve the same exact product list in both inequalities.
EXPECTED    A stronger universal lower bound if all minimum assignments are excluded.
PROBE       Test whether the last cheap copy in each of the surviving rows can precede its first required product. Compare any new inequality against a complete program before formalizing it.
KILL RULE   End the probe when a certified candidate or a surviving count assignment with its exact hypotheses is available.
OWNER       attempt/51
STATUS      kept (attempt 56 excluded all cost-433 executions and proved 436)

BET UB-12   Which arithmetic reorder can take the 666 program to 665?
BOTTLENECK  For the 666 witness, attempt 52 certifies that the arithmetic order attains at least 666 with one live copy of each value, even with arbitrary copy placement.
MECHANISM   Exchange two disjoint blocks in one proposal so the reduction in lifetime of one partial sum can pay for the other move.
EXPECTED    An emitted witness at 665 would lower the upper bound by one.
PROBE       Screen paired block rotations in Rust, then exactly allocate the lowest-cost survivors.
KILL RULE   After the bounded run, record the number screened, exact costs and best concrete witness.
OWNER       attempt/54
STATUS      superseded (attempts 60 and 62 found different 665 witnesses)

BET LB-22   Does the saturation condition hold for every valid program?
BOTTLENECK  Seven projected count rows survive the checked conditions at cost 430. The extra saturation condition removes all seven in the finite scan. The existing proof covers only the scalar reduction and four-cycle calculations.
MECHANISM   Tie each exact product's operand directions to the field-extension rank constraint for an arbitrary valid trace.
EXPECTED    A proof of the missing implication could exclude cost 430. The conditional scan admits rows at 431.
PROBE       Replay the native 430 search with and without the saturation flag, then isolate the unrestricted program-to-rank lemma.
KILL RULE   A valid trace contradicting the implication closes this particular condition.
OWNER       attempt/38
STATUS      historical (attempt 38 measured cap 430, since excluded by the certified proof)

BET LB-21   Which intermediate pays the single quadratic read above four?
BOTTLENECK  The integrated integer model admits a 430 assignment with 39 essential products, ten multiplication-operand reads above address four, and one quadratic read above four. Its timestamps and intermediate values are unspecified.
MECHANISM   Follow that single quadratic read over the permanent-output writes and locate the partial output consuming it.
EXPECTED    A stronger universal result requires excluding every surviving minimum by a program-level argument.
PROBE       Enumerate the residual counts in the native finite scan and test a lifetime constraint against valid traces before formalization.
KILL RULE   A feasible minimum for the refined scope closes that particular constraint.
OWNER       attempt/42
STATUS      investigated (cost 430 excluded by the joint proof)

BET UB-11   Can the independent 667 outer-product schedule improve?
BOTTLENECK  The outer-product program reached 667 after changing the final reduction trees and product order. Searches over one ending at a time tied 667.
MECHANISM   Optimize finalization for C[2,2] and C[3,0] jointly with their competing final-k products.
EXPECTED    A valid complete program scoring 666 or less narrows the interval.
PROBE       Search a finite window at the two finalizations, then rescore emitted programs with the canonical checker.
KILL RULE   A closed window at 667 ends only that window; a timeout leaves its optimum open.
OWNER       attempt/40
STATUS      kept (666 in attempt 48)

BET LB-19   Can the tier-one proof charge each essential product?
BOTTLENECK  The 425 relaxation permits 38 essential products and 32 quadratic reads above address one. The existing tier-one theorem counts a narrower set of products than the operand-cover argument.
MECHANISM   Use the same backward liveness definition for the operand cover and the quadratic-read potential.
EXPECTED    The proposed tier-one inequality projects 428 in the integer relaxation.
PROBE       Prove the operand-cover and untouched-direction estimates for the exact product list, then check the combined certificate.
KILL RULE   End the ten-minute probe with a checked theorem or the first unproved implication.
OWNER       attempt/33
STATUS      kept (428, after the exact product list was used in both estimates)

BET LB-20   Can an optimal count assignment fit four physical cells?
BOTTLENECK  A 425 assignment uses 14 multiplication-operand reads above address four and zero quadratic reads there. The totals omit the relative times of product uses and permanent output writes.
MECHANISM   Track operand co-residence and the first permanent output occupying a cheap cell across a chronological cut.
EXPECTED    A strict proof improvement if every minimum assignment violates that cut.
PROBE       Enumerate the minimum assignments, then check which are excluded by the four-cell chronology.
KILL RULE   An explicit feasible minimum for the refined constraints ends that version of the cut.
OWNER       attempt/34
STATUS      evaluated (the component proofs each reached 426 from 425; integrator attempts 41 and 42 combine them with the exact-product proof)

BET LB-18   Can the extreme four-cell read counts coexist in one schedule?
BOTTLENECK  The four-cell integer relaxation admits 41 essential products, eight multiplication reads above address four, and just one quadratic-nonzero read there. Its counts do not track which intermediate must still be live at each product.
MECHANISM   Couple the fresh-operand count to operand lifetimes between successive products.
EXPECTED    Excluding all minimum-cost assignments could strengthen the universal proof.
PROBE       Trace one extremal assignment through a first overwrite or an output-finalization cut and identify a forced additional read.
KILL RULE   A chronological witness satisfying the proposed constraints ends that specific refinement.
OWNER       attempt/31
STATUS      superseded (the 425 proof already excludes every 423-point assignment)

BET UB-10   Can two moving products share a cheaper capture schedule?
BOTTLENECK  A changed reduction tree ties 667 by trading one extra multiplication-read unit for one cheaper exit-read unit. Joint rerouting produced 670 on the separate outer seed.
MECHANISM   Choose two trees, the product positions and their input-copy slots together.
EXPECTED    A complete valid witness costing 666 would move the upper bound by one unit.
PROBE       Use a small joint panel with flexible copy slots and measure its entire program against the 667 control.
KILL RULE   An exhausted panel with a lower bound of 667 closes only that choice of panel and route set.
OWNER       attempt/29
STATUS      explored (paired routing did not beat 667 in this wave)

BET LB-17   Can four cheap cells supply all the required operand directions?
BOTTLENECK  The full-memory proof counts at most 32 initial directions as free. Only four inputs begin in the cheapest four cells. A product using another direction must get it through a write or a more expensive read.
MECHANISM   Count the directions available across all cells and across the four cheapest cells, charging copies and expensive multiplication reads to the second count.
EXPECTED    The restricted relaxation projects 417 when the four-cell inequality is added.
PROBE       Certify the second count for arbitrary valid programs and recompute the integer minimum.
KILL RULE   End this final funded proof probe after ten minutes and report the strongest kernel-checked result.
OWNER       attempt/31
STATUS      kept (423, with the frequency and four-cell constraints)

BET LB-15   Which repeated operands force additional reads?
BOTTLENECK  The incidence relaxation reaches 400 with 37 essential products. It gives each operand a budget based on multiplicity, even when an untouched input can appear in only fifteen output combinations.
MECHANISM   Charge the unused appearances of a repeated untouched operand against the total read budget.
EXPECTED    The single-input refinement projects a lower bound of 403 if proved.
PROBE       Minimize the two branch costs and establish the tighter count in Lean.
KILL RULE   End at ten minutes or a feasible mathematical counterexample.
OWNER       attempt/30
STATUS      kept (403)

BET LB-16   When must the program overwrite a cheap input cell?
BOTTLENECK  An extremal relaxation places four untouched inputs in the four cheapest cells and charges zero multiplication reads above them. A tier count alone does not explain how each input gets its four partner directions.
MECHANISM   Inspect the first write that removes one of those four inputs.
EXPECTED    A strict gain on this equality case if the chronology rules it out.
PROBE       Check the first-overwrite disjunction against the finite model and the valid-program semantics.
KILL RULE   End at ten minutes with a proof, counterexample, or the missing implication.
OWNER       attempt/28
STATUS      measured (401 on its branch of development, evaluated against 403)

BET UB-9    Can moving a product and changing its reduction tree save a read?
BOTTLENECK  The best witness costs 667. The independent 671 witness has a different multiplication order. Neighborhood bounds for fixed arithmetic cannot settle a joint change.
MECHANISM   Move one product across an output frontier while rebuilding the associated reduction tree and reassigning addresses.
EXPECTED    A one-point saving relative to 667 would improve the global upper bound.
PROBE       Run exact symbolic checks on the two seed schedules and on every proposed replacement.
KILL RULE   Stop this sweep after eight minutes.
OWNER       attempt/29
STATUS      measured (667 on a changed tree and 670 on the independent outer seed)

BET LB-14   How many different operands must the full-rank outputs collectively use?
BOTTLENECK  The exactly-30-product case forces 60 distinct operands. At 31 or more products, the previous argument allows the same operands to be reused freely.
MECHANISM   Count distinct linear operands across the 15 full-rank binary combinations of outputs and charge their creation.
EXPECTED    The integer relaxation projects 400 if the incidence inequality holds for all essential-product counts.
PROBE       Prove the rank requirement for each combination, join it with a count of mask appearances, then check the combined theorem.
KILL RULE   After ten minutes, report which implication passed the kernel and which implication remains.
OWNER       attempt/27
STATUS      kept (400)

BET LB-11   How many new linear forms does a low-product program need?
BOTTLENECK  The rank argument still permits 30 essential products. If that minimum forces distinct operands, building enough linear forms has its own read cost.
MECHANISM   Count linear forms first created by binary instructions.
EXPECTED    At least one unit if this excludes a binding case.
PROBE       Compare the number of distinct required operands with the 32 initial inputs.
KILL RULE   Stop at ten minutes or an unchanged relaxation optimum.
OWNER       attempt/25
STATUS      kept (388)

BET LB-12   How costly is touching all inputs before multiplication?
BOTTLENECK  Counting overall nonmultiplication reads loses their addresses. The sole cheapest cell can initially hold only one of the 32 inputs.
MECHANISM   Charge untouched input directions or their first nonmultiplication reads across additional address tiers.
EXPECTED    A strict gain on the all-inputs-touched branch.
PROBE       Test the branch minima with multiple untouched directions and tier-one charges.
KILL RULE   Stop after ten minutes or a feasible witness for the strengthened relaxation.
OWNER       attempt/24
STATUS      conditional (391 in the branch with at least 33 essential products)

BET LB-13   Do two stages of input arrival force additional reads?
BOTTLENECK  One arrival cut charges 34 reads above address nine. Adding two individually valid bounds risks counting the same read twice.
MECHANISM   Partition the schedule into disjoint intervals before summing charges.
EXPECTED    A higher bound if the two intervals force independent reads.
PROBE       Search the panel-state relaxation for an extremal schedule and try to certify or refute the extra charge.
KILL RULE   Stop at eight minutes or a counterexample to this relaxation.
OWNER       attempt/26
STATUS      measured (the tested two-cut relaxation attains the existing floors 34 and 20)

BET LB-8    What forces more reads above the four cheapest addresses?
BOTTLENECK  The witness reads above address four 104 times. The 378 proof allows some low-cost schedules because it counts the arrival of inputs and the completion of outputs separately.
MECHANISM   Couple both counts at several output-finalization cuts.
EXPECTED    One or more units on the lower bound.
PROBE       Minimize the integer relaxation across all 17 splits, then prove the binding cuts in Lean.
KILL RULE   Stop the split sweep when its minimum is attained and the active cuts are characterized.
OWNER       attempt/18
STATUS      kept (379)

BET LB-9    How much live data survives when the final inputs arrive?
BOTTLENECK  At the nine-cell threshold the proof charges 34 reads. The witness needs 67. Counting only the last one or two unread inputs loses information about earlier partial outputs.
MECHANISM   Strengthen the cut for a larger set of unread inputs or a sharper rank estimate.
EXPECTED    One or more units if a binding tier improves.
PROBE       Check the finite panel inequalities at the nine- and sixteen-cell thresholds.
KILL RULE   End the probe at ten minutes and record any missing lemma or counterexample.
OWNER       attempt/19
STATUS      tied (379)

BET LB-10   Can the cheap cells hold enough independent quadratic values?
BOTTLENECK  The current proof charges at least 64 quadratic operand reads overall and 32 above address one. The creation log forgets which values were simultaneously available.
MECHANISM   Charge operand use or live values at the equality cases.
EXPECTED    One or more units if either minimum increases.
PROBE       Inspect equality cases in the creation-log counting argument, then test a strengthened inequality.
KILL RULE   Stop after ten minutes or a feasible equality witness for this relaxation.
OWNER       attempt/21
STATUS      kept (385)

BET UB-8    Which change to the product order and reduction tree can beat 667?
BOTTLENECK  The incumbent costs 667. Recoloring its fixed trace has zero measured slack. Delaying additions can save product reads but makes partial sums more expensive.
MECHANISM   Change the schedule and its allocation together.
EXPECTED    A one-unit saving would establish an upper bound of 666.
PROBE       Move products across partial-output boundaries while changing their reduction trees. The independent outer-product schedule reached 671 in attempt 20.
KILL RULE   End the first search after ten minutes and record the neighborhood tested.
OWNER       attempt/20
STATUS      measured (671 on the independent seed, control 667)
```

## Historical upper-bound bets at the 667 baseline

```text
BET UB-1    Joint Reduction-Tree (15^16 associative shapes) + Topological Rescheduling + Exact Coloring
BOTTLENECK  `add` reads (178 vs 144 floor) & Tier-7 spill (`max_addr=37`, 1 read at cost 7): `best_667` has 0/16 `(2+2)` balanced trees!
MECHANISM   Extract the 64-product schedule & copy graph from `best_667.ir`, allow all 15 binary addition trees per output (especially `(2+2)` balanced trees + operand commutativity) and dependency-safe instruction reordering + copy-lifetime tweaks, scored by fast C++/CP-SAT exact interval coloring.
EXPECTED    -2 to -8 cost units (665..659) with probability 0.65
PROBE       Test all single-output & pair-output reduction-tree switches + topological window rescheduling + exact coloring around `best_667.ir` (3 min).
KILL RULE   Stop if C++/CP-SAT local+LNS search over trees + topological schedules around `best_667` finds 0 improvements (< 667) after 6 minutes.
OWNER       lane ub_trees
STATUS      historical (funded at the 667 baseline)

BET UB-2    C++20 Multi-Threaded Simulated Annealing / Ruin-and-Recreate over Contraction Order + Multi-Hop Input/Sum Relays + Exact Allocation
BOTTLENECK  `mul` + `copy` + `exit` joint trade-off (489 combined cost): `best_667` only uses 1-hop input copies (plus a single 2-hop on `B[1,0]`) and a specific asymmetric contraction order.
MECHANISM   Build a fast C++20 (`-O3 -march=native -fopenmp`, 24 threads) optimizer directly over valid 4x4 schedules with dynamic input home capture, multi-hop relay copies (`tier 1 -> tier 5 -> tier 2 -> tier 1`), partial-sum evacuation, contraction order mutations, and exact tier/address coloring polish.
EXPECTED    -3 to -15 cost units (664..652) with probability 0.60
PROBE       Verify C++ engine reproduces `<= 667` starting from both `best_675` and `best_667` perturbations within 2 minutes, then run 24-thread LNS/SA.
KILL RULE   Stop if 24-thread C++ search evaluates >2,000,000 valid schedules + CP-SAT polish without beating 667 within 8 minutes.
OWNER       lane ub_global_sa
STATUS      historical (funded at the 667 baseline)

BET UB-3    CP-SAT Joint Micro-Block Contraction + Copy-Insertion Synthesis
BOTTLENECK  `mul` (319) + `exit` (68): late completion of outputs vs early input death.
MECHANISM   Formulate a joint CP-SAT / LNS model over `(i,j,k)` contraction orderings and optimal replica trees (selecting for each of the 32 inputs whether it sits at home, evacuates early, or stages into addr 1/2 for 2, 3, or 4 multiplies), seeded from `best_667` and `best_675`.
EXPECTED    -2 to -10 cost units with probability 0.50
PROBE       Optimize replica trees + local op swaps on `best_667`'s contraction order with OR-Tools CP-SAT (3 min).
KILL RULE   Stop if replica-tree + CP-SAT LNS cannot beat 667 within 7 minutes.
OWNER       lane ub_cpsat
STATUS      killed (667 vs 667 after band-10 CP-SAT + 16 balanced-tree sweep + 55 LNS iters)

BET UB-4    C++20 Direct Physical-Address IR Simulated Annealing + Kempe-Chain Register Swaps + Cheapest-Surviving-Replica Routing + (2+2) Balanced Trees
BOTTLENECK  `attempt_0002` revealed SSA 2-tier flow had +8 allocator bias (`675` on `best_667`). Operating directly on physical addresses `1..37` gives ZERO allocator error (`667` on `best_667`) at >1,000,000 exact evaluations/sec!
MECHANISM   Track exact classical semantics in C++20 via O(1) bitmasks (`In(0..31)` or `SubSum(c, 4-bit k-mask)`), route reads/exits dynamically to `min(surviving_replicas[val])` (`best_64074` trick), and run multi-threaded SA with neutral (`delta <= 0`) plateau moves over: Kempe-chain address swaps, input home swaps, copy capture/evacuation/relay insertion & deletion, `(2+2)` vs chain sum rewrites, and whole `(i,k)` / `(k,j)` contraction-group swaps, plus exact 8-tier MILP polish.
EXPECTED    -2 to -10 cost units (665..657) with probability 0.65
PROBE       Verify C++ engine scores `best_667.ir` at exact `667` and generates distinct `<= 667` schedules within 30s, then run 12-thread SA + MILP polish (4 min).
KILL RULE   Stop if >50M exact physical-IR SA evaluations + exact MILP polish do not beat 667.
OWNER       lane ub_phys_sa
STATUS      historical (funded at the 667 baseline)

BET UB-5    Generalized 2-Row / 2x2 Micro-Panel Contraction-Order Search + Joint Reduction-Tree & Exact `2t-1` Tier Optimization
BOTTLENECK  `best_667` keeps all 16 B-inputs live until Row 3 (causing the Tier 5+6 overflow to addr 37!) and uses 2-row B-sharing micro-panels only in Rows 0-2 with `0/16` `(2+2)` trees.
MECHANISM   Decompile `best_667`'s contraction & capture schedule, systematically search new 64-product contraction orders (2x2 / 2-row micro-panels across all 4 rows, early B-column completion so B slots free up by mid-program, LIFO snake k-orders) paired with optimal 15-way reduction trees and exact `2t-1` per-tier MILP / `AddCumulative` CP-SAT.
EXPECTED    -2 to -9 cost units (665..658) with probability 0.60
PROBE       Reconstruct `best_667` (`667`) from its contraction/capture parameters, then search panel/contraction perturbations + joint tree/tier MILP (4 min).
KILL RULE   Stop if 2,000+ distinct panel contraction orders evaluated under exact tier coloring + tree optimization fail to beat 667.
OWNER       lane ub_contraction_milp
STATUS      historical (funded at the 667 baseline)
```

## Historical lower-bound bets at the original baseline

```text
BET LB-1    Abel Tier Decomposition + Essential Input First-Reads & Distinct Exit-Reads in Lean 4
BOTTLENECK  `R_{>0}..R_{>25}` baseline (`0` proved vs `187` from input-first-reads + exit-reads alone).
MECHANISM   Prove in Lean 4: (1) `addrCost` monotonicity & exact tier decomposition `cost ≥ ∑_{t=0}^5 R_{>t²}`; (2) all 16 outputs have distinct polynomials hence 16 distinct exit addresses (`exit_cost ≥ 50`); (3) every one of the 32 distinct input addresses must be read at least once before being overwritten (`first_input_reads_cost ≥ 137`), establishing `LB ≥ 187` cleanly in modular `Proofs/`.
EXPECTED    LB from 0 -> >= 187 with probability 0.95
PROBE       Compile `TierDecomp.lean` + `ExitAndInputs.lean` in < 4 minutes.
KILL RULE   Stop/split if proof exceeds 350 lines without compiling in 6 minutes.
OWNER       lane lb_foundation
STATUS      kept (LB: 0 -> 187 in snapshot snap_0003_7bf91daf_8033762e)

BET LB-2    GF(2) Exterior/Multilinear Homomorphism + Multiplicative & Additive Complexity Lower Bound in Lean 4
BOTTLENECK  Unaccounted internal instruction reads beyond the 32 input first-reads (`260 - 48 = 212` remaining reads in `best_667`!).
MECHANISM   Map `Poly` to multilinear polynomials over `GF(2)` (`x_u^2 = 0`, represented cleanly as functions/bitmasks). Prove: (1) every productive `mul`/`add`/`sub` has `s1 ≠ s2` (so pays ≥ `1 + 2 = 3`, i.e., ≥1 read in `R_{>1}`!); (2) via bilinear/rank/substitution argument over `GF(2)` (or `Int`), prove any valid 4x4 matmul requires ≥ M productive `mul`s (e.g. M ≥ 32..35 via Alder-Strassen / Bläser substitution or matrix rank) AND ≥ A productive `add`/`sub`s, disjointly accounting for reads beyond the 32 input first-reads to jump `LB` to `300..420+`!
EXPECTED    LB jump +120 to +240 units (to `310..430+`) with probability 0.85
PROBE       Formalize the `GF(2)` homomorphism on `Spec.Poly` and prove productive `s1 ≠ s2` + first rank bound in 5 minutes.
KILL RULE   If full substitution takes too long in one step, ship `M ≥ 16` (`symRank = 32` vs `≤ 2`) first, then `M ≥ 32+` in next attempt.
OWNER       lane lb_algebra
STATUS      kept (LB: 187 -> 285 in snapshot snap_0004_7bf91daf_71385ede)

BET LB-3    Space-Time / Live-Dimension & Multi-Tier Scratchpad (`R_{>4}, R_{>9}, R_{>16}`) Lower Bounds in Lean 4
BOTTLENECK  Higher-tier reads `R_{>4}=104, R_{>9}=67, R_{>16}=38` in `best_667`.
MECHANISM   Combine live-subspace invariant (`C ⊆ W_t + Λ²(U_t)`), `F_{16}` Plotkin `wedges >= 30`, backward `lowPot >= 30`, and chronological `H_3` creation hierarchy (`HighQ(0) >= 32`, `QNZ(1) >= 25`) across `S in {0, 1, 4, 9, 16, 25}`.
EXPECTED    LB jump +17 units (`285 -> 302`) with probability 0.90
PROBE       Test epoch bound on `S=1` and `S=4` in Python on `best_667` to verify exact mathematical tightness, then formalize in Lean 4.
KILL RULE   Stop if a tier lemma yields < +10 over input/exit baseline after 6 minutes.
OWNER       lane lb_spacetime
STATUS      kept (LB: 285 -> 302 in snapshot snap_0006_7bf91daf_72a5f091)

BET LB-4    Untouched-Input 4-Read Amplification (`4*N_4 + M_4 >= 112`) + Exact `qLive` `QNZ(1) >= 31` in Lean 4
BOTTLENECK  `QZero` multi-tier sum is `165` vs `438` in `best_667` because `SpaceTime.lean` only charged 1 read per input `> 4` without distinguishing cheap `copy` staging (which pays at `S=0, 1, 4` simultaneously!) from direct `.mul` reads (which require `>= 4` `.mul` participations per input!).
MECHANISM   Prove in `FourUse.lean`: (1) `M_0 >= 60`, `M_1 >= 30`, `N_0 >= N_4`, `N_1 >= N_4`; (2) any input `u` with `inAddr > 4` untouched by non-mul `isQZero` reads maintains `invU` so at least 4 wedges in `collectEssMulWedges` read `inAddr > 4`, giving `4*N_4 + M_4 >= 112` and `sum QZero >= 220` (`+55`); (3) memory-aware `qLiveExact` gives `2*QNZ(1) >= 30 + 32 = 62 -> QNZ(1) >= 31` (`+6`), jumping `LB` from `302` to `363`!
EXPECTED    LB jump +61 units (`302 -> 363`) with probability 0.90
PROBE       Verified exact MILP minimum `220` + `93` + `50` = `363` and checked `4*N_S + M_S >= 4*(32-S)` on `best_667.ir` (all 6 tiers pass with margin).
KILL RULE   Ship `357` (`+55`) immediately if Part B (`+6`) exceeds 120 lines; otherwise ship full `363`.
OWNER       lane lb_4use_amp (`attempt_0010`)
STATUS      kept (LB: 302 -> 363 in snapshot snap_0010_7bf91daf_d017dd4c)

BET UB-6    Local 1-Block (`63`-mul) & 2-Block (`62`-mul) Strassen-Winograd / Waksman Hybrids + Deep 8-Worker Wide-Band & Half-Program Unison CP-SAT
BOTTLENECK  All classical 64-mul local/panel/relay searches (`4.55B` physical SA evals + `5,113` MILP panels) hit a hard floor at `667`; local late-row partial rank-reduction hybrids and wide-band (`band=32` / 65-op free-order) multi-worker CDCL CP-SAT with `obj <= 666` remain untested.
MECHANISM   Test late Row 2-3 `63`-mul and `62`-mul Winograd-Strassen & Waksman hybrids under exact `solve_tier_exact`, AND run 8-worker OR-Tools CP-SAT `AddCumulative` with warm-start + strict `obj <= 666` cutoff on `band=32` and 65-op unrestricted half-program windows across top diverse `667` elites.
EXPECTED    Either `< 667` breakthrough OR formal CP-SAT `INFEASIBLE` (`>= 667` optimality) certificates on 65-op half-programs!
PROBE       Calibrate warm-start at `667` in `<0.2s`, score hybrid families, and run 120s of 16-core (`2 x 8` workers) `< 667` CP-SAT.
KILL RULE   Stop after 165s wall clock if hybrids score `> 667` and wide-band/half-program CP-SAT proves `INFEASIBLE` or hits `667`.
OWNER       lane ub_hybrid_cpsat (`attempt_0011`)
STATUS      killed (667 vs 667 across 1,659 algebraic hybrids [best 63-mul=744, 62-mul=781] + >3.1M CP-SAT branches; band=0 + 15^16 trees proved INFEASIBLE <= 666 in 1.561s)

BET LB-5    Input-Arrival Cutwidth & Dormant-Output Coupling (`R_{>4} >= 48, R_{>9} >= 34, R_{>16} >= 20`) in Lean 4
BOTTLENECK  `LB=363` LP sets `R_{>4}=40, R_{>9}=30, R_{>16}=16` (`best_667` has `104, 67, 38`), pretending `32-S` inputs and `16-S` outputs never coexist above `S`.
MECHANISM   Prove in `Proofs/Cutwidth.lean` using stopping time `tau(m)` (`|U(tau)| in {m, m+1}`) and degree-1 multiplicative annihilation (`lOfPoly prod = vZero`) that `|L(tau)| >= u + |kf(U)| + mfpq(p_clean)` (`>= 21, 22` at `m=1`, plus `m=12` / multi-cut), giving `R_{>4} >= 44..48, R_{>9} >= 34, R_{>16} >= 20`.
EXPECTED    LB jump +8 to +11 units (`363 -> 371..374` standalone; stacks orthogonally with LB-6!) with probability 0.90
PROBE       Verified zero violations across all 13 benchmark & adversarial circuits (`min slack +18..+56`).
KILL RULE   Ship `m=1` (`+8` pts, `LB=371`) immediately if `m=12` (`+3` pts) exceeds 150 extra LOC.
OWNER       lane lb_cutwidth_m1 (`attempt_0012` -> restarted cleanly in `attempt_0017`)
STATUS      kept (LB: 369 -> 378 in snapshot snap_0017 via `CutwidthM1.lean`: `R_{>4}>=44, R_{>9}>=34, R_{>16}>=20` stacked with `FourUse` + `LoomisWhitney` + `CreationCluster`)

BET LB-6    Dual-Threshold (`d=4,6`) Plotkin + `R_ext` & 4-per-Base Rank-2 Cluster on `CreationLog` (`QNZ_0+QNZ_1 >= 96`) in Lean 4
BOTTLENECK  `LB=363` proves `QNZ_0=62, QNZ_1=31` (`sum=93`, vs `161` in `best_667`) because `SpaceTime.lean` only split `ImDim` at `d=2` and `d=4`, ignoring `d=4,6` Plotkin + `R_ext` linear independence + `LowQ_0 + HighQ_0 >= 2*recs.length`.
MECHANISM   Prove in `Proofs/CreationCluster.lean` on `ValidCreationLog`: `d=4,6` F_16 Plotkin + `R_ext` chronological-pivot injection + `buildCreations_lowCost_bound` (`recs.length >= 32`, `LowQ_0 + HighQ_0 >= 64`, `QNZ_1 >= 32`, `QNZ_0 + QNZ_1 >= 96` — exact tight ceiling of `ValidCreationLog`).
EXPECTED    LB jump +3 units on `S=0,1` (stacks orthogonally with `LoomisWhitney` `+3` on `S=4` -> `LB = 369`!)
PROBE       Verified exact MILP tightness (`96`) and 0 violations on all 13 circuits.
KILL RULE   Ship `QNZ_0+QNZ_1 >= 96` (`+3` orthogonal points).
OWNER       lane lb_creation_cluster (`attempt_0013` + integrated in `attempt_0016`)
STATUS      kept (LB: 366 -> 369 in integrated snapshot snap_0016_7bf91daf_b09224a2)

BET LB-7    Exterior Loomis-Whitney (`dim(C ∩ Λ²(U)) <= floor(floor(d/4)^2 / 4)`) + `[7,9]` Deduplicated Output-Finalization in Lean 4
BOTTLENECK  `LB=363` LP sets `M_4 = 0, QNZ_4 = 0, N_4 = 28` (`best_667` has `M_4=58, QNZ_4=16`), pretending 16 outputs can be finalized inside `1..4` with zero quadratic spills and zero `.mul` reads above 4.
MECHANISM   Prove in `Proofs/LoomisWhitney.lean` the 30-line Exterior Loomis-Whitney bound (`4a + 4b <= d => dim(C_0) <= a*b`) and apply Rank-Nullity across `[0, w_7]` and `[w_7+1, T)` with unwritten `.mul` deduplication (`FourUse.lean`) to establish `3*N_4 + M_4 + 4*QNZ_4 >= 94` (and `S=1` counterpart `3*N_1 + M_1 + 4*QNZ_1 >= 108`).
EXPECTED    LB jump +3 standalone (`+1` to `+3` extra on top of LB-5 + LB-6 -> `387+`) with probability 0.80
PROBE       Verified zero violations across all 13 benchmark & adversarial circuits (`min slack +26`).
KILL RULE   Stop if segment Rank-Nullity plumbing exceeds 450 LOC.
OWNER       lane lb_loomis_whitney (`attempt_0014`)
STATUS      kept (LB: 363 -> 366 standalone in snapshot snap_0014_7bf91daf_080e097c; exports lw_tier4_a4_ge_95, lw_tier4_a3_ge_93, lw_tier1_a3_ge_108 for Wave 4 integration)

BET UB-7    From-Scratch Global Multi-Topology Synthesis + C++20 Parallel Tempering Basin Escape + Exact `2t-1` MIP Polish
BOTTLENECK  All prior UB searches explored neighborhoods of `best_667` or fixed copy-routing graphs; global constructive synthesis across distinct `(2x2 snake, Gray-k, balanced-tree-native, early-B-death)` topologies + multi-temperature replica-exchange Parallel Tempering remains open.
MECHANISM   Synthesize diverse classical 64-mul contraction + dynamic-copy seeds from scratch (not derived from `best_667`), run 8-replica C++20 Parallel Tempering (`phys_pt.cpp`) with replica-exchange swaps, variable `K` split/coalesce, and `(2+2)` tree mutations, then polish top non-isomorphic basins with exact `2t-1` HiGHS MILP + Unison CP-SAT.
EXPECTED    Either `< 667` discovery in a new topological basin OR independent convergence to `667` from scratch confirming global floor!
PROBE       Verify from-scratch synthesis reaches `<= 670` without seeding `best_667`, then run 120s PT + MIP polish.
KILL RULE   Stop after 150s wall-clock if from-scratch PT + exact MIP polish converges to `>= 667`.
OWNER       lane ub_constructive_pt (`attempt_0015`)
STATUS      killed (667 vs 667; de-novo 0-seed PT + MILP/CP-SAT reached 678 in `fam_outer_k` [mul=239, exit=54, 6 balanced trees], 687 in `fam_col_hybrid`, 690 in `fam_greedy_lookahead` across 22.98M PT evals)
```

## Not Funded: Closed by Measurement (Step 3d)

- **Global Winograd 48-mul quadratic scheme (`probe_nonclassical.py`):** 48 `mul`, 120 `add`/`sub` (168 ops). Exact MILP optimal address-coloring cost = **1,226** (`+559` worse than `667`). The tested schedule spends the savings on extra operand reads. Other schedules and mixed algorithms remain open.
- **Global 1-level Winograd-Strassen 56-mul block scheme (`probe_nonclassical.py`):** 56 `mul`, 88 `add`/`sub` (144 ops). Exact MILP optimal address-coloring cost = **1,244** (`+577` worse than `667`). This objective is optimal for the tested trace.
- **Re-coloring `best_667.ir`'s fixed SSA trace (`step3_measure_gaps.py`):** Exact HiGHS MILP over `1..49` addresses proves `667.0` in 1 node (`0` slack). Closed for fixed SSA trace without schedule/tree/copy changes.
