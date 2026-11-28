# Attempt 0402 — Lane `ub_outer_tempering` (`incumbent_tempering`)

- **Created:** 2026-11-28T09:48:32Z
- **Base snapshot:** snap_0196_adeae94f_479ce782
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0402_ub_outer_tempering_incumbent_tempering`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0402_ub_outer_tempering_incumbent_tempering/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0402_ub_outer_tempering_incumbent_tempering/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0402_ub_outer_tempering_incumbent_tempering/work`

## Assigned Single-Lever Task
Freeze the boundary values of one expensive arithmetic window and solve its dependency ordering and address coloring jointly by branch-and-bound or CP-SAT. Emit and canonically score any feasible program beating the incumbent.

## Selected approach
Exact large-neighborhood scheduling (`window_exact`)

Selection reason — Attempt 391 used neutral_bridge and ended REJECT_UNCHANGED. Switch to window_exact, tried 4 times at ub_score 665 and 4 times across decided experiments.

Previous experiment using this method. Change the mathematical case, lemma, or search neighborhood; identify the difference in your report.
#339 Exact large-neighborhood scheduling (REJECT_UNCHANGED) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0339_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best canonical score 665, equal to the incumbent. Five distinct variants also scored 665. candidate/best_4x4.ir matches the frozen control.
DID NOT WORK At cap 664 all eleven tier-one frontier branches (ten possible owners plus empty) were INFEASIBLE with only [82,92) movable and the two selected reduction trees. Fixed multiplication order, the strictly separated last-two B packets, the restricted terminal schedules, the packed middle interval with original output tiers, and the one-unit promotion 
NEXT LEVER Join two exact subwindow solves at the A13 capture on the complete four-cheapest-address residency and remaining consumer sets, including both replicas of A13.
Earlier open proposals:
#134 Elementary inner-panel shear across the incumbent's staging cuts (REJECT_UNCHANGED). NEXT LEVER Test a three-coordinate triangular shear that reuses one compensating source across two transformed panels, with both form captures aligned to a complete staging-copy consumer group.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0134_ub_outer_tempering_incumbent_tempering/REPORT.md
#242 Output partial-sum sharing via elementary row and column encoding (REJECT_UNCHANGED). NEXT LEVER Probe a 4-by-2-by-3 quadratic Winograd rectangle across the k=0 and k=3 staging panels, using each B-side correction in all four row reductions so the cancellation serves products that a classical copy cannot recover.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0242_ub_outer_tempering_incumbent_tempering/REPORT.md
#300 Shared same-matrix correction products across separated inner panels (REJECT_NO_GAIN). NEXT LEVER Apply a two-axis output difference to cancel row and column corrections together. Compute the anchor row and column classically, then exact-color the mixed-product differences and interior reconstruction across the same panel seam.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0300_ub_outer_tempering_incumbent_tempering/REPORT.md
#368 Rank-23 Laderman core with shared signed operand forms (REJECT_UNCHANGED). NEXT LEVER Test a pure bilinear 2-by-2-by-3 core targeting 11 products with forms shared across all three columns. Apply the copy-independent read charge before scheduling.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0368_ub_outer_tempering_incumbent_tempering/REPORT.md

## Shared Memory Files to Read First
1. `/home/mnau/Projects/sutro-problems/swarm_4x4/CONTRACT.md`
2. `/home/mnau/Projects/sutro-problems/swarm_4x4/BRIEF.md`
3. `/home/mnau/Projects/sutro-problems/swarm_4x4/GAPS.md`
4. `/home/mnau/Projects/sutro-problems/swarm_4x4/BETS.md`
5. `/home/mnau/Projects/sutro-problems/swarm_4x4/DEAD_ENDS.md`
6. `/home/mnau/Projects/sutro-problems/swarm_4x4/PRIOR_ART.md`

## Last 50 Attempts in Lane `ub_outer_tempering`
```text
2026-11-27T20:20:55Z | attempt=0048 | lane=ub_outer_tempering | slug=outer_667_tempering | ctrl=667 | cand=666 | eval=v1.0.0 | decision=KEEP | snapshot=snap_0048_ee3356cc_4a5b4db6 | bounds=[430, 666] | note=Goal reached. candidate/best_4x4.ir scores 666 with 64 mul, 48 add, 24 copy and maximum address 44. SHA-256 ee3356ccb878f9005b17f5b3c8f11fb160abe9cf62f751fc2fa6
2026-11-27T22:21:32Z | attempt=0062 | lane=ub_outer_tempering | slug=incumbent_tempering | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, one unit below the frozen 666. Seed 6201 reached 665 at 26.1003 s.
2026-11-27T22:36:36Z | attempt=0065 | lane=ub_outer_tempering | slug=incumbent_tempering | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-27T22:55:57Z | attempt=0075 | lane=ub_outer_tempering | slug=incumbent_tempering | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-27T23:14:34Z | attempt=0084 | lane=ub_outer_tempering | slug=incumbent_tempering | ctrl=665 | cand=720 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Best checked one-tile proposal scores 720 versus incumbent 665, a net increase of 55 read-cost units. The first probe scored 744 (+79). Multiplications fell fro
2026-11-27T23:25:47Z | attempt=0097 | lane=ub_outer_tempering | slug=incumbent_tempering | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-27T23:48:52Z | attempt=0105 | lane=ub_outer_tempering | slug=incumbent_tempering | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T00:11:37Z | attempt=0117 | lane=ub_outer_tempering | slug=incumbent_tempering | ctrl=665 | cand=669 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Best canonical score is 669, four units above the frozen 665. The first complete adjoint scored 787.
2026-11-28T00:32:07Z | attempt=0134 | lane=ub_outer_tempering | slug=incumbent_tempering | approach=open_ub_outer_tempering_0134 | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T01:11:46Z | attempt=0158 | lane=ub_outer_tempering | slug=incumbent_tempering | ctrl=665 | cand=722 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Best one-tile proposal costs 722 versus incumbent 665, a net increase of 57 read-cost units. The first probe scored 804 (+139). Multiplications fell from 64 to 
2026-11-28T01:48:56Z | attempt=0183 | lane=ub_outer_tempering | slug=incumbent_tempering | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T02:11:06Z | attempt=0210 | lane=ub_outer_tempering | slug=incumbent_tempering | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T02:57:41Z | attempt=0228 | lane=ub_outer_tempering | slug=incumbent_tempering | ctrl=665 | cand=669 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The best A/output adjoint scored 669, four units above the frozen 665. The first complete adjoint scored 690.
2026-11-28T03:05:41Z | attempt=0242 | lane=ub_outer_tempering | slug=incumbent_tempering | approach=open_ub_outer_tempering_0242 | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T03:56:18Z | attempt=0253 | lane=ub_outer_tempering | slug=incumbent_tempering | ctrl=665 | cand=727 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Best new one-tile proposal scores 727 versus incumbent 665, a net increase of 62 read-cost units. The first probe scored 740 (+75). Multiplications fell from 64
2026-11-28T04:26:28Z | attempt=0265 | lane=ub_outer_tempering | slug=incumbent_tempering | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T04:47:49Z | attempt=0276 | lane=ub_outer_tempering | slug=incumbent_tempering | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T05:17:33Z | attempt=0288 | lane=ub_outer_tempering | slug=incumbent_tempering | ctrl=665 | cand=666 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Best canonically checked adjoint with changed copy-to-reader edges scores 666 against the frozen 665. The first full adjoint scored 759. A distinct arithmetic t
2026-11-28T05:47:30Z | attempt=0300 | lane=ub_outer_tempering | slug=incumbent_tempering | ctrl=665 | cand=777 | eval=v1.0.0 | approach=open_ub_outer_tempering_0300 | decision=REJECT_NO_GAIN | note=Best mixed proposal scored 777 versus the frozen 665. The targeted k=0,3 four-row rectangle improved from 879 to 874 after retiming, with 59 multiplications.
2026-11-28T06:25:31Z | attempt=0315 | lane=ub_outer_tempering | slug=incumbent_tempering | ctrl=665 | cand=716 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Best one-tile proposal scores 716 versus incumbent 665, a net increase of 51 read-cost units. The first probe scored 801 (+136). Multiplications fell from 64 to
2026-11-28T07:00:18Z | attempt=0328 | lane=ub_outer_tempering | slug=incumbent_tempering | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T07:31:14Z | attempt=0339 | lane=ub_outer_tempering | slug=incumbent_tempering | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T08:07:01Z | attempt=0353 | lane=ub_outer_tempering | slug=incumbent_tempering | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The canonically checked A-leg adjoint scores 665, tying the frozen incumbent. The first exact-colored tile scored 812 and the first canonical checkpoint scored 
2026-11-28T08:20:50Z | attempt=0368 | lane=ub_outer_tempering | slug=incumbent_tempering | approach=open_ub_outer_tempering_0368 | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T09:14:38Z | attempt=0377 | lane=ub_outer_tempering | slug=incumbent_tempering | ctrl=665 | cand=720 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Best verified one-tile proposal scores 720 versus incumbent 665, a net increase of 55 weighted reads. The first probe scored 744 (+79). Multiplications fell fro
2026-11-28T09:48:32Z | attempt=0391 | lane=ub_outer_tempering | slug=incumbent_tempering | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [448, 665]. Latest KEEP was attempt 196 in lb_minimizers at frozen snapshot snap_0196_adeae94f_479ce782.
Read the accepted contribution in attempts/attempt_0196_lb_minimizers_parallel_character_replay/REPORT.md.
Use 402 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0391, harness decision REJECT_UNCHANGED, report attempts/attempt_0391_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best verified score 665. The root-reachable native graph has 57,658 distinct equal-cost arithmetic orders and 72,351 replayed edges. No tested edge left the plateau toward a cheaper schedule. candidate/best_4x4.ir matches the frozen incumbent byte for byte.
DID NOT WORK The first graph attempted 5,235,692 candidate moves. The descendant frontier examined 43,275,472 permutations over 778 parents including the root, with 13,301,216 legal replays and best 665. Exact tier screening excluded 664 for all 1,800 first-probe near misses, 1,163 transfer near misses, 889 frontier near misses, and 4,386 sampled ties. Time caps limited the latter three audits. Compound transfer held 665 over 20,556,596 trials from the incumbent and 5,294,449 from the A-leg adjoint tie used as a separate root. It found 167 and 305 arithmetic orders with 2 and 4 capture-fanout groups, respectively. The joint seam-template solver excluded 664 by LP in 359 neighborhoods and 139 focused tail neighborhoods. The first transfer build exposed a duplicate main macro, and the first tail command exposed a missing CLI flag. Both were corrected before their counted runs.
NEXT LEVER Jointly rebind the B[3,2] relay and its neighboring captures across two adjacent stages while retiming an earlier partial sum, then test the move with exact tier capacities from a distinct plateau realization.

Attempt 0377, harness decision REJECT_NO_GAIN, report attempts/attempt_0377_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best verified one-tile proposal scores 720 versus incumbent 665, a net increase of 55 weighted reads. The first probe scored 744 (+79). Multiplications fell from 64 to 63.
DID NOT WORK The first fused decoder scored 744. The first two retiming batches hit incomplete priority maps on changing gadget lengths. The corrected fused retiming reached 730 and 735 across 1,137 and 1,251 traces. Full-output decoder synthesis reached 740 and 725 across 1,687 and 1,738 traces. The initial packet search reached 737 and 727 before a copy insertion requested a position before the first instruction. The retry clamps that position and reached 723 in 792 traces. Fixed-order joint replica and tier CP-SAT reached 737 and 726 from those earlier starts. Three joint seam-order and tier CP-SAT windows held 723 with bounds 660, 657, and 673. Native joint tier and schedule annealing held 723 over 184 million iterations across four seeds. Grouped copy reroutes held 721 across four distinct traces. The final rotation sweep held 720 across 467 traces. The first historical audit invocation selected
NEXT LEVER Couple a decoder reassociation to the release of an exterior product and its staging copy in a joint seam solve.

Attempt 0368, harness decision REJECT_UNCHANGED, report attempts/attempt_0368_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT The best Laderman witness scored 1010 versus the frozen 665 (+345). It used 60 mul, 53 add, 39 sub and 25 copy. candidate/best_4x4.ir matches the frozen snapshot byte for byte.
DID NOT WORK First-use capture scored 1200. The uncompressed embedding and permutation sweeps reached 1067 in 320 configurations and 1089 in 432. The two compressed decoder syntheses reached 1015 and 1010 in 320 configurations each. The first decoder MILP stopped with bound 22 and witness 30. The set-packing formulation proved 30. All 15 interrupted allocations were screened above their respective group bests by all-tier price replay. The initial reconstruction check accidentally generated 81 targets and was corrected before the first trace.
NEXT LEVER Test a pure bilinear 2-by-2-by-3 core targeting 11 products with forms shared across all three columns. Apply the copy-independent read charge before scheduling.
