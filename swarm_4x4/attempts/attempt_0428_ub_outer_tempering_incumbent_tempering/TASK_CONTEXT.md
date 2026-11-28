# Attempt 0428 — Lane `ub_outer_tempering` (`incumbent_tempering`)

- **Created:** 2026-11-28T10:43:12Z
- **Base snapshot:** snap_0196_adeae94f_479ce782
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0428_ub_outer_tempering_incumbent_tempering`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0428_ub_outer_tempering_incumbent_tempering/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0428_ub_outer_tempering_incumbent_tempering/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0428_ub_outer_tempering_incumbent_tempering/work`

## Assigned Single-Lever Task
Propose and test one mathematical mechanism outside this lane's four registered methods. Read the four completed experiments and previous open proposals below. Consult PRIOR_ART.md if a related result could supply the mechanism. Before the probe, write work/APPROACH.md with TITLE and MECHANISM lines identifying a specific hypothesis and how it differs from each relevant prior approach. State a cheap test that can refute it, run it, and report a concrete result and NEXT LEVER. A seed or parameter change alone repeats the same mechanism.

## Selected approach
Open research in ub outer tempering (`open_ub_outer_tempering_0428`)

Selection reason — All 4 methods returned unsuccessful results at ub_score 665. Fund one new hypothesis.

Completed methods on this bound:
#377 Replace a classical tile (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0377_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best verified one-tile proposal scores 720 versus incumbent 665, a net increase of 55 weighted reads. The first probe scored 744 (+79). Multiplications fell from 64 to 63.
DID NOT WORK The first fused decoder scored 744. The first two retiming batches hit incomplete priority maps on changing gadget lengths. The corrected fused retiming reached 730 and 735 across 1,137 and 1,251 traces. Full-output decoder synthesis reached 740 and 725 across 1,687 and 1,738 traces. The initial packet search reached 737 and 727 before a copy inser
NEXT LEVER Couple a decoder reassociation to the release of an exterior product and its staging copy in a joint seam solve.
#391 Bridge ties between schedules (REJECT_UNCHANGED) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0391_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best verified score 665. The root-reachable native graph has 57,658 distinct equal-cost arithmetic orders and 72,351 replayed edges. No tested edge left the plateau toward a cheaper schedule. candidate/best_4x4.ir matches the frozen incumbent byte for byte.
DID NOT WORK The first graph attempted 5,235,692 candidate moves. The descendant frontier examined 43,275,472 permutations over 778 parents including the root, with 13,301,216 legal replays and best 665. Exact tier screening excluded 664 for all 1,800 first-probe near misses, 1,163 transfer near misses, 889 frontier near misses, and 4,386 sampled ties. Time cap
NEXT LEVER Jointly rebind the B[3,2] relay and its neighboring captures across two adjacent stages while retiming an earlier partial sum, then test the move with exact tier capacities from a distinct plateau realization.
#402 Exact large-neighborhood scheduling (REJECT_UNCHANGED) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0402_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best canonical score 665, tying the frozen incumbent. candidate/best_4x4.ir is byte-identical to the frozen snapshot.
DID NOT WORK At cap 664, 16 branches proved INFEASIBLE.
NEXT LEVER Enumerate and join two independently optimized suffix halves keyed by exact tier and outstanding consumer sets for the values live across the A13 capture.
#416 Transposed arithmetic trace (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0416_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best canonically checked B-leg adjoint scores 665, tying the frozen 665. The independent reverse-order probe scored 847 and packet-based capture regeneration reached 666.
DID NOT WORK The reverse-order probe scored 847. The 3,564 packet trials reached 666. The coupled aperture found 665 on zero-indexed trial 53 and screened 150 other cases by LP. Native seeds 41601, 41602, and 41603 checked 16,052,001 valid proposals with best distinct scores 665, 666, and 665. Fixed-trace recoloring found no gain on 77 ties and one 666 witness.
NEXT LEVER Reorder the product leaves participating in the B[3,2] case with LP bound 664.25 while jointly retiming the two competing partial sums C[0,2] and C[2,2].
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
2026-11-28T10:13:50Z | attempt=0402 | lane=ub_outer_tempering | slug=incumbent_tempering | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T10:22:35Z | attempt=0416 | lane=ub_outer_tempering | slug=incumbent_tempering | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Best canonically checked B-leg adjoint scores 665, tying the frozen 665. The independent reverse-order probe scored 847 and packet-based capture regeneration re
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [448, 665]. Latest KEEP was attempt 196 in lb_minimizers at frozen snapshot snap_0196_adeae94f_479ce782.
Read the accepted contribution in attempts/attempt_0196_lb_minimizers_parallel_character_replay/REPORT.md.
Use 428 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0416, harness decision REJECT_NO_GAIN, report attempts/attempt_0416_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best canonically checked B-leg adjoint scores 665, tying the frozen 665. The independent reverse-order probe scored 847 and packet-based capture regeneration reached 666.
DID NOT WORK The reverse-order probe scored 847. The 3,564 packet trials reached 666. The coupled aperture found 665 on zero-indexed trial 53 and screened 150 other cases by LP. Native seeds 41601, 41602, and 41603 checked 16,052,001 valid proposals with best distinct scores 665, 666, and 665. Fixed-trace recoloring found no gain on 77 ties and one 666 witness. Two- and three-product rotations excluded 664 by LP in 31 mid-panel and 42 tail neighborhoods. Three-capture trees, partial-sum relocation and live-owner expansion excluded 664 by LP in 41, 19 and 29 neighborhoods respectively. The tightest screen reached 664.25. An initial cached gate replay could not find Spec.olean in the overlay and passed after adding links to the source-matched cache. Canonical full mode timed out in its 120-second clean Lake build. Canonical UB mode and the cached locked gate both passed.
NEXT LEVER Reorder the product leaves participating in the B[3,2] case with LP bound 664.25 while jointly retiming the two competing partial sums C[0,2] and C[2,2].

Attempt 0402, harness decision REJECT_UNCHANGED, report attempts/attempt_0402_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best canonical score 665, tying the frozen incumbent. candidate/best_4x4.ir is byte-identical to the frozen snapshot.
DID NOT WORK At cap 664, 16 branches proved INFEASIBLE.
NEXT LEVER Enumerate and join two independently optimized suffix halves keyed by exact tier and outstanding consumer sets for the values live across the A13 capture.

Attempt 0391, harness decision REJECT_UNCHANGED, report attempts/attempt_0391_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best verified score 665. The root-reachable native graph has 57,658 distinct equal-cost arithmetic orders and 72,351 replayed edges. No tested edge left the plateau toward a cheaper schedule. candidate/best_4x4.ir matches the frozen incumbent byte for byte.
DID NOT WORK The first graph attempted 5,235,692 candidate moves. The descendant frontier examined 43,275,472 permutations over 778 parents including the root, with 13,301,216 legal replays and best 665. Exact tier screening excluded 664 for all 1,800 first-probe near misses, 1,163 transfer near misses, 889 frontier near misses, and 4,386 sampled ties. Time caps limited the latter three audits. Compound transfer held 665 over 20,556,596 trials from the incumbent and 5,294,449 from the A-leg adjoint tie used as a separate root. It found 167 and 305 arithmetic orders with 2 and 4 capture-fanout groups, respectively. The joint seam-template solver excluded 664 by LP in 359 neighborhoods and 139 focused tail neighborhoods. The first transfer build exposed a duplicate main macro, and the first tail command exposed a missing CLI flag. Both were corrected before their counted runs.
NEXT LEVER Jointly rebind the B[3,2] relay and its neighboring captures across two adjacent stages while retiming an earlier partial sum, then test the move with exact tier capacities from a distinct plateau realization.
