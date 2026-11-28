# Attempt 0517 — Lane `ub_outer_tempering` (`incumbent_tempering`)

- **Created:** 2026-11-28T14:20:51Z
- **Base snapshot:** snap_0196_adeae94f_479ce782
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0517_ub_outer_tempering_incumbent_tempering`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0517_ub_outer_tempering_incumbent_tempering/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0517_ub_outer_tempering_incumbent_tempering/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0517_ub_outer_tempering_incumbent_tempering/work`

## Assigned Single-Lever Task
Construct a graph of distinct equal-cost native schedules and their legal compound moves. Search for an exit to a cheaper schedule from a component that the incumbent cannot reach by a single improving move. Deduplicate by arithmetic order and score each emitted IR.

## Selected approach
Bridge ties between schedules (`neutral_bridge`)

Selection reason — Attempt 505 used rank_seven_tile and ended REJECT_NO_GAIN. Switch to neutral_bridge, tried 6 times at ub_score 665 and 6 times across decided experiments.

Previous experiment using this method. Change the mathematical case, lemma, or search neighborhood; identify the difference in your report.
#452 Bridge ties between schedules (REJECT_UNCHANGED) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0452_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best verified score 665. Six root-reachable graphs contain 29,910 distinct equal-cost arithmetic orders after cross-run deduplication. The deepest audited witness is 12 moves from the incumbent. No tested exit improved the score, and candidate/best_4x4.ir is byte-identical to the incumbent.
DID NOT WORK The widened fixed-task incumbent scan tested 2,413 windows of widths 2–20 and exhausted 2,405. All eight capped windows had width 19 or 20. The focused relay, reduction-rotation, and two terminal variants all held 665. A separate replica rerouting and one-copy deletion sweep held 665 over 795,132 trials with 391,018 legal replays. Rational dual cer
NEXT LEVER Let a B[3,2] relay and the C[0,2] and C[2,2] partial sums cross two nonadjacent windows while holding the intervening instruction sequence fixed.
Earlier open proposals:
#134 Elementary inner-panel shear across the incumbent's staging cuts (REJECT_UNCHANGED). NEXT LEVER Test a three-coordinate triangular shear that reuses one compensating source across two transformed panels, with both form captures aligned to a complete staging-copy consumer group.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0134_ub_outer_tempering_incumbent_tempering/REPORT.md
#242 Output partial-sum sharing via elementary row and column encoding (REJECT_UNCHANGED). NEXT LEVER Probe a 4-by-2-by-3 quadratic Winograd rectangle across the k=0 and k=3 staging panels, using each B-side correction in all four row reductions so the cancellation serves products that a classical copy cannot recover.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0242_ub_outer_tempering_incumbent_tempering/REPORT.md
#300 Shared same-matrix correction products across separated inner panels (REJECT_NO_GAIN). NEXT LEVER Apply a two-axis output difference to cancel row and column corrections together. Compute the anchor row and column classically, then exact-color the mixed-product differences and interior reconstruction across the same panel seam.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0300_ub_outer_tempering_incumbent_tempering/REPORT.md
#368 Rank-23 Laderman core with shared signed operand forms (REJECT_UNCHANGED). NEXT LEVER Test a pure bilinear 2-by-2-by-3 core targeting 11 products with forms shared across all three columns. Apply the copy-independent read charge before scheduling.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0368_ub_outer_tempering_incumbent_tempering/REPORT.md
#428 Rotating additive parity for incumbent input staging (REJECT_UNCHANGED). NEXT LEVER Test two parities P=u+v and Q=v+w with one rotating anchor across the late A[1,3], A[2,3] and A[3,3] reader groups, paired against classical staging at the same decoder sites.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0428_ub_outer_tempering_incumbent_tempering/REPORT.md
#491 Quadratic accumulator exchange through a shared sum (REJECT_UNCHANGED). NEXT LEVER In a signed Strassen decoder, keep the required C[0,0] prefix M1+M4 and recover M4 from it and M1 when C[1,0] consumes M4.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0491_ub_outer_tempering_incumbent_tempering/REPORT.md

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
2026-11-28T11:12:35Z | attempt=0428 | lane=ub_outer_tempering | slug=incumbent_tempering | approach=open_ub_outer_tempering_0428 | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T11:41:52Z | attempt=0440 | lane=ub_outer_tempering | slug=incumbent_tempering | ctrl=665 | cand=731 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Best verified fresh one-tile replacement scores 731 versus the frozen 665, a net increase of 66 weighted reads. The first probe scored 760 (+95). Multiplication
2026-11-28T12:11:26Z | attempt=0452 | lane=ub_outer_tempering | slug=incumbent_tempering | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T12:47:47Z | attempt=0464 | lane=ub_outer_tempering | slug=incumbent_tempering | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T13:07:33Z | attempt=0479 | lane=ub_outer_tempering | slug=incumbent_tempering | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The best canonically checked B-leg adjoint scores 665, tying the frozen incumbent. The independent paired-packet search reached 666 with a different copy tree.
2026-11-28T13:23:41Z | attempt=0491 | lane=ub_outer_tempering | slug=incumbent_tempering | approach=open_ub_outer_tempering_0491 | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T14:20:50Z | attempt=0505 | lane=ub_outer_tempering | slug=incumbent_tempering | ctrl=665 | cand=724 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Best fresh one-tile proposal scores 724 against incumbent 665 (+59 weighted reads). The first probe scored 755 (+90). Multiplications fell from 64 to 63.
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [448, 665]. Latest KEEP was attempt 196 in lb_minimizers at frozen snapshot snap_0196_adeae94f_479ce782.
Read the accepted contribution in attempts/attempt_0196_lb_minimizers_parallel_character_replay/REPORT.md.
Use 517 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0505, harness decision REJECT_NO_GAIN, report attempts/attempt_0505_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best fresh one-tile proposal scores 724 against incumbent 665 (+59 weighted reads). The first probe scored 755 (+90). Multiplications fell from 64 to 63.
DID NOT WORK The initial placement scored 755, and the placement sweep reached 742 in 4,860 trials. Local placement and replica moves reached 728 from 744. Dependent packets with grouped replica rebinding held 728 across 3,203 distinct traces. The other closed tile reached 748 in 1,202 insertion trials and 731 after grouped retiming. Reusing a finalized tile output reached 743 with disjoint corrections and 741 with signed cancellation. Prefix reuse reached 727, including under the meet-in-the-middle correction search. Coupled restaging held 727 over 1,181 distinct traces. The two-output decoder search reached 724 over 2,493 distinct traces. Native dependent-pair order and tier search held 724 over 32 million iterations. Read-boundary placement enumeration and signed operand reparenting held 724 across 2,209 and 398 distinct traces. Applying the new two-output search to the historical 716 control held
NEXT LEVER Jointly select a signed decoder correction path and the staging routes of its exterior products before fixing their insertion cuts.

Attempt 0491, harness decision REJECT_UNCHANGED, report attempts/attempt_0491_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT The best quadratic accumulator exchange scores 673 versus the frozen 665. All-tier capacity prices bound every single exchange on the frozen instruction order at 666 or higher. The candidate IR is byte-identical to the incumbent.
DID NOT WORK The first 30 exchanges reached 675. The complete 4,855-trace partial-sum sweep proved a minimum of 673. The broader leaf-inclusive sweep was stopped after the first 3,000 logged cases, with minimum 676 on that prefix. Deleting the target interval alone gave a floor of 665 over 112 single targets. Adding the restored-read clique raised it to 666. The analogous two-exchange replay gave a floor of 669 over all 1,128 pairs of sum targets. The best witness's matched one-copy control reached 668, and removing the two anchor reads in its original physical layout gave 671.
NEXT LEVER In a signed Strassen decoder, keep the required C[0,0] prefix M1+M4 and recover M4 from it and M1 when C[1,0] consumes M4.

Attempt 0479, harness decision REJECT_NO_GAIN, report attempts/attempt_0479_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT The best canonically checked B-leg adjoint scores 665, tying the frozen incumbent. The independent paired-packet search reached 666 with a different copy tree.
DID NOT WORK The reverse traversal scored 834. An early lowering erased untouched captures and reached 836. Corrected paired-packet sampling checked 3,701 trials and tied 665 with the incumbent reader topology. Native seeds 47901 and 47902 checked 12,738,842 and 4,064,220 valid proposals respectively and held 666 with changed reader edges. Exact recoloring of two saved variants held 666. The 1,230 exact-coloring trials around the new 666 relay held 666. The 775 trials around attempt 416’s starting relay and 476 trials around the retained candidate held 665. The broad seam cap of 664, sixteen forced-inversion pair cases at 665 and the late B[3,0] relay at 665 all returned UNKNOWN. Requiring a different reader binding on the retained 665 pair at cap 665 and testing the same pair or the B[3,2]/B[3,1] crossover at 664 also returned UNKNOWN. Canonical full mode timed out in the 120-second clean Lake build
NEXT LEVER Join the B[3,3] and B[3,2] capture choices with a rotation of both seam partial reductions, retaining the exit tier of each finalized output.
