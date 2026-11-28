# Attempt 0491 — Lane `ub_outer_tempering` (`incumbent_tempering`)

- **Created:** 2026-11-28T13:17:51Z
- **Base snapshot:** snap_0196_adeae94f_479ce782
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0491_ub_outer_tempering_incumbent_tempering`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0491_ub_outer_tempering_incumbent_tempering/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0491_ub_outer_tempering_incumbent_tempering/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0491_ub_outer_tempering_incumbent_tempering/work`

## Assigned Single-Lever Task
Propose and test one mathematical mechanism outside this lane's four registered methods. Read the four completed experiments and previous open proposals below. Consult PRIOR_ART.md if a related result could supply the mechanism. Before the probe, write work/APPROACH.md with TITLE and MECHANISM lines identifying a specific hypothesis and how it differs from each relevant prior approach. State a cheap test that can refute it, run it, and report a concrete result and NEXT LEVER. A seed or parameter change alone repeats the same mechanism.

## Selected approach
Open research in ub outer tempering (`open_ub_outer_tempering_0491`)

Selection reason — All 4 methods returned unsuccessful results at ub_score 665. Fund one new hypothesis.

Completed methods on this bound:
#440 Replace a classical tile (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0440_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best verified fresh one-tile replacement scores 731 versus the frozen 665, a net increase of 66 weighted reads. The first probe scored 760 (+95). Multiplications fell from 64 to 63.
DID NOT WORK The first tile (rows (1,3), inner (0,1), columns (0,3)) scored 760. The 3,491-trace deadline sweep reached 739. Endpoint and replica refinement reached 732 over 1,467 traces. The cyclic sweep reached 742 in 1,977 traces, then 734 after 1,441 refinement traces. Coupled three-leaf release reached 732 from 733 in 906 traces, and held the historical 71
NEXT LEVER Jointly choose two staging-copy routes while rebuilding a shared four-leaf decoder across two outputs.
#452 Bridge ties between schedules (REJECT_UNCHANGED) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0452_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best verified score 665. Six root-reachable graphs contain 29,910 distinct equal-cost arithmetic orders after cross-run deduplication. The deepest audited witness is 12 moves from the incumbent. No tested exit improved the score, and candidate/best_4x4.ir is byte-identical to the incumbent.
DID NOT WORK The widened fixed-task incumbent scan tested 2,413 windows of widths 2–20 and exhausted 2,405. All eight capped windows had width 19 or 20. The focused relay, reduction-rotation, and two terminal variants all held 665. A separate replica rerouting and one-copy deletion sweep held 665 over 795,132 trials with 391,018 legal replays. Rational dual cer
NEXT LEVER Let a B[3,2] relay and the C[0,2] and C[2,2] partial sums cross two nonadjacent windows while holding the intervening instruction sequence fixed.
#464 Exact large-neighborhood scheduling (REJECT_UNCHANGED) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0464_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best canonical score 665, tying the frozen incumbent. Two rotated traces also score 665. candidate/best_4x4.ir is byte-identical to the frozen incumbent.
DID NOT WORK INFEASIBLE at cap 664: direct-a13, two-rotation, packet-interleave, packet-reverse, two-pockets-staged, two-pockets-sparse, tie-last-reader, tie-c22, tie-swap-cols, balanced-both, priced-islands, priced-island-pairs, priced-tie, tie22-c12, tie22-early-cut, two-see-saw, physical-c02, physical-c22.
NEXT LEVER Couple a complete B[3,2] reader packet with the following B[3,1] packet and enumerate seam states keyed by the live values and their exact tiers.
#479 Transposed arithmetic trace (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0479_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT The best canonically checked B-leg adjoint scores 665, tying the frozen incumbent. The independent paired-packet search reached 666 with a different copy tree.
DID NOT WORK The reverse traversal scored 834. An early lowering erased untouched captures and reached 836. Corrected paired-packet sampling checked 3,701 trials and tied 665 with the incumbent reader topology. Native seeds 47901 and 47902 checked 12,738,842 and 4,064,220 valid proposals respectively and held 666 with changed reader edges. Exact recoloring of t
NEXT LEVER Join the B[3,3] and B[3,2] capture choices with a rotation of both seam partial reductions, retaining the exit tier of each finalized output.
Earlier open proposals:
#134 Elementary inner-panel shear across the incumbent's staging cuts (REJECT_UNCHANGED). NEXT LEVER Test a three-coordinate triangular shear that reuses one compensating source across two transformed panels, with both form captures aligned to a complete staging-copy consumer group.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0134_ub_outer_tempering_incumbent_tempering/REPORT.md
#242 Output partial-sum sharing via elementary row and column encoding (REJECT_UNCHANGED). NEXT LEVER Probe a 4-by-2-by-3 quadratic Winograd rectangle across the k=0 and k=3 staging panels, using each B-side correction in all four row reductions so the cancellation serves products that a classical copy cannot recover.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0242_ub_outer_tempering_incumbent_tempering/REPORT.md
#300 Shared same-matrix correction products across separated inner panels (REJECT_NO_GAIN). NEXT LEVER Apply a two-axis output difference to cancel row and column corrections together. Compute the anchor row and column classically, then exact-color the mixed-product differences and interior reconstruction across the same panel seam.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0300_ub_outer_tempering_incumbent_tempering/REPORT.md
#368 Rank-23 Laderman core with shared signed operand forms (REJECT_UNCHANGED). NEXT LEVER Test a pure bilinear 2-by-2-by-3 core targeting 11 products with forms shared across all three columns. Apply the copy-independent read charge before scheduling.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0368_ub_outer_tempering_incumbent_tempering/REPORT.md
#428 Rotating additive parity for incumbent input staging (REJECT_UNCHANGED). NEXT LEVER Test two parities P=u+v and Q=v+w with one rotating anchor across the late A[1,3], A[2,3] and A[3,3] reader groups, paired against classical staging at the same decoder sites.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0428_ub_outer_tempering_incumbent_tempering/REPORT.md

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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [448, 665]. Latest KEEP was attempt 196 in lb_minimizers at frozen snapshot snap_0196_adeae94f_479ce782.
Read the accepted contribution in attempts/attempt_0196_lb_minimizers_parallel_character_replay/REPORT.md.
Use 491 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0479, harness decision REJECT_NO_GAIN, report attempts/attempt_0479_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT The best canonically checked B-leg adjoint scores 665, tying the frozen incumbent. The independent paired-packet search reached 666 with a different copy tree.
DID NOT WORK The reverse traversal scored 834. An early lowering erased untouched captures and reached 836. Corrected paired-packet sampling checked 3,701 trials and tied 665 with the incumbent reader topology. Native seeds 47901 and 47902 checked 12,738,842 and 4,064,220 valid proposals respectively and held 666 with changed reader edges. Exact recoloring of two saved variants held 666. The 1,230 exact-coloring trials around the new 666 relay held 666. The 775 trials around attempt 416’s starting relay and 476 trials around the retained candidate held 665. The broad seam cap of 664, sixteen forced-inversion pair cases at 665 and the late B[3,0] relay at 665 all returned UNKNOWN. Requiring a different reader binding on the retained 665 pair at cap 665 and testing the same pair or the B[3,2]/B[3,1] crossover at 664 also returned UNKNOWN. Canonical full mode timed out in the 120-second clean Lake build
NEXT LEVER Join the B[3,3] and B[3,2] capture choices with a rotation of both seam partial reductions, retaining the exit tier of each finalized output.

Attempt 0464, harness decision REJECT_UNCHANGED, report attempts/attempt_0464_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best canonical score 665, tying the frozen incumbent. Two rotated traces also score 665. candidate/best_4x4.ir is byte-identical to the frozen incumbent.
DID NOT WORK INFEASIBLE at cap 664: direct-a13, two-rotation, packet-interleave, packet-reverse, two-pockets-staged, two-pockets-sparse, tie-last-reader, tie-c22, tie-swap-cols, balanced-both, priced-islands, priced-island-pairs, priced-tie, tie22-c12, tie22-early-cut, two-see-saw, physical-c02, physical-c22.
NEXT LEVER Couple a complete B[3,2] reader packet with the following B[3,1] packet and enumerate seam states keyed by the live values and their exact tiers.

Attempt 0452, harness decision REJECT_UNCHANGED, report attempts/attempt_0452_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best verified score 665. Six root-reachable graphs contain 29,910 distinct equal-cost arithmetic orders after cross-run deduplication. The deepest audited witness is 12 moves from the incumbent. No tested exit improved the score, and candidate/best_4x4.ir is byte-identical to the incumbent.
DID NOT WORK The widened fixed-task incumbent scan tested 2,413 windows of widths 2–20 and exhausted 2,405. All eight capped windows had width 19 or 20. The focused relay, reduction-rotation, and two terminal variants all held 665. A separate replica rerouting and one-copy deletion sweep held 665 over 795,132 trials with 391,018 legal replays. Rational dual certificates for exact per-tier capacities excluded 664 on 5,000 plateau routes and all 1,800 near routes, including 106 direct near neighbors. Initial experimental builds had missing declarations and a duplicate main macro. Corrected builds produced the reported results.
NEXT LEVER Let a B[3,2] relay and the C[0,2] and C[2,2] partial sums cross two nonadjacent windows while holding the intervening instruction sequence fixed.
