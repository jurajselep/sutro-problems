# Attempt 0300 — Lane `ub_outer_tempering` (`incumbent_tempering`)

- **Created:** 2026-11-28T05:22:36Z
- **Base snapshot:** snap_0196_adeae94f_479ce782
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0300_ub_outer_tempering_incumbent_tempering`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0300_ub_outer_tempering_incumbent_tempering/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0300_ub_outer_tempering_incumbent_tempering/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0300_ub_outer_tempering_incumbent_tempering/work`

## Assigned Single-Lever Task
Propose and test one mathematical mechanism outside this lane's four registered methods. Read the four completed experiments and previous open proposals below. Consult PRIOR_ART.md if a related result could supply the mechanism. Before the probe, write work/APPROACH.md with TITLE and MECHANISM lines identifying a specific hypothesis and how it differs from each relevant prior approach. State a cheap test that can refute it, run it, and report a concrete result and NEXT LEVER. A seed or parameter change alone repeats the same mechanism.

## Selected approach
Open research in ub outer tempering (`open_ub_outer_tempering_0300`)

Selection reason — All 4 methods returned unsuccessful results at ub_score 665. Fund one new hypothesis.

Completed methods on this bound:
#253 Replace a classical tile (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0253_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best new one-tile proposal scores 727 versus incumbent 665, a net increase of 62 read-cost units. The first probe scored 740 (+75). Multiplications fell from 64 to 63.
DID NOT WORK Capture anchoring scored 740 and the first packet search reached 736 in 3,310 scored traces. A 320-trace cyclic sweep also reached 736. Signed output resynthesis and paired capture moves reached 731 on the ordinary circuit and 734 on the cyclic seed. Capture erasure brought that cyclic seed to 733. Elastic cyclic placement found 730 in 2,523 scored
NEXT LEVER Enumerate signed cyclic operand trees under the exterior capture order to make more input forms from cheap live replicas.
#265 Bridge ties between schedules (REJECT_UNCHANGED) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0265_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best verified score 665. The search found an equal-cost replica-switch bridge from an alternate seed and no cheaper exit. candidate/best_4x4.ir remains byte-identical to the frozen incumbent.
DID NOT WORK Fixed and flexible destinations exhausted 901 and 910 incumbent windows at width at most 12. The wide flexible run held 665 across 13,299 windows, including 564 capped, and found 868 vertices. Fixed-destination and tier-preserving capture erasure held 665 across 430,596 and 454,881 windows, with 24,015 and 26,541 vertices. Neither erasure run reach
NEXT LEVER Allow one optional relay across a window boundary to replace an existing capture.
#276 Exact large-neighborhood scheduling (REJECT_UNCHANGED) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0276_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best canonical score 665, equal to the incumbent. Three changed schedules tied 665. candidate/best_4x4.ir remains byte-identical to the frozen control.
DID NOT WORK At cutoff 664, the [19,70) tree/routing and copy-replacement branches, forced packet crossover, both single-phase opposite-axis branches, fixed arithmetic order with and without a relay, the focused relay and reduction branches, and the tier-one hinge were INFEASIBLE.
NEXT LEVER Enumerate cheap-address frontier states at the k=2 onset and join exact half-window solves on shared resident replica identities, addresses and outstanding reads.
#288 Transposed arithmetic trace (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0288_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best canonically checked adjoint with changed copy-to-reader edges scores 666 against the frozen 665. The first full adjoint scored 759. A distinct arithmetic trace with the incumbent's copy edges tied 665.
DID NOT WORK The 2,357-trace strip sweep reached 719 and native seed 288 reached 699. Packet-priority exact allocation reached 686 over 669 traces, and native seed 28802 reached 671. The compound seam runs 28803 and 28804 reached 673 and 670. Panel splicing reached 669 over 1,874 scored traces. The middle CP-SAT window was UNKNOWN at 669 with bound 650. The 1,8
NEXT LEVER Enumerate two nearby relay edits jointly across the first inner-panel seam, allowing both affected partial sums to move while retaining exact tier capacities.
Earlier open proposals:
#134 Elementary inner-panel shear across the incumbent's staging cuts (REJECT_UNCHANGED). NEXT LEVER Test a three-coordinate triangular shear that reuses one compensating source across two transformed panels, with both form captures aligned to a complete staging-copy consumer group.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0134_ub_outer_tempering_incumbent_tempering/REPORT.md
#242 Output partial-sum sharing via elementary row and column encoding (REJECT_UNCHANGED). NEXT LEVER Probe a 4-by-2-by-3 quadratic Winograd rectangle across the k=0 and k=3 staging panels, using each B-side correction in all four row reductions so the cancellation serves products that a classical copy cannot recover.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0242_ub_outer_tempering_incumbent_tempering/REPORT.md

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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [448, 665]. Latest KEEP was attempt 196 in lb_minimizers at frozen snapshot snap_0196_adeae94f_479ce782.
Read the accepted contribution in attempts/attempt_0196_lb_minimizers_parallel_character_replay/REPORT.md.
Use 300 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0288, harness decision REJECT_NO_GAIN, report attempts/attempt_0288_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best canonically checked adjoint with changed copy-to-reader edges scores 666 against the frozen 665. The first full adjoint scored 759. A distinct arithmetic trace with the incumbent's copy edges tied 665.
DID NOT WORK The 2,357-trace strip sweep reached 719 and native seed 288 reached 699. Packet-priority exact allocation reached 686 over 669 traces, and native seed 28802 reached 671. The compound seam runs 28803 and 28804 reached 673 and 670. Panel splicing reached 669 over 1,874 scored traces. The middle CP-SAT window was UNKNOWN at 669 with bound 650. The 1,803-trace fixed-order frontier tied 665 while recovering the original copy fanout. Pricing 126 seam neighborhoods on that tie returned LP lower bounds of 665 at cutoff 664. Forced-route pricing returned 666 in 108 neighborhoods. The CP-SAT relay window [9,33) was INFEASIBLE at 665. The guarded seed 28806 held 666 across 6,374,772 valid native proposals. The first retiming pass used the last consumer as the move limit and hit a read-before-definition error. Using the first consumer fixed it, and 579 exact probes held 666. The one- and two-edge su
NEXT LEVER Enumerate two nearby relay edits jointly across the first inner-panel seam, allowing both affected partial sums to move while retaining exact tier capacities.

Attempt 0276, harness decision REJECT_UNCHANGED, report attempts/attempt_0276_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best canonical score 665, equal to the incumbent. Three changed schedules tied 665. candidate/best_4x4.ir remains byte-identical to the frozen control.
DID NOT WORK At cutoff 664, the [19,70) tree/routing and copy-replacement branches, forced packet crossover, both single-phase opposite-axis branches, fixed arithmetic order with and without a relay, the focused relay and reduction branches, and the tier-one hinge were INFEASIBLE.
NEXT LEVER Enumerate cheap-address frontier states at the k=2 onset and join exact half-window solves on shared resident replica identities, addresses and outstanding reads.

Attempt 0265, harness decision REJECT_UNCHANGED, report attempts/attempt_0265_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best verified score 665. The search found an equal-cost replica-switch bridge from an alternate seed and no cheaper exit. candidate/best_4x4.ir remains byte-identical to the frozen incumbent.
DID NOT WORK Fixed and flexible destinations exhausted 901 and 910 incumbent windows at width at most 12. The wide flexible run held 665 across 13,299 windows, including 564 capped, and found 868 vertices. Fixed-destination and tier-preserving capture erasure held 665 across 430,596 and 454,881 windows, with 24,015 and 26,541 vertices. Neither erasure run reached its state cap.
NEXT LEVER Allow one optional relay across a window boundary to replace an existing capture.
