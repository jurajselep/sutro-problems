# Attempt 0183 — Lane `ub_outer_tempering` (`incumbent_tempering`)

- **Created:** 2026-11-28T01:14:30Z
- **Base snapshot:** snap_0146_adeae94f_3968f706
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0183_ub_outer_tempering_incumbent_tempering`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0183_ub_outer_tempering_incumbent_tempering/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0183_ub_outer_tempering_incumbent_tempering/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0183_ub_outer_tempering_incumbent_tempering/work`

## Assigned Single-Lever Task
Construct a graph of distinct equal-cost native schedules and their legal compound moves. Search for an exit to a cheaper schedule from a component that the incumbent cannot reach by a single improving move. Deduplicate by arithmetic order and score each emitted IR.

## Selected approach
Bridge ties between schedules (`neutral_bridge`)

Selection reason — Attempt 158 used rank_seven_tile and ended REJECT_NO_GAIN. Switch to neutral_bridge, tried 1 times at ub_score 665 and 1 times across decided experiments.

Previous experiment using this method. Change the mathematical case, lemma, or search neighborhood; identify the difference in your report.
#97 Bridge ties between schedules (REJECT_UNCHANGED) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0097_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best verified score 665. The neutral graph search found no cheaper exit. candidate/best_4x4.ir remains byte-identical to the frozen incumbent.
DID NOT WORK All four native searches tied 665. The short probe reached 18,612 orders through 293,508 legal proposals. The wider incumbent run reached 110,000 through 17,462,252. The alternate copy tie reached 420,000 through 7,014,043. The early-merge tie reached 115,084 through 3,506,850. The alternate roots shared zero orders in their saved graphs. Exact rep
NEXT LEVER Keep a second realization of a neutral order when tier-one occupancy at a staging cut differs, then test compound exits from both realizations.
Earlier open proposals:
#134 Elementary inner-panel shear across the incumbent's staging cuts (REJECT_UNCHANGED). NEXT LEVER Test a three-coordinate triangular shear that reuses one compensating source across two transformed panels, with both form captures aligned to a complete staging-copy consumer group.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0134_ub_outer_tempering_incumbent_tempering/REPORT.md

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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [447, 665]. Latest KEEP was attempt 146 in lb_minimizers at frozen snapshot snap_0146_adeae94f_3968f706.
Read the accepted contribution in attempts/attempt_0146_lb_minimizers_near_saturation_cost_certificate/REPORT.md.
Use 183 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0158, harness decision REJECT_NO_GAIN, report attempts/attempt_0158_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best one-tile proposal costs 722 versus incumbent 665, a net increase of 57 read-cost units. The first probe scored 804 (+139). Multiplications fell from 64 to 63.
DID NOT WORK First placement cost 804. Joint output and placement search scored 729 and 737 for the two tiles. Signed-tree enumeration lowered a 730 checkpoint to 726, input repartition lowered it to 725, and operand-chain reversal to 722. Sampled local orders held 725. Two-stage input routes, paired product-to-accumulator slides, and rerunning signed-tree enumeration held 722 across 1,460, 760 and 407 checked traces respectively. Staging shared intermediates held 722 across 2,290 checked traces. The noncontiguous CP-SAT cuts held 726 and 722 with respective bounds 601 and 528. Attempt 84's 720 control stayed at 720 in input repartition, both operand-chain neighborhoods, and signed output-tree enumeration. The first signed-tree control run hit an SSA ID collision and was rerun with disjoint fresh IDs.
NEXT LEVER Move a shared tile product and both of its consumers together across the neighboring input capture.

Attempt 0134, harness decision REJECT_UNCHANGED, report attempts/attempt_0134_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best checked shear costs 674, nine units above 665. The candidate IR is byte-identical to the frozen incumbent.
DID NOT WORK The 12 full-rectangle first-use traces scored 714–771. Two capture policies tested 2,700 rectangles each, with certified minima of 675 for each. Another 1,726 one-form retiming and routing trials across 11 seeds reached 675. The 226 sparse traces had certified minimum 716. Forbidding form reads from fully replaced replica routes yielded 443 distinct traces, eliminated up to seven copies, and had certified minimum 689. The two 33-trace local slide neighborhoods each had certified minimum 674.
NEXT LEVER Test a three-coordinate triangular shear that reuses one compensating source across two transformed panels, with both form captures aligned to a complete staging-copy consumer group.

Attempt 0117, harness decision REJECT_NO_GAIN, report attempts/attempt_0117_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best canonical score is 669, four units above the frozen 665. The first complete adjoint scored 787.
DID NOT WORK Bare forward/reverse eager and delayed balanced orders scored 787 and 837. The reverse native search reached 690. The 52-order panel sweep reached 692, native row repacking 685 and replica pricing 684. The 72-order mixed tile sweep reached 691. Reflected inner panels started at 698, seed 11702 reached 672, seed 11705 reached 670, and exact retiming reached 669 by changing output 11's reduction tree. Alternate retiming and restart reached 671. Whole-input rerouting from 674 tied 674. The fixed-arithmetic run from 669 tied 669 over 3,121,059 legal proposals. Extra-slot replica pricing excluded caps 671, 669 and 668 on the respective 672, 670 and 669 arithmetic orders. The opening window [0,21) excluded 668, and [105,136) returned UNKNOWN at 668 with bound 641.
NEXT LEVER Jointly reroute two input stages across an adjoint panel boundary while allowing both adjacent output reductions to retime.
