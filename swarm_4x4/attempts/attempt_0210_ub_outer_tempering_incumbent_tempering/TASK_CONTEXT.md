# Attempt 0210 — Lane `ub_outer_tempering` (`incumbent_tempering`)

- **Created:** 2026-11-28T01:51:00Z
- **Base snapshot:** snap_0146_adeae94f_3968f706
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0210_ub_outer_tempering_incumbent_tempering`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0210_ub_outer_tempering_incumbent_tempering/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0210_ub_outer_tempering_incumbent_tempering/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0210_ub_outer_tempering_incumbent_tempering/work`

## Assigned Single-Lever Task
Freeze the boundary values of one expensive arithmetic window and solve its dependency ordering and address coloring jointly by branch-and-bound or CP-SAT. Emit and canonically score any feasible program beating the incumbent.

## Selected approach
Exact large-neighborhood scheduling (`window_exact`)

Selection reason — Attempt 183 used neutral_bridge and ended REJECT_UNCHANGED. Switch to window_exact, tried 1 times at ub_score 665 and 1 times across decided experiments.

Previous experiment using this method. Change the mathematical case, lemma, or search neighborhood; identify the difference in your report.
#105 Exact large-neighborhood scheduling (REJECT_UNCHANGED) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0105_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best canonical score 665, equal to the incumbent. The candidate IR remains byte-identical to the frozen snapshot.
DID NOT WORK Fixed-route [109,131) proved optimum 665. At cap 664, [106,136) and [98,136) were INFEASIBLE with fixed or equivalent-copy routing. Fixed-route [88,136) and [76,136) were UNKNOWN with bounds 654 and 634. Route-enabled bounds were 654 and 630.
NEXT LEVER Enumerate cheap-address occupancies at the A[1,3] capture, then join exact half-window solves on their common boundary state.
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
2026-11-28T01:48:56Z | attempt=0183 | lane=ub_outer_tempering | slug=incumbent_tempering | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [447, 665]. Latest KEEP was attempt 146 in lb_minimizers at frozen snapshot snap_0146_adeae94f_3968f706.
Read the accepted contribution in attempts/attempt_0146_lb_minimizers_near_saturation_cost_certificate/REPORT.md.
Use 210 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0183, harness decision REJECT_UNCHANGED, report attempts/attempt_0183_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT The best verified score was 665. The equal-cost graph and tested compound exits yielded no cheaper IR. The candidate is the frozen incumbent.
DID NOT WORK The eight-second probe tied 665 across 474,106 legal graph proposals. Expanded search tied 665 across 7,966,228 legal proposals, with 6,052,864 attempts originating at alternate realizations. Sparse interleaving from the early-merge seed tied 665 across 1,811,582 legal proposals. Rational repricing excluded 664 for 300 probe, 4,152 expanded, 724 interleaving and 1,099 mixed-realization traces. The direct tier-one exchange produced zero legal exchanges. Forced alternate tier-one placement was excluded at 665 on 140 fixed-route probe traces.
NEXT LEVER Allow reads of either captured input to switch replicas inside the pinned two-capture windows.

Attempt 0158, harness decision REJECT_NO_GAIN, report attempts/attempt_0158_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best one-tile proposal costs 722 versus incumbent 665, a net increase of 57 read-cost units. The first probe scored 804 (+139). Multiplications fell from 64 to 63.
DID NOT WORK First placement cost 804. Joint output and placement search scored 729 and 737 for the two tiles. Signed-tree enumeration lowered a 730 checkpoint to 726, input repartition lowered it to 725, and operand-chain reversal to 722. Sampled local orders held 725. Two-stage input routes, paired product-to-accumulator slides, and rerunning signed-tree enumeration held 722 across 1,460, 760 and 407 checked traces respectively. Staging shared intermediates held 722 across 2,290 checked traces. The noncontiguous CP-SAT cuts held 726 and 722 with respective bounds 601 and 528. Attempt 84's 720 control stayed at 720 in input repartition, both operand-chain neighborhoods, and signed output-tree enumeration. The first signed-tree control run hit an SSA ID collision and was rerun with disjoint fresh IDs.
NEXT LEVER Move a shared tile product and both of its consumers together across the neighboring input capture.

Attempt 0134, harness decision REJECT_UNCHANGED, report attempts/attempt_0134_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best checked shear costs 674, nine units above 665. The candidate IR is byte-identical to the frozen incumbent.
DID NOT WORK The 12 full-rectangle first-use traces scored 714–771. Two capture policies tested 2,700 rectangles each, with certified minima of 675 for each. Another 1,726 one-form retiming and routing trials across 11 seeds reached 675. The 226 sparse traces had certified minimum 716. Forbidding form reads from fully replaced replica routes yielded 443 distinct traces, eliminated up to seven copies, and had certified minimum 689. The two 33-trace local slide neighborhoods each had certified minimum 674.
NEXT LEVER Test a three-coordinate triangular shear that reuses one compensating source across two transformed panels, with both form captures aligned to a complete staging-copy consumer group.
