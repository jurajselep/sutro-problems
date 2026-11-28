# Attempt 0214 — Lane `ub_outer_schedule` (`joint_panel_order`)

- **Created:** 2026-11-28T01:51:01Z
- **Base snapshot:** snap_0146_adeae94f_3968f706
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0214_ub_outer_schedule_joint_panel_order`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0214_ub_outer_schedule_joint_panel_order/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0214_ub_outer_schedule_joint_panel_order/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0214_ub_outer_schedule_joint_panel_order/work`

## Assigned Single-Lever Task
Construct a mixed row-, column- or inner-index panel traversal that releases a heavily used input earlier than the incumbent. Keep one panel-boundary change per probe and exactly recolor or score the resulting full trace.

## Selected approach
Interchange contraction panels (`panel_interchange`)

Selection reason — Attempt 184 used tree_reassociation and ended REJECT_NO_GAIN. Switch to panel_interchange, tried 1 times at ub_score 665 and 1 times across decided experiments.

Previous experiment using this method. Change the mathematical case, lemma, or search neighborhood; identify the difference in your report.
#108 Interchange contraction panels (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0108_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT The changed candidate scores 665, tying the incumbent. Interchanging adjacent k=0 column panels releases the four-use B[0,2] five instructions earlier, at operation 8 instead of 13, zero-based.
DID NOT WORK The cheap B[2,2] swap scored 666. The adjacent splice sweep scored 1586 traces with 13 ties at 665. The stable-merge, full-row, and mixed-strip searches covered 981, 1,056, and 1,624 traces with best scores 665, 669, and 665. Inner-index row strips covered 621 traces and reached 692. Focused late-window retiming covered 2,665 traces, reaching 666 w
NEXT LEVER At the k=3 column 1/0 crossing, force the freed A[2,3] cell to carry the pending C[2,0] reduction while pricing the live B stages through the same cut.
Earlier open proposals:
#138 Output-basis shear with deferred inverse (REJECT_UNCHANGED). NEXT LEVER Start from the 668 copy control for columns 3 and 2 over k=0,1 and test coalescing the forwarded two-term sum with its source while retiming the two staged input copies through that cut.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0138_ub_outer_schedule_joint_panel_order/REPORT.md

## Shared Memory Files to Read First
1. `/home/mnau/Projects/sutro-problems/swarm_4x4/CONTRACT.md`
2. `/home/mnau/Projects/sutro-problems/swarm_4x4/BRIEF.md`
3. `/home/mnau/Projects/sutro-problems/swarm_4x4/GAPS.md`
4. `/home/mnau/Projects/sutro-problems/swarm_4x4/BETS.md`
5. `/home/mnau/Projects/sutro-problems/swarm_4x4/DEAD_ENDS.md`
6. `/home/mnau/Projects/sutro-problems/swarm_4x4/PRIOR_ART.md`

## Last 50 Attempts in Lane `ub_outer_schedule`
```text
2026-11-27T20:03:17Z | attempt=0040 | lane=ub_outer_schedule | slug=early_output | ctrl=667 | cand=667 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The best changed 0029 outer witness scores 667, down from 670 and tied with the frozen upper bound. It is saved at work/best_early_outer.ir. The candidate remai
2026-11-27T20:32:44Z | attempt=0050 | lane=ub_outer_schedule | slug=early_output | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to snap_0042_7bf91daf_4a5b4db6. Scoring skipped.
2026-11-27T22:21:32Z | attempt=0061 | lane=ub_outer_schedule | slug=joint_panel_order | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to snap_0051_ee3356cc_94a34d28. Scoring skipped.
2026-11-27T22:41:48Z | attempt=0071 | lane=ub_outer_schedule | slug=joint_panel_order | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-27T22:55:57Z | attempt=0079 | lane=ub_outer_schedule | slug=joint_panel_order | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-27T23:12:46Z | attempt=0088 | lane=ub_outer_schedule | slug=joint_panel_order | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-27T23:27:38Z | attempt=0095 | lane=ub_outer_schedule | slug=joint_panel_order | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The changed candidate scores 665 locally, tying the dispatch control. It reassociates seven outputs, including balanced trees for C[0,0] and C[2,1].
2026-11-27T23:53:12Z | attempt=0108 | lane=ub_outer_schedule | slug=joint_panel_order | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The changed candidate scores 665, tying the incumbent. Interchanging adjacent k=0 column panels releases the four-use B[0,2] five instructions earlier, at opera
2026-11-28T00:11:37Z | attempt=0121 | lane=ub_outer_schedule | slug=joint_panel_order | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The proposed IR scores 665, tying the 665 control. The three-term partial sum for C[3,1] lives for 46 operations instead of 58.
2026-11-28T00:24:03Z | attempt=0138 | lane=ub_outer_schedule | slug=joint_panel_order | approach=open_ub_outer_schedule_0138 | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T01:03:46Z | attempt=0164 | lane=ub_outer_schedule | slug=joint_high_read_meet | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The selected 665-cost witness ties the frozen control and shortens the combined lifetime of nine spilled products from 911 to 900 instruction intervals.
2026-11-28T01:11:46Z | attempt=0162 | lane=ub_outer_schedule | slug=joint_panel_order | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying dispatch. B[3,1] moves from tier two to tier one and its live span falls from 16 gaps to 5. All four staged B[3,j] spans
2026-11-28T01:44:46Z | attempt=0184 | lane=ub_outer_schedule | slug=joint_panel_order | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying dispatch. The joint panel balances C[0,0] and reassociates C[1,2] and C[2,2]. Its summed count of live unfinished values
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [447, 665]. Latest KEEP was attempt 146 in lb_minimizers at frozen snapshot snap_0146_adeae94f_3968f706.
Read the accepted contribution in attempts/attempt_0146_lb_minimizers_near_saturation_cost_certificate/REPORT.md.
Use 214 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0184, harness decision REJECT_NO_GAIN, report attempts/attempt_0184_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT candidate/best_4x4.ir scores 665, tying dispatch. The joint panel balances C[0,0] and reassociates C[1,2] and C[2,2]. Its summed count of live unfinished values at fixed-operation cuts falls from 597 to 591, with peak eight.
DID NOT WORK The first forest beam reached 668 over 483 traces. Its two balanced sweeps reached 665 over 1,137 and 1,213 traces. The first native encoder discarded live products; retaining them fixed replay. The required-new-balance sweep produced 52 replays at 665. At cost cap 664, the fixed-neighbor checks exhausted the late pair and the selected three-output panel. The base/single-release and paired-release sweeps exhausted 184 and 386 neighborhoods, with one trim and one timeout in the former. Across three anchors, wider releases exhausted 1,029 neighborhoods, trimmed 53, and timed out 58. The banded four- to eight-output sweep exhausted four, trimmed 43, and timed out once. The two direct late-pair output-tier sweeps exhausted 146 neighborhoods. The separately banded late pair on attempt 95's two-balanced anchor exhausted 664 with A[1,3], B[3,1], and B[3,2] tiers free.
NEXT LEVER Price the surviving late-panel trees using exact allocator duals and free the neighboring tier assignments with the largest capacity prices at the B[3,2] boundary.

Attempt 0162, harness decision REJECT_NO_GAIN, report attempts/attempt_0162_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT candidate/best_4x4.ir scores 665, tying dispatch. B[3,1] moves from tier two to tier one and its live span falls from 16 gaps to 5. All four staged B[3,j] spans fall from 48 gaps to 36 in total.
DID NOT WORK The cheap, coupled, ingress/egress, alternate-anchor and repeat passes tied 665. The 668 copy-only anchor remained at 668 across 180 changed orders. At the strict 664 cutoff, 58 windows exhausted their restricted domains and two were trimmed, with no witness. Forced promotion of A[1,3] gave 666 after exact coloring. Joint promotion of A[1,3] and A[2,3] gave no replay within 670 in 36 complete restricted windows. Initial B[3,1] and B[3,2] promotions gave no replay within 673 in 48 complete restricted windows each. Freeing the B[3,1] products then gave 30 exact 665 replays out of 121 changed orders. See work/*.log for per-run state and replay counts.
NEXT LEVER Start from the verified 666 anchor with B[3,2], B[3,1] and B[3,0] in tier one. Retime the B[3,2] reduction starts around the last A-copy use to recover two addition-read units.

Attempt 0164, harness decision REJECT_NO_GAIN, report attempts/attempt_0164_ub_outer_schedule_joint_high_read_meet/REPORT.md
RESULT The selected 665-cost witness ties the frozen control and shortens the combined lifetime of nine spilled products from 911 to 900 instruction intervals.
DID NOT WORK Eighty full-tier R25-penalized layouts kept R25=20 on the shortlist. Exact single-cut interval flow over 1,975 distinct lifetime/cost strata gave minimum R25=20 in 55 strata and a larger minimum in the remaining 1,920. Holding prerequisite additions fixed initially rejected most synchronized moves, so the final generator advances their local subtree.
NEXT LEVER Start from the saved 900-interval tie and pair the freed middle interval with a new original-input route crossing the same cut. The gate remains the only authority to replace the incumbent.
