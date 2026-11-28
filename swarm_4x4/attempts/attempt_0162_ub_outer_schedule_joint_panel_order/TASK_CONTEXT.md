# Attempt 0162 — Lane `ub_outer_schedule` (`joint_panel_order`)

- **Created:** 2026-11-28T00:39:58Z
- **Base snapshot:** snap_0137_adeae94f_9def7e33
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0162_ub_outer_schedule_joint_panel_order`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0162_ub_outer_schedule_joint_panel_order/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0162_ub_outer_schedule_joint_panel_order/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0162_ub_outer_schedule_joint_panel_order/work`

## Assigned Single-Lever Task
Take an arithmetic window with a fixed boundary and enumerate dependency-ready operations by dynamic programming. Key states by the live frontier and keep undominated storage costs; replay promising orders as normal Sutro programs.

## Selected approach
Dynamic programming over ready operations (`frontier_dp`)

Selection reason — Attempt 138 used open_ub_outer_schedule_0138 and ended REJECT_UNCHANGED. Switch to frontier_dp, tried 1 times at ub_score 665 and 1 times across decided experiments.

Previous experiment using this method. Change the mathematical case, lemma, or search neighborhood; identify the difference in your report.
#88 Dynamic programming over ready operations (REJECT_UNCHANGED) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0088_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT Best changed IR is work/tier_best.ir at 665, tying the frozen upper bound. candidate/best_4x4.ir is byte-identical to the dispatch snapshot.
DID NOT WORK The physical DP completed 955 windows and capped 151, expanding 45,809,553 states. The first tier sweep completed 449 windows and capped 269, yielding 123 replayed ties. Four prior 665 anchors supplied 308 more replays at 665 across separate runs. Priced windows of widths 10–55 on the frozen trace also tied 665.
NEXT LEVER Use coupled overlapping windows around the two late B-stage boundaries, carrying through-value tier counts across the shared cut so one DP can evaluate storage changes at both boundaries.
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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [444, 665]. Latest KEEP was attempt 137 in lb_minimizers at frozen snapshot snap_0137_adeae94f_9def7e33.
Read the accepted contribution in attempts/attempt_0137_lb_minimizers_extremal_counts/REPORT.md.
Use 162 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0138, harness decision REJECT_UNCHANGED, report attempts/attempt_0138_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT Output-basis shearing did not improve the 665 dispatch witness. The best whole-line shear scored 699, the best proper-subtree shear scored 679, and the best matched copy-only control scored 668. candidate/best_4x4.ir is byte-identical to dispatch.
DID NOT WORK The 12 directed adjacent shears scored 699–713. The expanded whole-line sweep covered 72 distinct traces including the first 12 and scored 699–728. The 151 proper-subtree shears scored 679–720. Their 151 paired copy controls scored 668–687 and improved each matched shear by 7–46 units. No allocation timed out.
NEXT LEVER Start from the 668 copy control for columns 3 and 2 over k=0,1 and test coalescing the forwarded two-term sum with its source while retiming the two staged input copies through that cut.

Attempt 0121, harness decision REJECT_NO_GAIN, report attempts/attempt_0121_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT The proposed IR scores 665, tying the 665 control. The three-term partial sum for C[3,1] lives for 46 operations instead of 58.
DID NOT WORK Across 11,613 distinct traces with an exact allocation, 578 tied 665. The 20-trace probe scored 677–692, with the best cut shortening a different sum from 81 to 3 operations. The full closure sweep exactly scored 665 traces with 13 ties. The proposal trades one fewer addition-read unit for one extra copy-read unit.
NEXT LEVER Extend the exact lattice to two independently ordered producer-consumer chains connected by one staged input, and jointly price their shared cut.

Attempt 0108, harness decision REJECT_NO_GAIN, report attempts/attempt_0108_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT The changed candidate scores 665, tying the incumbent. Interchanging adjacent k=0 column panels releases the four-use B[0,2] five instructions earlier, at operation 8 instead of 13, zero-based.
DID NOT WORK The cheap B[2,2] swap scored 666. The adjacent splice sweep scored 1586 traces with 13 ties at 665. The stable-merge, full-row, and mixed-strip searches covered 981, 1,056, and 1,624 traces with best scores 665, 669, and 665. Inner-index row strips covered 621 traces and reached 692. Focused late-window retiming covered 2,665 traces, reaching 666 while releasing A[2,3] at 126 instead of 128. At cap 664, pinned-tier CP-SAT ruled out 12 of 15 windows across two encodings, leaving three open. The 27 flexible-tier queries timed out.
NEXT LEVER At the k=3 column 1/0 crossing, force the freed A[2,3] cell to carry the pending C[2,0] reduction while pricing the live B stages through the same cut.
