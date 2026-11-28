# Attempt 0243 — Lane `ub_outer_schedule` (`joint_panel_order`)

- **Created:** 2026-11-28T02:57:41Z
- **Base snapshot:** snap_0196_adeae94f_479ce782
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0243_ub_outer_schedule_joint_panel_order`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0243_ub_outer_schedule_joint_panel_order/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0243_ub_outer_schedule_joint_panel_order/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0243_ub_outer_schedule_joint_panel_order/work`

## Assigned Single-Lever Task
Propose and test one mathematical mechanism outside this lane's four registered methods. Read the four completed experiments and previous open proposals below. Consult PRIOR_ART.md if a related result could supply the mechanism. Before the probe, write work/APPROACH.md with TITLE and MECHANISM lines identifying a specific hypothesis and how it differs from each relevant prior approach. State a cheap test that can refute it, run it, and report a concrete result and NEXT LEVER. A seed or parameter change alone repeats the same mechanism.

## Selected approach
Open research in ub outer schedule (`open_ub_outer_schedule_0243`)

Selection reason — All 4 methods returned unsuccessful results at ub_score 665. Fund one new hypothesis.

Completed methods on this bound:
#162 Dynamic programming over ready operations (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0162_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT candidate/best_4x4.ir scores 665, tying dispatch. B[3,1] moves from tier two to tier one and its live span falls from 16 gaps to 5. All four staged B[3,j] spans fall from 48 gaps to 36 in total.
DID NOT WORK The cheap, coupled, ingress/egress, alternate-anchor and repeat passes tied 665. The 668 copy-only anchor remained at 668 across 180 changed orders. At the strict 664 cutoff, 58 windows exhausted their restricted domains and two were trimmed, with no witness. Forced promotion of A[1,3] gave 666 after exact coloring. Joint promotion of A[1,3] and A[
NEXT LEVER Start from the verified 666 anchor with B[3,2], B[3,1] and B[3,0] in tier one. Retime the B[3,2] reduction starts around the last A-copy use to recover two addition-read units.
#184 Reduction-tree reassociation (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0184_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT candidate/best_4x4.ir scores 665, tying dispatch. The joint panel balances C[0,0] and reassociates C[1,2] and C[2,2]. Its summed count of live unfinished values at fixed-operation cuts falls from 597 to 591, with peak eight.
DID NOT WORK The first forest beam reached 668 over 483 traces. Its two balanced sweeps reached 665 over 1,137 and 1,213 traces. The first native encoder discarded live products; retaining them fixed replay. The required-new-balance sweep produced 52 replays at 665. At cost cap 664, the fixed-neighbor checks exhausted the late pair and the selected three-output
NEXT LEVER Price the surviving late-panel trees using exact allocator duals and free the neighboring tier assignments with the largest capacity prices at the B[3,2] boundary.
#214 Interchange contraction panels (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0214_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT candidate/best_4x4.ir scores 665, tying dispatch. Four-use B[3,1] is released at operation 108 instead of 125, zero-based. The best trace that interleaves products from two panels scores 666.
DID NOT WORK First cross-k probe 686. Cross-k block and matched-row sweeps reached 675 and 672 over 111 and 1,460 traces. Later and earlier crossing-block sweeps tied 665 over 1,675 and 1,761 traces. Strict packet interleavings reached 667 and 672 over 951 and 1,252 traces. Local retiming at seams 13 and 14 reached 665 and 667 over 2,415 and 2,667 legal traces.
NEXT LEVER At the k=3 column 1/0 boundary, keep the 666 mixed product order and test whether moving the C[3,1] final add across the first B[3,0] product recovers the displaced addition-read tier without extending A[2,3]'s last use.
#230 Separate a producer-consumer subgraph (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0230_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT candidate/best_4x4.ir scores 665, tying dispatch. The three-term sums for C[3,1] and C[3,2] live for 46 and 29 instructions, down from 58 and 33.
DID NOT WORK The contiguous probe had 17 ties among 24 exact traces. Split placement had 94 ties among 1,356 exact traces with one unresolved. Delaying producers had 11 ties among 2,988 exact traces with 12 unresolved. Moving producer and consumer toward each other reached 675 across 696 exact traces with four unresolved.
NEXT LEVER Finish the mixed-anchor bridge window that frees both B stages and the first C[2,1] reduction alongside the C[3,1] and C[3,0] branches.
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
2026-11-28T02:23:08Z | attempt=0214 | lane=ub_outer_schedule | slug=joint_panel_order | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying dispatch. Four-use B[3,1] is released at operation 108 instead of 125, zero-based. The best trace that interleaves produ
2026-11-28T02:47:05Z | attempt=0230 | lane=ub_outer_schedule | slug=joint_panel_order | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying dispatch. The three-term sums for C[3,1] and C[3,2] live for 46 and 29 instructions, down from 58 and 33.
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [448, 665]. Latest KEEP was attempt 196 in lb_minimizers at frozen snapshot snap_0196_adeae94f_479ce782.
Read the accepted contribution in attempts/attempt_0196_lb_minimizers_parallel_character_replay/REPORT.md.
Use 243 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0230, harness decision REJECT_NO_GAIN, report attempts/attempt_0230_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT candidate/best_4x4.ir scores 665, tying dispatch. The three-term sums for C[3,1] and C[3,2] live for 46 and 29 instructions, down from 58 and 33.
DID NOT WORK The contiguous probe had 17 ties among 24 exact traces. Split placement had 94 ties among 1,356 exact traces with one unresolved. Delaying producers had 11 ties among 2,988 exact traces with 12 unresolved. Moving producer and consumer toward each other reached 675 across 696 exact traces with four unresolved.
NEXT LEVER Finish the mixed-anchor bridge window that frees both B stages and the first C[2,1] reduction alongside the C[3,1] and C[3,0] branches.

Attempt 0214, harness decision REJECT_NO_GAIN, report attempts/attempt_0214_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT candidate/best_4x4.ir scores 665, tying dispatch. Four-use B[3,1] is released at operation 108 instead of 125, zero-based. The best trace that interleaves products from two panels scores 666.
DID NOT WORK First cross-k probe 686. Cross-k block and matched-row sweeps reached 675 and 672 over 111 and 1,460 traces. Later and earlier crossing-block sweeps tied 665 over 1,675 and 1,761 traces. Strict packet interleavings reached 667 and 672 over 951 and 1,252 traces. Local retiming at seams 13 and 14 reached 665 and 667 over 2,415 and 2,667 legal traces. Mandatory-clique screening excluded 257 of 272 stable interleavings at 664, with seven surviving and eight unresolved. Sampling completions at seams 12 and 14 reached 674 and 666 over 470 and 968 traces. Retiming the 666 anchor reached 666 over 1,756 legal traces. Three native searches retained their input scores 665, 667 and 666. One banded 665 cutoff was infeasible and 34 cutoff queries timed out. Logs retain per-run counts and solver status.
NEXT LEVER At the k=3 column 1/0 boundary, keep the 666 mixed product order and test whether moving the C[3,1] final add across the first B[3,0] product recovers the displaced addition-read tier without extending A[2,3]'s last use.

Attempt 0184, harness decision REJECT_NO_GAIN, report attempts/attempt_0184_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT candidate/best_4x4.ir scores 665, tying dispatch. The joint panel balances C[0,0] and reassociates C[1,2] and C[2,2]. Its summed count of live unfinished values at fixed-operation cuts falls from 597 to 591, with peak eight.
DID NOT WORK The first forest beam reached 668 over 483 traces. Its two balanced sweeps reached 665 over 1,137 and 1,213 traces. The first native encoder discarded live products; retaining them fixed replay. The required-new-balance sweep produced 52 replays at 665. At cost cap 664, the fixed-neighbor checks exhausted the late pair and the selected three-output panel. The base/single-release and paired-release sweeps exhausted 184 and 386 neighborhoods, with one trim and one timeout in the former. Across three anchors, wider releases exhausted 1,029 neighborhoods, trimmed 53, and timed out 58. The banded four- to eight-output sweep exhausted four, trimmed 43, and timed out once. The two direct late-pair output-tier sweeps exhausted 146 neighborhoods. The separately banded late pair on attempt 95's two-balanced anchor exhausted 664 with A[1,3], B[3,1], and B[3,2] tiers free.
NEXT LEVER Price the surviving late-panel trees using exact allocator duals and free the neighboring tier assignments with the largest capacity prices at the B[3,2] boundary.
