# Attempt 0279 — Lane `ub_outer_schedule` (`joint_panel_order`)

- **Created:** 2026-11-28T04:26:28Z
- **Base snapshot:** snap_0196_adeae94f_479ce782
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0279_ub_outer_schedule_joint_panel_order`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0279_ub_outer_schedule_joint_panel_order/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0279_ub_outer_schedule_joint_panel_order/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0279_ub_outer_schedule_joint_panel_order/work`

## Assigned Single-Lever Task
Construct a mixed row-, column- or inner-index panel traversal that releases a heavily used input earlier than the incumbent. Keep one panel-boundary change per probe and exactly recolor or score the resulting full trace.

## Selected approach
Interchange contraction panels (`panel_interchange`)

Selection reason — Attempt 267 used tree_reassociation and ended REJECT_NO_GAIN. Switch to panel_interchange, tried 2 times at ub_score 665 and 2 times across decided experiments.

Previous experiment using this method. Change the mathematical case, lemma, or search neighborhood; identify the difference in your report.
#214 Interchange contraction panels (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0214_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT candidate/best_4x4.ir scores 665, tying dispatch. Four-use B[3,1] is released at operation 108 instead of 125, zero-based. The best trace that interleaves products from two panels scores 666.
DID NOT WORK First cross-k probe 686. Cross-k block and matched-row sweeps reached 675 and 672 over 111 and 1,460 traces. Later and earlier crossing-block sweeps tied 665 over 1,675 and 1,761 traces. Strict packet interleavings reached 667 and 672 over 951 and 1,252 traces. Local retiming at seams 13 and 14 reached 665 and 667 over 2,415 and 2,667 legal traces.
NEXT LEVER At the k=3 column 1/0 boundary, keep the 666 mixed product order and test whether moving the C[3,1] final add across the first B[3,0] product recovers the displaced addition-read tier without extending A[2,3]'s last use.
Earlier open proposals:
#138 Output-basis shear with deferred inverse (REJECT_UNCHANGED). NEXT LEVER Start from the 668 copy control for columns 3 and 2 over k=0,1 and test coalescing the forwarded two-term sum with its source while retiming the two staged input copies through that cut.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0138_ub_outer_schedule_joint_panel_order/REPORT.md
#243 Inner-index shear in a contraction strip (REJECT_UNCHANGED). NEXT LEVER Apply opposite row pivots to a 2x2 output rectangle so each B sum serves two rows and each compensating A difference serves two columns. Test whether reuse on both sides amortizes the staging reads.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0243_ub_outer_schedule_joint_panel_order/REPORT.md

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
2026-11-28T03:11:42Z | attempt=0243 | lane=ub_outer_schedule | slug=joint_panel_order | approach=open_ub_outer_schedule_0243 | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T03:56:19Z | attempt=0251 | lane=ub_outer_schedule | slug=joint_panel_order | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying dispatch and improving the 666 mixed-panel anchor. The final C[2,0] multiplication now lives for one instruction gap, do
2026-11-28T04:16:06Z | attempt=0267 | lane=ub_outer_schedule | slug=joint_panel_order | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying dispatch. The column-0 panel reduces the sum of live unfinished values at fixed-operation cuts from 580 to 574, with a p
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [448, 665]. Latest KEEP was attempt 196 in lb_minimizers at frozen snapshot snap_0196_adeae94f_479ce782.
Read the accepted contribution in attempts/attempt_0196_lb_minimizers_parallel_character_replay/REPORT.md.
Use 279 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0267, harness decision REJECT_NO_GAIN, report attempts/attempt_0267_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT candidate/best_4x4.ir scores 665, tying dispatch. The column-0 panel reduces the sum of live unfinished values at fixed-operation cuts from 580 to 574, with a peak of six in both programs.
DID NOT WORK Seed-267 mutation reached 665 across 551 pilot, 4,372 broad, 3,244 mixed-anchor, and 3,469 crossover traces. The main price sweep packed 6,422 schedules, screened 3,936, and found eight optimal 665 colorings among 448 distinct full-trace tests. The bridge shortlist found 31 optimal 665 colorings among 67 distinct traces. Column-0 and column-2 shortlists excluded 664 after 29 and five traces. The warmed packed column-0 model at band one excluded 664 after 26 traces, and column-2 at band two excluded 664 after six. The warmed packed bridge on outputs 0, 8, 12, and 13 excluded 664 after five traces at band two and six traces each at bands six and ten. Band ten also admits the first eight eligible cuts per addition. Cold full-domain column-0, column-3, and bridge runs returned UNKNOWN at 664 after two traces each. Warmed column-0 at band three returned UNKNOWN after one trace with the initia
NEXT LEVER Add C[1,0] to the mixed-anchor bridge domain and reuse the integer capacity prices on the mapped fixed cuts.

Attempt 0251, harness decision REJECT_NO_GAIN, report attempts/attempt_0251_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT candidate/best_4x4.ir scores 665, tying dispatch and improving the 666 mixed-panel anchor. The final C[2,0] multiplication now lives for one instruction gap, down from six in dispatch and eight in the anchor.
DID NOT WORK The eight-window pilot achieved 665 over 44 changed orders. The 19-window dispatch sweep tied 665 over 170, the reverse-cut 666 anchor reached 665 over 57, and the mixed 666 anchor reached 665 over 166. Follow-up mixed and coupled-tail sweeps reached 665 before their time caps. Both seven-window joint profile models at cutoff 664 returned UNKNOWN.
NEXT LEVER Allow the final C[2,0] drain and the preceding C[3,1] completion to move together across the B[3,0] capture, using storage-price cuts to retain schedules that can still reach 664.

Attempt 0243, harness decision REJECT_UNCHANGED, report attempts/attempt_0243_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT The best inner-index shear scores 675 versus the 665 dispatch program. The best shear sharing one operand across opposite pivots scores 682. candidate/best_4x4.ir retains dispatch.
DID NOT WORK The predeclared column-0 test scored 704. The 96 shared-strip traces reached 691. The 189 capture or home-source traces reached 689, with best copy control 673. The 381 single-output traces reached 675, with best copy control 667. The 864 single-direction squares reached 693, with best copy control 672. The same-address projections of the 675 and 689 witnesses cost 669 and 673, respectively.
NEXT LEVER Apply opposite row pivots to a 2x2 output rectangle so each B sum serves two rows and each compensating A difference serves two columns. Test whether reuse on both sides amortizes the staging reads.
