# Attempt 0544 — Lane `ub_outer_schedule` (`joint_panel_order`)

- **Created:** 2026-11-28T15:19:32Z
- **Base snapshot:** snap_0196_adeae94f_479ce782
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0544_ub_outer_schedule_joint_panel_order`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0544_ub_outer_schedule_joint_panel_order/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0544_ub_outer_schedule_joint_panel_order/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0544_ub_outer_schedule_joint_panel_order/work`

## Assigned Single-Lever Task
Identify a small separator of live values in the multiply-add dependency DAG. Move a connected producer-consumer region across that separator to shorten a long-lived partial sum. Test the changed schedule with an exact allocation and canonical scoring.

## Selected approach
Separate a producer-consumer subgraph (`separator_schedule`)

Selection reason — Attempt 531 used panel_interchange and ended REJECT_NO_GAIN. Switch to separator_schedule, tried 6 times at ub_score 665 and 6 times across decided experiments.

Previous experiment using this method. Change the mathematical case, lemma, or search neighborhood; identify the difference in your report.
#481 Separate a producer-consumer subgraph (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0481_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT candidate/best_4x4.ir scores 665, tying dispatch. The three-term C[3,1], C[3,2] and C[3,0] partials live 46, 25 and 75 gaps instead of 58, 33 and 78.
DID NOT WORK The pilot exactly scored 21 at 665–671 with nine ties, including a replay of attempt 0352. Compact inward weaving scored 1,420 exactly at 667–686 and timed on 146. Shifted-stage splices scored 351 exactly at 665–679 with four ties and timed on 14. At cutoff 664, all 24 finishing-region path cases were excluded or empty. The first 44 valid straddle 
NEXT LEVER Extend the first-consumer split to the unresolved four-product stage fans, fixing the first consumer and the gap where its product folds.
Earlier open proposals:
#138 Output-basis shear with deferred inverse (REJECT_UNCHANGED). NEXT LEVER Start from the 668 copy control for columns 3 and 2 over k=0,1 and test coalescing the forwarded two-term sum with its source while retiming the two staged input copies through that cut.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0138_ub_outer_schedule_joint_panel_order/REPORT.md
#243 Inner-index shear in a contraction strip (REJECT_UNCHANGED). NEXT LEVER Apply opposite row pivots to a 2x2 output rectangle so each B sum serves two rows and each compensating A difference serves two columns. Test whether reuse on both sides amortizes the staging reads.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0243_ub_outer_schedule_joint_panel_order/REPORT.md
#301 Persistent-sum exchange for alternating input stages (REJECT_UNCHANGED). NEXT LEVER In the 667 matched trace, bypass the terminal A[1,1] copy at the exchange boundary and route its consumers to the cheapest surviving pure replica under exact coloring.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0301_ub_outer_schedule_joint_panel_order/REPORT.md
#367 Interior tensor-symmetry splice (REJECT_NO_GAIN). NEXT LEVER Apply a symmetry to an interior interval, then match back to the original tensor coordinates at a second cut, choosing its two boundary routes jointly.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0367_ub_outer_schedule_joint_panel_order/REPORT.md
#429 Cross-output product sharing by operand aggregation (REJECT_UNCHANGED). NEXT LEVER In the 667 pure control, coalesce the single-use A[2,3] preparation into the existing staging copy and retime the restored read at the final-k seam.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0429_ub_outer_schedule_joint_panel_order/REPORT.md
#492 Reverse-mode transposition of the one-sided linear circuit (REJECT_UNCHANGED). NEXT LEVER Compose two disjoint three-product adjoints with a shared coefficient replica and recolor together, using the 671 sparse witness as the first adjoint.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0492_ub_outer_schedule_joint_panel_order/REPORT.md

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
2026-11-28T04:47:49Z | attempt=0279 | lane=ub_outer_schedule | slug=joint_panel_order | ctrl=665 | cand=666 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 666 versus dispatch 665. It releases four-use A[1,3] at instruction 126 instead of 129 and four-use A[2,3] at 127 instead of 128. I
2026-11-28T05:12:30Z | attempt=0290 | lane=ub_outer_schedule | slug=joint_panel_order | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying dispatch. The three-term C[3,1] partial lives for 40 instruction gaps instead of 58.
2026-11-28T05:32:07Z | attempt=0301 | lane=ub_outer_schedule | slug=joint_panel_order | approach=open_ub_outer_schedule_0301 | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T06:25:32Z | attempt=0316 | lane=ub_outer_schedule | slug=joint_panel_order | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying dispatch. The changed trace reduces summed SSA live spans from 5,004 to 4,995 instruction gaps. The last C[2,0] product 
2026-11-28T07:00:18Z | attempt=0329 | lane=ub_outer_schedule | slug=joint_panel_order | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying dispatch. For outputs 0, 4, 8, 12 and 13, summed live unfinished counts at fixed-operation cuts fall from 696 to 688 and
2026-11-28T07:31:14Z | attempt=0342 | lane=ub_outer_schedule | slug=joint_panel_order | ctrl=665 | cand=666 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 666 versus dispatch 665. It releases four-use A[1,3] at instruction 126 instead of 129 and four-use A[3,3] at 130 instead of 131, z
2026-11-28T08:07:01Z | attempt=0352 | lane=ub_outer_schedule | slug=joint_panel_order | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying dispatch. The three-term C[3,2] partial lives for 25 instruction gaps, down from 33.
2026-11-28T08:36:10Z | attempt=0367 | lane=ub_outer_schedule | slug=joint_panel_order | ctrl=665 | cand=665 | eval=v1.0.0 | approach=open_ub_outer_schedule_0367 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying dispatch. It joins the first 12 dispatch instructions to a row-permuted suffix from attempt 316. Summed SSA live spans f
2026-11-28T09:14:38Z | attempt=0382 | lane=ub_outer_schedule | slug=joint_panel_order | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying dispatch, and reduces summed SSA live spans from 5,004 to 4,996 instruction gaps. Full ready-operation searches exclude 
2026-11-28T09:48:32Z | attempt=0395 | lane=ub_outer_schedule | slug=joint_panel_order | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying dispatch. Its shared panel cuts the summed live unfinished count from 676 to 670 at fixed-operation cuts, with peak seve
2026-11-28T10:13:49Z | attempt=0408 | lane=ub_outer_schedule | slug=joint_panel_order | ctrl=665 | cand=666 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 666 versus dispatch 665. It releases four-use A[2,3] at instruction 126 instead of 128 and A[1,3] at 127 instead of 129, using zero
2026-11-28T10:21:36Z | attempt=0418 | lane=ub_outer_schedule | slug=joint_panel_order | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying dispatch. The three-term C[3,0] partial lives for 71 instruction gaps instead of 78.
2026-11-28T11:07:29Z | attempt=0429 | lane=ub_outer_schedule | slug=joint_panel_order | approach=open_ub_outer_schedule_0429 | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T11:41:53Z | attempt=0443 | lane=ub_outer_schedule | slug=joint_panel_order | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying dispatch. Summed SSA live spans fall from 5,004 to 4,995 instruction gaps. The final C[2,0] product lives for three gaps
2026-11-28T12:01:14Z | attempt=0454 | lane=ub_outer_schedule | slug=joint_panel_order | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying dispatch. At multiply/copy boundaries, summed live unfinished counts fall from 1,634 to 1,619 and peak from 33 to 32.
2026-11-28T12:47:48Z | attempt=0468 | lane=ub_outer_schedule | slug=joint_panel_order | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying dispatch. The four-read stage of A[3,1] is released at instruction 44 instead of 48, and A[0,1] at 46 instead of 47, zer
2026-11-28T13:12:37Z | attempt=0481 | lane=ub_outer_schedule | slug=joint_panel_order | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying dispatch. The three-term C[3,1], C[3,2] and C[3,0] partials live 46, 25 and 75 gaps instead of 58, 33 and 78.
2026-11-28T13:27:31Z | attempt=0492 | lane=ub_outer_schedule | slug=joint_panel_order | approach=open_ub_outer_schedule_0492 | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T14:20:50Z | attempt=0503 | lane=ub_outer_schedule | slug=joint_panel_order | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying dispatch. Summed SSA live spans fall from 5,004 to 4,995, including 72 to 67 for the three-term C[2,0] partial. One read
2026-11-28T14:42:26Z | attempt=0519 | lane=ub_outer_schedule | slug=joint_panel_order | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying dispatch. Summed live unfinished output values immediately after the 89 multiply/copy operations fall from 1,698 to 1,68
2026-11-28T15:19:31Z | attempt=0531 | lane=ub_outer_schedule | slug=joint_panel_order | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying dispatch. It releases four-read A[3,0] at instruction 15 instead of 18 and four-read A[1,0] at 16 instead of 17, zero-ba
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [448, 665]. Latest KEEP was attempt 196 in lb_minimizers at frozen snapshot snap_0196_adeae94f_479ce782.
Read the accepted contribution in attempts/attempt_0196_lb_minimizers_parallel_character_replay/REPORT.md.
Use 544 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0531, harness decision REJECT_NO_GAIN, report attempts/attempt_0531_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT candidate/best_4x4.ir scores 665, tying dispatch. It releases four-read A[3,0] at instruction 15 instead of 18 and four-read A[1,0] at 16 instead of 17, zero-based.
DID NOT WORK The cheap pilot had 101 exact scores at 665–686 and 12 ties. Its opening column swap repeated attempt 108. Its one timed trace has a capacity-price lower bound of 680. The 911 strict one- and two-lane interleavings gave 817 exact optima at 672–744 and lower bounds of at least 675 on all 94 timeouts. The retiring-panel enumeration gave 172 exact optima at 665–672 and six ties.
NEXT LEVER Extend the left edge of the final-k crossing window to admit the C[0,1] finishing additions, then place those additions on either side of the B[3,0] staging copy.

Attempt 0519, harness decision REJECT_NO_GAIN, report attempts/attempt_0519_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT candidate/best_4x4.ir scores 665, tying dispatch. Summed live unfinished output values immediately after the 89 multiply/copy operations fall from 1,698 to 1,685, with peak 33.
DID NOT WORK The seed-519 pilot scored 220 schedules exactly at 665–679, with 33 ties. The first integer-model calibration hit AssertionError on recoloring because the reduced-cost cutoff omitted unused-capacity charges. The corrected cost model calibrated at 665. All-output dispatch bands of 1, 3 and 6 gaps and the (18,12,3) band exclude 664 on their grids. The (24,20,8), denser band-six, and unbanded frozen-slot runs timed out. The dense band-four restricted integer model was infeasible at 664. Ten archived band-one grids were price-excluded and three were integer-infeasible. At band five, attempts 479 and 489 were price-excluded, attempt 503 was integer-infeasible and attempt 454 timed out. The band-three retry of attempt 454 was integer-infeasible. The archive sweep ended at its cap with additional unfinished runs.
NEXT LEVER Allocate extra within-gap slots only at cuts where reduction results change tiers, then price and solve that grid.

Attempt 0503, harness decision REJECT_NO_GAIN, report attempts/attempt_0503_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT candidate/best_4x4.ir scores 665, tying dispatch. Summed SSA live spans fall from 5,004 to 4,995, including 72 to 67 for the three-term C[2,0] partial. One read-cost unit moves from copies to additions.
DID NOT WORK The initial fixed and two-ingress sweeps ran 311 and 1,736 cases and found 13 and 12 changed orders with exact score 665. Five archived-anchor sweeps found 45 exact 665 ties and had 21 capped cases without a witness.
NEXT LEVER Allow one bridge value shared by both windows to change tiers in the separated-window DP.
