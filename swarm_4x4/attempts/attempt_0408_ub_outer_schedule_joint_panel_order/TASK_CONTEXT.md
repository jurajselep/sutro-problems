# Attempt 0408 — Lane `ub_outer_schedule` (`joint_panel_order`)

- **Created:** 2026-11-28T09:48:33Z
- **Base snapshot:** snap_0196_adeae94f_479ce782
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0408_ub_outer_schedule_joint_panel_order`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0408_ub_outer_schedule_joint_panel_order/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0408_ub_outer_schedule_joint_panel_order/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0408_ub_outer_schedule_joint_panel_order/work`

## Assigned Single-Lever Task
Construct a mixed row-, column- or inner-index panel traversal that releases a heavily used input earlier than the incumbent. Keep one panel-boundary change per probe and exactly recolor or score the resulting full trace.

## Selected approach
Interchange contraction panels (`panel_interchange`)

Selection reason — Attempt 395 used tree_reassociation and ended REJECT_NO_GAIN. Switch to panel_interchange, tried 4 times at ub_score 665 and 4 times across decided experiments.

Previous experiment using this method. Change the mathematical case, lemma, or search neighborhood; identify the difference in your report.
#342 Interchange contraction panels (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0342_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT candidate/best_4x4.ir scores 666 versus dispatch 665. It releases four-use A[1,3] at instruction 126 instead of 129 and four-use A[3,3] at 130 instead of 131, zero-based.
DID NOT WORK The 20-trace pilot, 1,660 forward packet trials, 272 reverse packet trials and 1,273 mixed tail retimings each reached 666. The 446 mixed k=1/2 retimings reached 672. Budget-neutral tier exchanges tested 36,825 assignments across 15 seams, with 882 satisfying fixed cuts and zero completing a mixed path. Direct enumeration counted 18,849,600 eligibl
NEXT LEVER At the k=2/3 boundary, extend the movable window to include the final column-3 product and split on whether the A[3,3] staging copy precedes the last k=2 product.
Earlier open proposals:
#138 Output-basis shear with deferred inverse (REJECT_UNCHANGED). NEXT LEVER Start from the 668 copy control for columns 3 and 2 over k=0,1 and test coalescing the forwarded two-term sum with its source while retiming the two staged input copies through that cut.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0138_ub_outer_schedule_joint_panel_order/REPORT.md
#243 Inner-index shear in a contraction strip (REJECT_UNCHANGED). NEXT LEVER Apply opposite row pivots to a 2x2 output rectangle so each B sum serves two rows and each compensating A difference serves two columns. Test whether reuse on both sides amortizes the staging reads.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0243_ub_outer_schedule_joint_panel_order/REPORT.md
#301 Persistent-sum exchange for alternating input stages (REJECT_UNCHANGED). NEXT LEVER In the 667 matched trace, bypass the terminal A[1,1] copy at the exchange boundary and route its consumers to the cheapest surviving pure replica under exact coloring.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0301_ub_outer_schedule_joint_panel_order/REPORT.md
#367 Interior tensor-symmetry splice (REJECT_NO_GAIN). NEXT LEVER Apply a symmetry to an interior interval, then match back to the original tensor coordinates at a second cut, choosing its two boundary routes jointly.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0367_ub_outer_schedule_joint_panel_order/REPORT.md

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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [448, 665]. Latest KEEP was attempt 196 in lb_minimizers at frozen snapshot snap_0196_adeae94f_479ce782.
Read the accepted contribution in attempts/attempt_0196_lb_minimizers_parallel_character_replay/REPORT.md.
Use 408 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0395, harness decision REJECT_NO_GAIN, report attempts/attempt_0395_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT candidate/best_4x4.ir scores 665, tying dispatch. Its shared panel cuts the summed live unfinished count from 676 to 670 at fixed-operation cuts, with peak seven. Total SSA live spans fall from 5,004 to 5,002 instruction gaps.
DID NOT WORK The 46 scored pilot paths range from 665 to 681 with two ties, and all 50 distinct paths in the combination run tie 665. Eleven 12-second integer panel runs and a 35-second pressure optimization timed out. Integer-replayed prices exclude 664 in all eleven band-three panel runs at eight tiers and the five-output column-zero panel at band six with 13 tiers. Across all outputs and 13 tiers they exclude 664 for fixed-slot bands one, three and six, movable bands one and two with up to two new slots per gap, and movable band three with one new slot per gap. The 18-second fixed-band-six simplex run and 20-second eight-tier movable-band-three run timed out before these IPM replays. The full fixed-slot band-ten LP timed out at 45 seconds. Sparse column generation reached a projected lower bound of 663 over 161,438 paths, and the corrected capacity-row replay gave 661.268727 with a different dual.
NEXT LEVER Enumerate gap insertions that coincide with the highest-priced live-range cuts and price their reassociated paths jointly.

Attempt 0382, harness decision REJECT_NO_GAIN, report attempts/attempt_0382_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT candidate/best_4x4.ir scores 665, tying dispatch, and reduces summed SSA live spans from 5,004 to 4,996 instruction gaps. Full ready-operation searches exclude 664 in the expanded middle [108,128) and k=2/k=3 seam [74,97).
DID NOT WORK The pilot colored 46 changed orders at 665–677 with seven ties. The broad sweep colored 531 orders exactly at 665–686 with 67 ties and found non-optimal incumbents of 715 and 758. Two walks found 62 ties across 130 windows. A second timed heuristic walk replay reached 665 with span 4,997. The monolithic direct 23-tier middle test, the two-window joint test and the middle separator test timed out at 664. The middle separator learned 78 clauses after rejecting 31 allocations. Compact seam models timed out on the wider instances before the shared-row formulation. The first shared-row model used an invalid negative-index domain lookup and failed physical replay with an overfull tier. The corrected version passed calibration.
NEXT LEVER Jointly search the seam and middle windows at 664 using projected capacity rows over both frontier graphs and the fixed intervening operations.

Attempt 0367, harness decision REJECT_NO_GAIN, report attempts/attempt_0367_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT candidate/best_4x4.ir scores 665, tying dispatch. It joins the first 12 dispatch instructions to a row-permuted suffix from attempt 316. Summed SSA live spans fall from 5,004 to 4,995 instruction gaps versus dispatch, matching the span of the attempt 316 anchor. Addition reads cost 260 versus dispatch 262, and copy reads cost 128 versus 126.
DID NOT WORK The 19-generator pilot scored 665–682 with 63 ties. Full-group cutoff checks ruled out 664 for 5,232 profiles with changed reads using the latest prefix replica, 3,112 using the earliest, and 5,234 letting both changed and unchanged reads use the latest. Mixed replica choices for changed boundary values excluded all 170 generator profiles and 8,703 full-group profiles at 664. Across both directions between dispatch and each of attempts 316, 329, 342 and 352, the generator grafts gave 399 ties and exact scores of 665–683. Integer prices excluded 664 on all 2,740 graft profiles, including seven direct allocation timeouts. Two redundant direct full-group scoring runs were stopped once the full cutoff screens had excluded 664. They logged 2,392 latest and 2,344 earliest profiles, with exact minima of 665 and 11 and 8 allocation timeouts respectively. At prefix cuts of at least 35 instruction
NEXT LEVER Apply a symmetry to an interior interval, then match back to the original tensor coordinates at a second cut, choosing its two boundary routes jointly.
