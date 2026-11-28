# Attempt 0316 — Lane `ub_outer_schedule` (`joint_panel_order`)

- **Created:** 2026-11-28T05:52:35Z
- **Base snapshot:** snap_0196_adeae94f_479ce782
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0316_ub_outer_schedule_joint_panel_order`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0316_ub_outer_schedule_joint_panel_order/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0316_ub_outer_schedule_joint_panel_order/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0316_ub_outer_schedule_joint_panel_order/work`

## Assigned Single-Lever Task
Take an arithmetic window with a fixed boundary and enumerate dependency-ready operations by dynamic programming. Key states by the live frontier and keep undominated storage costs; replay promising orders as normal Sutro programs.

## Selected approach
Dynamic programming over ready operations (`frontier_dp`)

Selection reason — Attempt 301 used open_ub_outer_schedule_0301 and ended REJECT_UNCHANGED. Switch to frontier_dp, tried 3 times at ub_score 665 and 3 times across decided experiments.

Previous experiment using this method. Change the mathematical case, lemma, or search neighborhood; identify the difference in your report.
#251 Dynamic programming over ready operations (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0251_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT candidate/best_4x4.ir scores 665, tying dispatch and improving the 666 mixed-panel anchor. The final C[2,0] multiplication now lives for one instruction gap, down from six in dispatch and eight in the anchor.
DID NOT WORK The eight-window pilot achieved 665 over 44 changed orders. The 19-window dispatch sweep tied 665 over 170, the reverse-cut 666 anchor reached 665 over 57, and the mixed 666 anchor reached 665 over 166. Follow-up mixed and coupled-tail sweeps reached 665 before their time caps. Both seven-window joint profile models at cutoff 664 returned UNKNOWN.
NEXT LEVER Allow the final C[2,0] drain and the preceding C[3,1] completion to move together across the B[3,0] capture, using storage-price cuts to retain schedules that can still reach 664.
Earlier open proposals:
#138 Output-basis shear with deferred inverse (REJECT_UNCHANGED). NEXT LEVER Start from the 668 copy control for columns 3 and 2 over k=0,1 and test coalescing the forwarded two-term sum with its source while retiming the two staged input copies through that cut.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0138_ub_outer_schedule_joint_panel_order/REPORT.md
#243 Inner-index shear in a contraction strip (REJECT_UNCHANGED). NEXT LEVER Apply opposite row pivots to a 2x2 output rectangle so each B sum serves two rows and each compensating A difference serves two columns. Test whether reuse on both sides amortizes the staging reads.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0243_ub_outer_schedule_joint_panel_order/REPORT.md
#301 Persistent-sum exchange for alternating input stages (REJECT_UNCHANGED). NEXT LEVER In the 667 matched trace, bypass the terminal A[1,1] copy at the exchange boundary and route its consumers to the cheapest surviving pure replica under exact coloring.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0301_ub_outer_schedule_joint_panel_order/REPORT.md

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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [448, 665]. Latest KEEP was attempt 196 in lb_minimizers at frozen snapshot snap_0196_adeae94f_479ce782.
Read the accepted contribution in attempts/attempt_0196_lb_minimizers_parallel_character_replay/REPORT.md.
Use 316 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0301, harness decision REJECT_UNCHANGED, report attempts/attempt_0301_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT The best persistent-sum exchange scores 676 versus dispatch 665. Its matched pure-copy trace scores 667. The retained candidate is the 665 dispatch program.
DID NOT WORK The preregistered four-copy pilot and the cross-operand split at a joint product each had zero eligible pairs. All 24 full exchanges scored 689–704. The 1,488 local windows had minimum 677 and the 894 terminal-handoff traces had minimum 676. Exact allocation resolved 1,439 and 863 on the first pass. Integer capacity-price replay gave floors of at least 684 and 677 on the other 49 and 31, respectively. Longer exact solves resolved 79 of those 80 traces. The remaining trace has a feasible 745 allocation and an integer price floor of 696. The matched controls for the three winning exchanges scored 680, 669 and 667. work/ONE_SWITCH.md shows strict same-address dominance by pure copies for a single switch.
NEXT LEVER In the 667 matched trace, bypass the terminal A[1,1] copy at the exchange boundary and route its consumers to the cheapest surviving pure replica under exact coloring.

Attempt 0290, harness decision REJECT_NO_GAIN, report attempts/attempt_0290_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT candidate/best_4x4.ir scores 665, tying dispatch. The three-term C[3,1] partial lives for 40 instruction gaps instead of 58.
DID NOT WORK The 80-trace pilot had 18 exact ties and 62 higher scores, from 666 to 677. The direct single-block scoring sweep reached 665 before interruption. At cutoff 664 the separate certificate sweep ruled out all 6,470 orders, using 6,385 transported and 85 fresh integer tier prices. Among 6,500 ranked two-ended orders, the same pricing ruled out 665 or better in 6,496, and exact unrestricted allocation scored the other four at 665. The full 28,518-order two-ended shortlist was excluded at 664, using 27,656 transported and 862 fresh integer price certificates.
NEXT LEVER Split the [109,127) search on the order of the B[3,1] capture, the C[2,2] drain and the two products that use the stage, then generate mandatory live cliques for each case.

Attempt 0279, harness decision REJECT_NO_GAIN, report attempts/attempt_0279_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT candidate/best_4x4.ir scores 666 versus dispatch 665. It releases four-use A[1,3] at instruction 126 instead of 129 and four-use A[2,3] at 127 instead of 128. Instruction indices are zero-based.
DID NOT WORK The six pilot traces reached 674. Stable interleavings reached 669 over 1,171 traces. Short row ribbons reached 668 over 1,292 traces. Packet rotations and retiming reached 666 over 1,270 traces. Dispatch tier-pressure ranking led to 3,018 full-trace tests and reached 666 with a three-operation release. The capped allocator produced 78 feasible colorings without an optimality proof across these sweeps. Their scores were checked on the complete IR.
NEXT LEVER At the same k=3 boundary, require the advanced C[1,0] product to precede the C[2,1] final add and test that complementary order with unrestricted tiers in [121,137).
