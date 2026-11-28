# Attempt 0280 — Lane `ub_paired_routes` (`joint_copy_slots`)

- **Created:** 2026-11-28T04:26:28Z
- **Base snapshot:** snap_0196_adeae94f_479ce782
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0280_ub_paired_routes_joint_copy_slots`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0280_ub_paired_routes_joint_copy_slots/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0280_ub_paired_routes_joint_copy_slots/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0280_ub_paired_routes_joint_copy_slots/work`

## Assigned Single-Lever Task
Explore a two-hop replica path through an intermediate address tier before a later group of operand reads. Change the partition of uses among the original, relay and final copy, then exactly reallocate the corresponding full traces.

## Selected approach
Multi-tier relay copies (`relay_chain`)

Selection reason — Attempt 268 used fork_sat and ended REJECT_NO_GAIN. Switch to relay_chain, tried 2 times at ub_score 665 and 2 times across decided experiments.

Previous experiment using this method. Change the mathematical case, lemma, or search neighborhood; identify the difference in your report.
#213 Multi-tier relay copies (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0213_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT candidate/best_4x4.ir scores 665, tying the frozen control with a new B[3,2] two-hop route and a retimed B[3,3] capture.
DID NOT WORK The first separated B[3,2] relay scored 666 with partition (relay,relay,final,final). The 463-trace slide and 2,185-trace sampled paired probes tied 665. The B[3,2]/B[3,3] cap-665 price screen left 1,132 pairs, and the first 350 distinct full traces yielded one 665.
NEXT LEVER Hold the separated descending B[3,2] chain and jointly free the placement of the B[3,1] and B[3,3] captures at its two boundaries.
Earlier open proposals:
#139 Transpose a square restriction of one linear map inside the incumbent (REJECT_UNCHANGED). NEXT LEVER Select transpose supports that keep the B[0,3] and B[1,3] read groups noninterleaving, so the two operands can still take consecutive address-1 captures.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0139_ub_paired_routes_joint_copy_slots/REPORT.md
#244 Paired elementary shear of the contraction basis (REJECT_UNCHANGED). NEXT LEVER Pin the first shared linear form to the last vanilla read of the original operand it replaces, then jointly schedule the neighboring transformed products to let that form overwrite the original operand's cheap slot.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0244_ub_paired_routes_joint_copy_slots/REPORT.md

## Shared Memory Files to Read First
1. `/home/mnau/Projects/sutro-problems/swarm_4x4/CONTRACT.md`
2. `/home/mnau/Projects/sutro-problems/swarm_4x4/BRIEF.md`
3. `/home/mnau/Projects/sutro-problems/swarm_4x4/GAPS.md`
4. `/home/mnau/Projects/sutro-problems/swarm_4x4/BETS.md`
5. `/home/mnau/Projects/sutro-problems/swarm_4x4/DEAD_ENDS.md`
6. `/home/mnau/Projects/sutro-problems/swarm_4x4/PRIOR_ART.md`

## Last 50 Attempts in Lane `ub_paired_routes`
```text
2026-11-27T20:03:17Z | attempt=0036 | lane=ub_paired_routes | slug=joint_copy_slots | ctrl=667 | cand=667 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Best verified cost is 667. No strict improvement in 5,549 completed cutoff trials.
2026-11-27T20:32:44Z | attempt=0047 | lane=ub_paired_routes | slug=joint_copy_slots | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to snap_0042_7bf91daf_4a5b4db6. Scoring skipped.
2026-11-27T22:12:41Z | attempt=0060 | lane=ub_paired_routes | slug=joint_copy_slots | ctrl=666 | cand=665 | eval=v1.0.0 | decision=KEEP | snapshot=snap_0060_adeae94f_94a34d28 | bounds=[433, 665] | note=candidate/best_4x4.ir scores 665, improving the frozen 666 program by one. A solver-free integer replay also establishes 665 as the minimum for this arithmetic 
2026-11-27T22:41:48Z | attempt=0069 | lane=ub_paired_routes | slug=joint_copy_slots | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-27T22:55:57Z | attempt=0076 | lane=ub_paired_routes | slug=joint_copy_slots | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-27T23:14:34Z | attempt=0087 | lane=ub_paired_routes | slug=joint_copy_slots | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir is a physically allocated 26-copy program scoring 665, tying the frozen control. Two inputs retain overlapping replicas. Multiplication, a
2026-11-27T23:23:27Z | attempt=0094 | lane=ub_paired_routes | slug=joint_copy_slots | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The incumbent and the best emitted full schedule both score 665. The selected candidate/best_4x4.ir adds a second overlapping input fork at A[2,3] and uses 26 c
2026-11-27T23:48:52Z | attempt=0110 | lane=ub_paired_routes | slug=free_boundary_relay | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The best valid candidate costs 665, matching the 665 dispatch control. The 167-second native search priced 4,615 joint schedules. Four returned a canonically ve
2026-11-27T23:48:52Z | attempt=0106 | lane=ub_paired_routes | slug=joint_copy_slots | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The candidate scores 665, tying the frozen control. It adds a two-hop path for B[3,1] and changes which copy serves its later products.
2026-11-28T00:09:24Z | attempt=0119 | lane=ub_paired_routes | slug=joint_copy_slots | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying the frozen control after coalescing A[1,3] and giving its former address-one capture window to A[2,3].
2026-11-28T00:37:45Z | attempt=0139 | lane=ub_paired_routes | slug=joint_copy_slots | approach=open_ub_paired_routes_0139 | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T00:58:37Z | attempt=0152 | lane=ub_paired_routes | slug=truncated_three_leg_cycles | ctrl=665 | cand=672 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The best genuine three-leg orbit circuit costs 672. Frozen control costs 665.
2026-11-28T01:09:05Z | attempt=0161 | lane=ub_paired_routes | slug=joint_copy_slots | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying the frozen control. It uses 28 copies and four inputs have overlapping replicas that each serve a real read.
2026-11-28T01:40:55Z | attempt=0185 | lane=ub_paired_routes | slug=joint_copy_slots | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The frozen incumbent and best emitted full schedule both score 665. candidate/best_4x4.ir has six input roots with useful overlapping replicas and 30 copies ver
2026-11-28T02:19:36Z | attempt=0213 | lane=ub_paired_routes | slug=joint_copy_slots | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying the frozen control with a new B[3,2] two-hop route and a retimed B[3,3] capture.
2026-11-28T02:41:53Z | attempt=0231 | lane=ub_paired_routes | slug=joint_copy_slots | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying the frozen control. The two A[1,3] copies coalesce into one that lives five fewer cuts than the longer original, and A[2
2026-11-28T03:00:49Z | attempt=0244 | lane=ub_paired_routes | slug=joint_copy_slots | approach=open_ub_paired_routes_0244 | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T03:51:09Z | attempt=0255 | lane=ub_paired_routes | slug=joint_copy_slots | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying the frozen control. It reverses the B[3,1] and B[3,2] panels and has useful overlapping replicas for both inputs.
2026-11-28T04:00:34Z | attempt=0268 | lane=ub_paired_routes | slug=joint_copy_slots | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The fixed incumbent and best emitted full schedule both cost 665. The proposal shifts five read-cost units from copies to additions, from copy/addition costs 12
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [448, 665]. Latest KEEP was attempt 196 in lb_minimizers at frozen snapshot snap_0196_adeae94f_479ce782.
Read the accepted contribution in attempts/attempt_0196_lb_minimizers_parallel_character_replay/REPORT.md.
Use 280 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0268, harness decision REJECT_NO_GAIN, report attempts/attempt_0268_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT The fixed incumbent and best emitted full schedule both cost 665. The proposal shifts five read-cost units from copies to additions, from copy/addition costs 126/262 to 121/267. Both schedules have 25 copies.
DID NOT WORK The four-root probe proved 665 with 28 copies and four overlaps before arithmetic operations. Charge minimization with four roots proved 126 in copy charges. Seven roots with recoloring proved 124 in copy charges and 25 copies, and the 20-root model proved 121 and 25. Maximizing overlap with seven or 20 roots gave six overlap cuts, six useful fork roots and 30 copies, all at score 665.
NEXT LEVER Minimize copy-source charge while requiring concurrent useful replicas in the two neighboring panels.

Attempt 0255, harness decision REJECT_NO_GAIN, report attempts/attempt_0255_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT candidate/best_4x4.ir scores 665, tying the frozen control. It reverses the B[3,1] and B[3,2] panels and has useful overlapping replicas for both inputs.
DID NOT WORK The initial width-two incumbent-order test tied 665 with three useful forks from 8,039 columns. The paired-order sweep excluded 664 on all 1,931 orders within the described model. Unrestricted-gap screening removed 1,686, and the 245 slotted replays excluded the rest with a minimum exact bound of 696312719/1048576.
NEXT LEVER Pair both panel captures with simultaneous early consumption of the previous contraction layer, then price the resulting fork columns jointly.

Attempt 0244, harness decision REJECT_UNCHANGED, report attempts/attempt_0244_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT Compensating contraction-basis shears missed 664 in all 2,244 tested cases. The exact best was 691 against the frozen 665 control.
DID NOT WORK The 108 contiguous 2×2 cases have minimum 698 at rows (0,1), columns (2,3), directed contraction pair (1,0). The 696 full-axis cases have minimum 691 at all rows and column 3 with pair (0,1). That witness saves one multiplication-read unit and one copy-read unit, adds 28 addition and subtraction read units, and pays 51 at exit. The 1,440 nonempty term-reversal cases on one-row or one-column strips have minimum 696 at the same column and pair, with only row 0 reversed. It removes one incumbent copy but costs five units more than the unreversed witness.
NEXT LEVER Pin the first shared linear form to the last vanilla read of the original operand it replaces, then jointly schedule the neighboring transformed products to let that form overwrite the original operand's cheap slot.
