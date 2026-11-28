# Attempt 0369 — Lane `ub_paired_routes` (`joint_copy_slots`)

- **Created:** 2026-11-28T08:07:01Z
- **Base snapshot:** snap_0196_adeae94f_479ce782
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0369_ub_paired_routes_joint_copy_slots`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0369_ub_paired_routes_joint_copy_slots/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0369_ub_paired_routes_joint_copy_slots/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0369_ub_paired_routes_joint_copy_slots/work`

## Assigned Single-Lever Task
Propose and test one mathematical mechanism outside this lane's four registered methods. Read the four completed experiments and previous open proposals below. Consult PRIOR_ART.md if a related result could supply the mechanism. Before the probe, write work/APPROACH.md with TITLE and MECHANISM lines identifying a specific hypothesis and how it differs from each relevant prior approach. State a cheap test that can refute it, run it, and report a concrete result and NEXT LEVER. A seed or parameter change alone repeats the same mechanism.

## Selected approach
Open research in ub paired routes (`open_ub_paired_routes_0369`)

Selection reason — All 4 methods returned unsuccessful results at ub_score 665. Fund one new hypothesis.

Completed methods on this bound:
#313 Column generation for replica routes (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0313_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT candidate/best_4x4.ir scores 665, tying the frozen control with useful overlapping replicas of B[3,1], B[3,2], B[3,3], and A[1,3] and 28 copies.
DID NOT WORK All 432 sampled two-packet orders exclude 664 in the tested model. Free-gap pricing excludes 186 and the width-three slotted replays exclude the remaining 246. The lowest slotted bound is 696359304/1048576. Unrestricted replay on that order raises the bound to 665500000/1000000. Enlarging the menu to three slots per changed gap and all seven-tier m
NEXT LEVER Couple the two pre-reductions to explicit tier-one handoffs by requiring each consumed k=2 partial to release its slot in the gap where the associated B capture occurs.
#327 Bounded fork placement (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0327_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT The fixed incumbent and best emitted full schedule both score 665. The candidate has 27 copies versus 25 and adds useful B[3,1] and B[3,2] overlaps.
DID NOT WORK The first three-root probe emitted 665 with 28 copies. The same neighborhood limited to 26 copies costs exactly 669. The six-root and 32-input global-recolor runs that emitted 665 used 28 and 27 copies respectively and timed out on copy-count optimality.
NEXT LEVER Pin the 668 A[1,3]/B[3,2] shared cut and jointly move the two A[1,3] late-read neighbors out of their incumbent tiers at that handoff.
#340 Multi-tier relay copies (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0340_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT candidate/best_4x4.ir scores 665, tying the frozen control with a separated two-hop B[3,1] route.
DID NOT WORK The descending B[3,2] probe scored 666. Nine individual reduction moves scored 667 once, 668 twice and 670 six times. Widening both gaps and varying the reader partition gave two 666 traces in 328 trials. The paired-reduction and braided-reader samples ruled out 666 in their 424 and 1,800 full traces. The eight-order one-root and two-root screens t
NEXT LEVER Make the first B[3,1] product and its successor addition hand off the same cheap slot by moving the second copy and the other relay multiplication jointly.
#355 Coalesce replica branches (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0355_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT candidate/best_4x4.ir scores 666 against the frozen 665 control. It coalesces the two overlapping B[3,1] copies and spends the released address-one cut on the k=3 product for C[3,1].
DID NOT WORK The ten initial unchanged-order cases supplied no strict shortening and slot handoff. A broader unchanged-order control without those constraints gave 33 exact scores of 665 and 16 of 666. The two strict constraints matter for these ties.
NEXT LEVER For the B[3,1] five-cut contraction, place the competing product's dependent addition immediately after its read and test that two-instruction address-one handoff jointly with the adjacent B[3,0] capture.
Earlier open proposals:
#139 Transpose a square restriction of one linear map inside the incumbent (REJECT_UNCHANGED). NEXT LEVER Select transpose supports that keep the B[0,3] and B[1,3] read groups noninterleaving, so the two operands can still take consecutive address-1 captures.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0139_ub_paired_routes_joint_copy_slots/REPORT.md
#244 Paired elementary shear of the contraction basis (REJECT_UNCHANGED). NEXT LEVER Pin the first shared linear form to the last vanilla read of the original operand it replaces, then jointly schedule the neighboring transformed products to let that form overwrite the original operand's cheap slot.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0244_ub_paired_routes_joint_copy_slots/REPORT.md
#304 Output shear with shared partial-sum cancellation (REJECT_UNCHANGED). NEXT LEVER Use one donor partial to cancel contributions in two target rows, requiring both linear forms to replace an incumbent input capture.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0304_ub_paired_routes_joint_copy_slots/REPORT.md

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
2026-11-28T04:47:49Z | attempt=0280 | lane=ub_paired_routes | slug=joint_copy_slots | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, matching the frozen control with two new two-hop input routes.
2026-11-28T05:22:36Z | attempt=0292 | lane=ub_paired_routes | slug=joint_copy_slots | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying the frozen control. It merges two A[1,3] copies into one that lives seven fewer cuts than the longer copy and hands addr
2026-11-28T05:52:35Z | attempt=0304 | lane=ub_paired_routes | slug=joint_copy_slots | approach=open_ub_paired_routes_0304 | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T06:20:19Z | attempt=0313 | lane=ub_paired_routes | slug=joint_copy_slots | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying the frozen control with useful overlapping replicas of B[3,1], B[3,2], B[3,3], and A[1,3] and 28 copies.
2026-11-28T06:55:13Z | attempt=0327 | lane=ub_paired_routes | slug=joint_copy_slots | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The fixed incumbent and best emitted full schedule both score 665. The candidate has 27 copies versus 25 and adds useful B[3,1] and B[3,2] overlaps.
2026-11-28T07:31:14Z | attempt=0340 | lane=ub_paired_routes | slug=joint_copy_slots | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying the frozen control with a separated two-hop B[3,1] route.
2026-11-28T08:07:00Z | attempt=0355 | lane=ub_paired_routes | slug=joint_copy_slots | ctrl=665 | cand=666 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 666 against the frozen 665 control. It coalesces the two overlapping B[3,1] copies and spends the released address-one cut on the k
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [448, 665]. Latest KEEP was attempt 196 in lb_minimizers at frozen snapshot snap_0196_adeae94f_479ce782.
Read the accepted contribution in attempts/attempt_0196_lb_minimizers_parallel_character_replay/REPORT.md.
Use 369 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0355, harness decision REJECT_NO_GAIN, report attempts/attempt_0355_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT candidate/best_4x4.ir scores 666 against the frozen 665 control. It coalesces the two overlapping B[3,1] copies and spends the released address-one cut on the k=3 product for C[3,1].
DID NOT WORK The ten initial unchanged-order cases supplied no strict shortening and slot handoff. A broader unchanged-order control without those constraints gave 33 exact scores of 665 and 16 of 666. The two strict constraints matter for these ties.
NEXT LEVER For the B[3,1] five-cut contraction, place the competing product's dependent addition immediately after its read and test that two-instruction address-one handoff jointly with the adjacent B[3,0] capture.

Attempt 0340, harness decision REJECT_NO_GAIN, report attempts/attempt_0340_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT candidate/best_4x4.ir scores 665, tying the frozen control with a separated two-hop B[3,1] route.
DID NOT WORK The descending B[3,2] probe scored 666. Nine individual reduction moves scored 667 once, 668 twice and 670 six times. Widening both gaps and varying the reader partition gave two 666 traces in 328 trials. The paired-reduction and braided-reader samples ruled out 666 in their 424 and 1,800 full traces. The eight-order one-root and two-root screens tried 1,600 and 1,200 traces respectively, with one 665 in the one-root search.
NEXT LEVER Make the first B[3,1] product and its successor addition hand off the same cheap slot by moving the second copy and the other relay multiplication jointly.

Attempt 0327, harness decision REJECT_NO_GAIN, report attempts/attempt_0327_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT The fixed incumbent and best emitted full schedule both score 665. The candidate has 27 copies versus 25 and adds useful B[3,1] and B[3,2] overlaps.
DID NOT WORK The first three-root probe emitted 665 with 28 copies. The same neighborhood limited to 26 copies costs exactly 669. The six-root and 32-input global-recolor runs that emitted 665 used 28 and 27 copies respectively and timed out on copy-count optimality.
NEXT LEVER Pin the 668 A[1,3]/B[3,2] shared cut and jointly move the two A[1,3] late-read neighbors out of their incumbent tiers at that handoff.
