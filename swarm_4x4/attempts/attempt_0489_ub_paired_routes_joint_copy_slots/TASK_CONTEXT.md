# Attempt 0489 — Lane `ub_paired_routes` (`joint_copy_slots`)

- **Created:** 2026-11-28T13:17:51Z
- **Base snapshot:** snap_0196_adeae94f_479ce782
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0489_ub_paired_routes_joint_copy_slots`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0489_ub_paired_routes_joint_copy_slots/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0489_ub_paired_routes_joint_copy_slots/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0489_ub_paired_routes_joint_copy_slots/work`

## Assigned Single-Lever Task
Propose and test one mathematical mechanism outside this lane's four registered methods. Read the four completed experiments and previous open proposals below. Consult PRIOR_ART.md if a related result could supply the mechanism. Before the probe, write work/APPROACH.md with TITLE and MECHANISM lines identifying a specific hypothesis and how it differs from each relevant prior approach. State a cheap test that can refute it, run it, and report a concrete result and NEXT LEVER. A seed or parameter change alone repeats the same mechanism.

## Selected approach
Open research in ub paired routes (`open_ub_paired_routes_0489`)

Selection reason — All 4 methods returned unsuccessful results at ub_score 665. Fund one new hypothesis.

Completed methods on this bound:
#442 Column generation for replica routes (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0442_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT candidate/best_4x4.ir scores 665, tying the frozen control. It adds a useful overlapping B[3,2] replica and retains the A[1,3] fork. One read-cost unit moves from multiplication to copies.
DID NOT WORK At 664, free-gap and subsequent slotted pricing respectively excluded 48 and 186 initial late cases, 295 and 108 early cases, 327 and 80 paired cases, 106 and 138 later-product cases, and 260 and 157 same-row packet cases. Counts are per menu and can overlap.
NEXT LEVER Let the incoming B backup and outgoing partial share address one in successive slots while requiring the same-row A capture only across the two products, then reprice that constrained two-product bridge.
#453 Bounded fork placement (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0453_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT The frozen incumbent and best emitted full schedule both score 665. candidate/best_4x4.ir uses 30 copies and has six input roots with useful overlaps, versus 25 copies and one root in the incumbent.
DID NOT WORK The 664 cutoff was UNKNOWN after 85 seconds without prices and INFEASIBLE with prices. The B[3,2] overlap with both later A[1,3] reads at tier four is infeasible with outside tiers fixed. Allowing nine other roots' tiers to change gives exact 670.
NEXT LEVER Expand the B[3,0] handoff neighborhood to let its initial tier-one capture end at the first product while jointly recoloring the two following product results.
#467 Multi-tier relay copies (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0467_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT candidate/best_4x4.ir scores 665, tying the frozen control with separated two-hop routes for B[3,1] and B[3,2].
DID NOT WORK Early capture on the calibration route gives exact 666. The joint packet probe returned two exact 665 ties in 3,955 distinct full traces. The all-prior-gap single-route screen covered 428 order/root menus at cap 664, with 146 surviving projections and 105 distinct full traces priced. A bounded integer replay on 386 of those menus recovered the same
NEXT LEVER Exhaust the orderings of three copy writes sharing a gap at the first relay product, while retaining the second relay product’s address-one handoff.
#477 Coalesce replica branches (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0477_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT candidate/best_4x4.ir scores 666, one unit above the frozen 665 control. It coalesces two B[3,1] copies and gives their former address-one cut to the k=3 product for C[3,1].
DID NOT WORK The fixed-order probe found no shorter interval in 69 placements. The general packet sweep priced 3,335 distinct constrained traces, attaining exact scores of 668 on four, 667 on three and 666 on three. Requiring the relocated packet itself to occupy address one excluded 665 on 593 traces. Short-window shuffles excluded 665 on 3,847 traces, and the
NEXT LEVER Keep the C[3,1] product at address one and let the B[3,0] capture follow either of the two remaining reduction chains, jointly routing the final A[3,3] reads through that boundary.
Earlier open proposals:
#139 Transpose a square restriction of one linear map inside the incumbent (REJECT_UNCHANGED). NEXT LEVER Select transpose supports that keep the B[0,3] and B[1,3] read groups noninterleaving, so the two operands can still take consecutive address-1 captures.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0139_ub_paired_routes_joint_copy_slots/REPORT.md
#244 Paired elementary shear of the contraction basis (REJECT_UNCHANGED). NEXT LEVER Pin the first shared linear form to the last vanilla read of the original operand it replaces, then jointly schedule the neighboring transformed products to let that form overwrite the original operand's cheap slot.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0244_ub_paired_routes_joint_copy_slots/REPORT.md
#304 Output shear with shared partial-sum cancellation (REJECT_UNCHANGED). NEXT LEVER Use one donor partial to cancel contributions in two target rows, requiring both linear forms to replace an incumbent input capture.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0304_ub_paired_routes_joint_copy_slots/REPORT.md
#369 Alternating cross-matrix shifts with internal cancellation (REJECT_UNCHANGED). NEXT LEVER Seek a signed cancellation pattern in which one mixed value serves two distinct original operand roles, so a single copy cannot implement both uses.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0369_ub_paired_routes_joint_copy_slots/REPORT.md
#431 Repairing reduction frontiers between independently optimized schedules (REJECT_NO_GAIN). NEXT LEVER At each mismatched seam, choose disjoint-cover reconstruction and suffix-addition bypass jointly, then price only fully resolved interfaces.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0431_ub_paired_routes_joint_copy_slots/REPORT.md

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
2026-11-28T08:10:30Z | attempt=0369 | lane=ub_paired_routes | slug=joint_copy_slots | approach=open_ub_paired_routes_0369 | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T09:14:38Z | attempt=0381 | lane=ub_paired_routes | slug=joint_copy_slots | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying the frozen control. Its 27 copies implement two address-one handoffs and useful overlapping replicas of B[3,1], B[3,2] a
2026-11-28T09:21:31Z | attempt=0393 | lane=ub_paired_routes | slug=joint_copy_slots | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The frozen incumbent and best emitted full schedule both score 665. candidate/best_4x4.ir uses 26 copies versus 25 and adds a useful B[3,2] overlap.
2026-11-28T10:13:50Z | attempt=0406 | lane=ub_paired_routes | slug=joint_copy_slots | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying the frozen control with a separated two-hop B[3,1] route and two jointly retimed precursor captures.
2026-11-28T10:38:09Z | attempt=0419 | lane=ub_paired_routes | slug=joint_copy_slots | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying the frozen control with a four-cut B[3,1] coalescence and a same-address handoff to the k=3 product for C[3,1].
2026-11-28T10:48:44Z | attempt=0431 | lane=ub_paired_routes | slug=joint_copy_slots | ctrl=665 | cand=665 | eval=v1.0.0 | approach=open_ub_paired_routes_0431 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying the frozen control. Disjoint-cover repair excludes 664 for all 589 distinct fixed traces in the tested menu.
2026-11-28T11:41:52Z | attempt=0442 | lane=ub_paired_routes | slug=joint_copy_slots | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying the frozen control. It adds a useful overlapping B[3,2] replica and retains the A[1,3] fork. One read-cost unit moves fr
2026-11-28T11:50:17Z | attempt=0453 | lane=ub_paired_routes | slug=joint_copy_slots | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The frozen incumbent and best emitted full schedule both score 665. candidate/best_4x4.ir uses 30 copies and has six input roots with useful overlaps, versus 25
2026-11-28T12:47:47Z | attempt=0467 | lane=ub_paired_routes | slug=joint_copy_slots | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying the frozen control with separated two-hop routes for B[3,1] and B[3,2].
2026-11-28T13:07:32Z | attempt=0477 | lane=ub_paired_routes | slug=joint_copy_slots | ctrl=665 | cand=666 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 666, one unit above the frozen 665 control. It coalesces two B[3,1] copies and gives their former address-one cut to the k=3 produc
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [448, 665]. Latest KEEP was attempt 196 in lb_minimizers at frozen snapshot snap_0196_adeae94f_479ce782.
Read the accepted contribution in attempts/attempt_0196_lb_minimizers_parallel_character_replay/REPORT.md.
Use 489 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0477, harness decision REJECT_NO_GAIN, report attempts/attempt_0477_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT candidate/best_4x4.ir scores 666, one unit above the frozen 665 control. It coalesces two B[3,1] copies and gives their former address-one cut to the k=3 product for C[3,1].
DID NOT WORK The fixed-order probe found no shorter interval in 69 placements. The general packet sweep priced 3,335 distinct constrained traces, attaining exact scores of 668 on four, 667 on three and 666 on three. Requiring the relocated packet itself to occupy address one excluded 665 on 593 traces. Short-window shuffles excluded 665 on 3,847 traces, and the time-capped independent-endpoint sweep excluded 665 on 4,393.
NEXT LEVER Keep the C[3,1] product at address one and let the B[3,0] capture follow either of the two remaining reduction chains, jointly routing the final A[3,3] reads through that boundary.

Attempt 0467, harness decision REJECT_NO_GAIN, report attempts/attempt_0467_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT candidate/best_4x4.ir scores 665, tying the frozen control with separated two-hop routes for B[3,1] and B[3,2].
DID NOT WORK Early capture on the calibration route gives exact 666. The joint packet probe returned two exact 665 ties in 3,955 distinct full traces. The all-prior-gap single-route screen covered 428 order/root menus at cap 664, with 146 surviving projections and 105 distinct full traces priced. A bounded integer replay on 386 of those menus recovered the same 105 survivors and excluded all of them at 664.
NEXT LEVER Exhaust the orderings of three copy writes sharing a gap at the first relay product, while retaining the second relay product’s address-one handoff.

Attempt 0453, harness decision REJECT_NO_GAIN, report attempts/attempt_0453_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT The frozen incumbent and best emitted full schedule both score 665. candidate/best_4x4.ir uses 30 copies and has six input roots with useful overlaps, versus 25 copies and one root in the incumbent.
DID NOT WORK The 664 cutoff was UNKNOWN after 85 seconds without prices and INFEASIBLE with prices. The B[3,2] overlap with both later A[1,3] reads at tier four is infeasible with outside tiers fixed. Allowing nine other roots' tiers to change gives exact 670.
NEXT LEVER Expand the B[3,0] handoff neighborhood to let its initial tier-one capture end at the first product while jointly recoloring the two following product results.
