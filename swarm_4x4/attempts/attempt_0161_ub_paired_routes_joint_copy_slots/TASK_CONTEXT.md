# Attempt 0161 — Lane `ub_paired_routes` (`joint_copy_slots`)

- **Created:** 2026-11-28T00:39:58Z
- **Base snapshot:** snap_0137_adeae94f_9def7e33
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0161_ub_paired_routes_joint_copy_slots`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0161_ub_paired_routes_joint_copy_slots/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0161_ub_paired_routes_joint_copy_slots/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0161_ub_paired_routes_joint_copy_slots/work`

## Assigned Single-Lever Task
Treat each feasible forked route for a single frequently read value as a column in a joint capacity model. Price new columns using shortest paths through use times, select compatible integral routes, and emit a physically allocated program for verification.

## Selected approach
Column generation for replica routes (`fork_columns`)

Selection reason — Attempt 139 used open_ub_paired_routes_0139 and ended REJECT_UNCHANGED. Switch to fork_columns, tried 1 times at ub_score 665 and 1 times across decided experiments.

Previous experiment using this method. Change the mathematical case, lemma, or search neighborhood; identify the difference in your report.
#87 Column generation for replica routes (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0087_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT candidate/best_4x4.ir is a physically allocated 26-copy program scoring 665, tying the frozen control. Two inputs retain overlapping replicas. Multiplication, addition, copy and exit read costs are 225, 266, 123 and 51.
DID NOT WORK Fixed, capture-window, near-copy, one-extra-slot and two-extra-slot menus on the anchor seeds all tied 665. Nine other anchor runs at width three also tied 665. The first legal-order scout hit a HiGHS thread-scheduler conflict. Its corrected retry screened 900 proposals and ran 18 masters, with minimum priced bound 664.25 and restricted LP 665.
NEXT LEVER Transfer the exact slot duals between neighboring arithmetic orders by matching semantic uses around both late A captures and the intervening B[3,0] stage.
Earlier open proposals:
#139 Transpose a square restriction of one linear map inside the incumbent (REJECT_UNCHANGED). NEXT LEVER Select transpose supports that keep the B[0,3] and B[1,3] read groups noninterleaving, so the two operands can still take consecutive address-1 captures.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0139_ub_paired_routes_joint_copy_slots/REPORT.md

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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [444, 665]. Latest KEEP was attempt 137 in lb_minimizers at frozen snapshot snap_0137_adeae94f_9def7e33.
Read the accepted contribution in attempts/attempt_0137_lb_minimizers_extremal_counts/REPORT.md.
Use 161 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0139, harness decision REJECT_UNCHANGED, report attempts/attempt_0139_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT Restricted linear-map transposition plus two capture retimings reached 668 against the frozen 665. The unretimed panel minimum is 672. The original candidate remains at 665.
DID NOT WORK The 12 complete adjoints scored 700–913. Single-square eager/split reductions reached 672 over 2,988 distinct traces. Paired squares reached 685 over 2,742 distinct traces. Sparse supports timed out at 125 s after 2,162 traces with best 683. Transporting copies along their semantic edges timed out at 130 s after 2,643 traces with best 672.
NEXT LEVER Select transpose supports that keep the B[0,3] and B[1,3] read groups noninterleaving, so the two operands can still take consecutive address-1 captures.

Attempt 0119, harness decision REJECT_NO_GAIN, report attempts/attempt_0119_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT candidate/best_4x4.ir scores 665, tying the frozen control after coalescing A[1,3] and giving its former address-one capture window to A[2,3].
DID NOT WORK The fixed-order first probe gave 666 for A[1,3] on both seeds and 665 for A[2,3]. The full fixed-order 838-trace gap sweep gave exact minima of 666 for A[1,3] and 665 for A[2,3] and B[3,1]. Consumer compaction priced 3,419 distinct traces and emitted 73 ties.
NEXT LEVER Allow two competing capture edits in the same released window, using the A[2,3]-merged and A[3,3]-relay tie to price their simultaneous storage demand.

Attempt 0106, harness decision REJECT_NO_GAIN, report attempts/attempt_0106_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT The candidate scores 665, tying the frozen control. It adds a two-hop path for B[3,1] and changes which copy serves its later products.
DID NOT WORK The 60-trial first probe tied 665 by recoloring the existing A[1,3] topology. The 1,975-trace separated, three-node menu reached 667 with all three replicas in tier 1. All-gap pricing covered 819,940 placements, shortlisted 4,912 distinct traces, and checked the first 1,200. The new B[3,1] chain was the only checked 665 in that pass.
NEXT LEVER Jointly vary the gap between the two copies and the copy route of another late-stage input under exact tier capacities.
