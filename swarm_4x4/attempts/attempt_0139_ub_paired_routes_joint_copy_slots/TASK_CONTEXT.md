# Attempt 0139 — Lane `ub_paired_routes` (`joint_copy_slots`)

- **Created:** 2026-11-28T00:11:38Z
- **Base snapshot:** snap_0100_adeae94f_cd402534
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0139_ub_paired_routes_joint_copy_slots`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0139_ub_paired_routes_joint_copy_slots/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0139_ub_paired_routes_joint_copy_slots/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0139_ub_paired_routes_joint_copy_slots/work`

## Assigned Single-Lever Task
Propose and test one mathematical mechanism outside this lane's four registered methods. Read the four completed experiments and previous open proposals below. Consult PRIOR_ART.md if a related result could supply the mechanism. Before the probe, write work/APPROACH.md with TITLE and MECHANISM lines identifying a specific hypothesis and how it differs from each relevant prior approach. State a cheap test that can refute it, run it, and report a concrete result and NEXT LEVER. A seed or parameter change alone repeats the same mechanism.

## Selected approach
Open research in ub paired routes (`open_ub_paired_routes_0139`)

Selection reason — All 4 methods returned unsuccessful results at ub_score 665. Fund one new hypothesis.

Completed methods on this bound:
#87 Column generation for replica routes (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0087_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT candidate/best_4x4.ir is a physically allocated 26-copy program scoring 665, tying the frozen control. Two inputs retain overlapping replicas. Multiplication, addition, copy and exit read costs are 225, 266, 123 and 51.
DID NOT WORK Fixed, capture-window, near-copy, one-extra-slot and two-extra-slot menus on the anchor seeds all tied 665. Nine other anchor runs at width three also tied 665. The first legal-order scout hit a HiGHS thread-scheduler conflict. Its corrected retry screened 900 proposals and ran 18 masters, with minimum priced bound 664.25 and restricted LP 665.
NEXT LEVER Transfer the exact slot duals between neighboring arithmetic orders by matching semantic uses around both late A captures and the intervening B[3,0] stage.
#94 Bounded fork placement (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0094_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT The incumbent and the best emitted full schedule both score 665. The selected candidate/best_4x4.ir adds a second overlapping input fork at A[2,3] and uses 26 copies versus the incumbent's 25.
DID NOT WORK The frozen-tier four-gap probe proved 665 in 0.20 s and its exact-end repeat in 0.26 s. Free-tier CP-SAT before dual constraints emitted 665 with bound 253 after 30 s. The mask-projection-only twin model returned UNKNOWN after 45 s. A five-root reroute emitted 665 with 29 copies.
NEXT LEVER Move the intervening B[3,0] use across one late A capture in a neighboring arithmetic order and reprice that trace before solving its copy slots.
#106 Multi-tier relay copies (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0106_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT The candidate scores 665, tying the frozen control. It adds a two-hop path for B[3,1] and changes which copy serves its later products.
DID NOT WORK The 60-trial first probe tied 665 by recoloring the existing A[1,3] topology. The 1,975-trace separated, three-node menu reached 667 with all three replicas in tier 1. All-gap pricing covered 819,940 placements, shortlisted 4,912 distinct traces, and checked the first 1,200. The new B[3,1] chain was the only checked 665 in that pass.
NEXT LEVER Jointly vary the gap between the two copies and the copy route of another late-stage input under exact tier capacities.
#119 Coalesce replica branches (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0119_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT candidate/best_4x4.ir scores 665, tying the frozen control after coalescing A[1,3] and giving its former address-one capture window to A[2,3].
DID NOT WORK The fixed-order first probe gave 666 for A[1,3] on both seeds and 665 for A[2,3]. The full fixed-order 838-trace gap sweep gave exact minima of 666 for A[1,3] and 665 for A[2,3] and B[3,1]. Consumer compaction priced 3,419 distinct traces and emitted 73 ties.
NEXT LEVER Allow two competing capture edits in the same released window, using the A[2,3]-merged and A[3,3]-relay tie to price their simultaneous storage demand.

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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [443, 665]. Latest KEEP was attempt 100 in lb_quadratic_lifetimes at frozen snapshot snap_0100_adeae94f_cd402534.
Read the accepted contribution in attempts/attempt_0100_lb_quadratic_lifetimes_suffix_rank_separator/REPORT.md.
Use 139 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0119, harness decision REJECT_NO_GAIN, report attempts/attempt_0119_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT candidate/best_4x4.ir scores 665, tying the frozen control after coalescing A[1,3] and giving its former address-one capture window to A[2,3].
DID NOT WORK The fixed-order first probe gave 666 for A[1,3] on both seeds and 665 for A[2,3]. The full fixed-order 838-trace gap sweep gave exact minima of 666 for A[1,3] and 665 for A[2,3] and B[3,1]. Consumer compaction priced 3,419 distinct traces and emitted 73 ties.
NEXT LEVER Allow two competing capture edits in the same released window, using the A[2,3]-merged and A[3,3]-relay tie to price their simultaneous storage demand.

Attempt 0106, harness decision REJECT_NO_GAIN, report attempts/attempt_0106_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT The candidate scores 665, tying the frozen control. It adds a two-hop path for B[3,1] and changes which copy serves its later products.
DID NOT WORK The 60-trial first probe tied 665 by recoloring the existing A[1,3] topology. The 1,975-trace separated, three-node menu reached 667 with all three replicas in tier 1. All-gap pricing covered 819,940 placements, shortlisted 4,912 distinct traces, and checked the first 1,200. The new B[3,1] chain was the only checked 665 in that pass.
NEXT LEVER Jointly vary the gap between the two copies and the copy route of another late-stage input under exact tier capacities.

Attempt 0110, harness decision REJECT_NO_GAIN, report attempts/attempt_0110_ub_paired_routes_free_boundary_relay/REPORT.md
RESULT The best valid candidate costs 665, matching the 665 dispatch control. The 167-second native search priced 4,615 joint schedules. Four returned a canonically verified cost of 665.
DID NOT WORK A dependency-violating test order stopped the first setup. The corrected gate discarded 250 invalid orders before pricing. Another 4,611 valid schedules returned no allocation under the strict 666 cutoff. The search found no 664 witness.
NEXT LEVER Enumerate the next-best allocation of each tying schedule with the observed address-1 occupancy forbidden. Test a simultaneous B-stage and reduction-tree reassociation from any alternate signature. work/occupancies.json identifies the observed occupants, and work/REPLAY.md documents the domain.
