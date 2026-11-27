# Attempt 0110 — Lane `ub_paired_routes` (`free_boundary_relay`)

- **Created:** 2026-11-27T23:43:18Z
- **Base snapshot:** snap_0100_adeae94f_cd402534
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0110_ub_paired_routes_free_boundary_relay`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0110_ub_paired_routes_free_boundary_relay/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0110_ub_paired_routes_free_boundary_relay/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0110_ub_paired_routes_free_boundary_relay/work`

## Assigned Single-Lever Task
Reprice the late B[3,1] relay together with the A[1,3] capture while allowing physical boundary occupancy to change on the 665-point combined early-panel seed. One CPU, three-minute search.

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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [443, 665]. Latest KEEP was attempt 100 in lb_quadratic_lifetimes at frozen snapshot snap_0100_adeae94f_cd402534.
Read the accepted contribution in attempts/attempt_0100_lb_quadratic_lifetimes_suffix_rank_separator/REPORT.md.
Use 110 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0094, harness decision REJECT_NO_GAIN, report attempts/attempt_0094_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT The incumbent and the best emitted full schedule both score 665. The selected candidate/best_4x4.ir adds a second overlapping input fork at A[2,3] and uses 26 copies versus the incumbent's 25.
DID NOT WORK The frozen-tier four-gap probe proved 665 in 0.20 s and its exact-end repeat in 0.26 s. Free-tier CP-SAT before dual constraints emitted 665 with bound 253 after 30 s. The mask-projection-only twin model returned UNKNOWN after 45 s. A five-root reroute emitted 665 with 29 copies.
NEXT LEVER Move the intervening B[3,0] use across one late A capture in a neighboring arithmetic order and reprice that trace before solving its copy slots.

Attempt 0087, harness decision REJECT_NO_GAIN, report attempts/attempt_0087_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT candidate/best_4x4.ir is a physically allocated 26-copy program scoring 665, tying the frozen control. Two inputs retain overlapping replicas. Multiplication, addition, copy and exit read costs are 225, 266, 123 and 51.
DID NOT WORK Fixed, capture-window, near-copy, one-extra-slot and two-extra-slot menus on the anchor seeds all tied 665. Nine other anchor runs at width three also tied 665. The first legal-order scout hit a HiGHS thread-scheduler conflict. Its corrected retry screened 900 proposals and ran 18 masters, with minimum priced bound 664.25 and restricted LP 665.
NEXT LEVER Transfer the exact slot duals between neighboring arithmetic orders by matching semantic uses around both late A captures and the intervening B[3,0] stage.

Attempt 0076, harness decision REJECT_UNCHANGED, report attempts/attempt_0076_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT The best changed program scores 665, tying the frozen control. work/best_changed.ir is a verified 26-copy program that retains two overlapping input forks and changes nine arithmetic positions. No strict improvement was found.
DID NOT WORK Compiled quick screens: targeted capture/use pairs produced 2,316 distinct survivors from 2,739,000 proposals (790,776 legal); explicit new-overlap insertions produced 34,243 from 125,209; slides across 24 controls screened 488,985 proposals (154,435 legal). Complete recoloring was measured separately: corrected runs produced 5,886 changed allocations, including repeated traces, with 5,880 proven optimal and six feasible without an optimality proof. Batch minima were 667 for the first corrected focus pass; 666 for paired retiming, insertions and slides; 665 for slot-price feedback, wide and escape walks and disjoint edit combinations. Seventy-two additional cutoff calls were excluded by their continuous LP bound before a complete allocation. Restricted joint CP-SAT returned UNKNOWN in 75 s after 2,523,741 branches. An initial arithmetic-birth cut indexing error was corrected before the c
NEXT LEVER Solve the two A capture windows with the B[3,0] transition using tier-history columns that also charge the physical copy gaps, keeping the late copy order explicit.
