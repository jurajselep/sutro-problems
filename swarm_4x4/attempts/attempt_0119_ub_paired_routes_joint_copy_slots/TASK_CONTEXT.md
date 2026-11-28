# Attempt 0119 — Lane `ub_paired_routes` (`joint_copy_slots`)

- **Created:** 2026-11-27T23:53:12Z
- **Base snapshot:** snap_0100_adeae94f_cd402534
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0119_ub_paired_routes_joint_copy_slots`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0119_ub_paired_routes_joint_copy_slots/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0119_ub_paired_routes_joint_copy_slots/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0119_ub_paired_routes_joint_copy_slots/work`

## Assigned Single-Lever Task
Start from a legal trace with two overlapping copies of one value. Enumerate opportunities to coalesce their consumers into a shorter-lived copy and spend the freed cheap slot on a competing value. Verify the concrete whole-program score.

## Selected approach
Coalesce replica branches (`replica_coalescing`)

Selection reason — Attempt 106 used relay_chain and ended REJECT_NO_GAIN. Switch to replica_coalescing, tried 0 times at ub_score 665 and 0 times across decided experiments.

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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [443, 665]. Latest KEEP was attempt 100 in lb_quadratic_lifetimes at frozen snapshot snap_0100_adeae94f_cd402534.
Read the accepted contribution in attempts/attempt_0100_lb_quadratic_lifetimes_suffix_rank_separator/REPORT.md.
Use 119 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0106, harness decision REJECT_NO_GAIN, report attempts/attempt_0106_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT The candidate scores 665, tying the frozen control. It adds a two-hop path for B[3,1] and changes which copy serves its later products.
DID NOT WORK The 60-trial first probe tied 665 by recoloring the existing A[1,3] topology. The 1,975-trace separated, three-node menu reached 667 with all three replicas in tier 1. All-gap pricing covered 819,940 placements, shortlisted 4,912 distinct traces, and checked the first 1,200. The new B[3,1] chain was the only checked 665 in that pass.
NEXT LEVER Jointly vary the gap between the two copies and the copy route of another late-stage input under exact tier capacities.

Attempt 0110, harness decision REJECT_NO_GAIN, report attempts/attempt_0110_ub_paired_routes_free_boundary_relay/REPORT.md
RESULT The best valid candidate costs 665, matching the 665 dispatch control. The 167-second native search priced 4,615 joint schedules. Four returned a canonically verified cost of 665.
DID NOT WORK A dependency-violating test order stopped the first setup. The corrected gate discarded 250 invalid orders before pricing. Another 4,611 valid schedules returned no allocation under the strict 666 cutoff. The search found no 664 witness.
NEXT LEVER Enumerate the next-best allocation of each tying schedule with the observed address-1 occupancy forbidden. Test a simultaneous B-stage and reduction-tree reassociation from any alternate signature. work/occupancies.json identifies the observed occupants, and work/REPLAY.md documents the domain.

Attempt 0094, harness decision REJECT_NO_GAIN, report attempts/attempt_0094_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT The incumbent and the best emitted full schedule both score 665. The selected candidate/best_4x4.ir adds a second overlapping input fork at A[2,3] and uses 26 copies versus the incumbent's 25.
DID NOT WORK The frozen-tier four-gap probe proved 665 in 0.20 s and its exact-end repeat in 0.26 s. Free-tier CP-SAT before dual constraints emitted 665 with bound 253 after 30 s. The mask-projection-only twin model returned UNKNOWN after 45 s. A five-root reroute emitted 665 with 29 copies.
NEXT LEVER Move the intervening B[3,0] use across one late A capture in a neighboring arithmetic order and reprice that trace before solving its copy slots.
