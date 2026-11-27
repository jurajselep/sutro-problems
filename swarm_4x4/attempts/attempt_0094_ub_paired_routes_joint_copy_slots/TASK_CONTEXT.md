# Attempt 0094 — Lane `ub_paired_routes` (`joint_copy_slots`)

- **Created:** 2026-11-27T23:14:34Z
- **Base snapshot:** snap_0089_adeae94f_55cbaa4b
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0094_ub_paired_routes_joint_copy_slots`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0094_ub_paired_routes_joint_copy_slots/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0094_ub_paired_routes_joint_copy_slots/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0094_ub_paired_routes_joint_copy_slots/work`

## Assigned Single-Lever Task
Fix the incumbent arithmetic order and choose copy births, ends and consumer assignments for a bounded group of overlapping replicas with CP-SAT. Compare the fixed incumbent against the best concretely emitted full schedule in that model.

## Selected approach
Bounded fork placement (`fork_sat`)

Selection reason — Attempt 87 used fork_columns and ended REJECT_NO_GAIN. Switch to fork_sat, tried 0 times at ub_score 665 and 0 times across decided experiments.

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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [439, 665]. Latest KEEP was attempt 89 in lb_minimizers at frozen snapshot snap_0089_adeae94f_55cbaa4b.
Read the accepted contribution in attempts/attempt_0089_lb_minimizers_replay_joint_dependencies/REPORT.md.
Use 94 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0087, harness decision REJECT_NO_GAIN, report attempts/attempt_0087_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT candidate/best_4x4.ir is a physically allocated 26-copy program scoring 665, tying the frozen control. Two inputs retain overlapping replicas. Multiplication, addition, copy and exit read costs are 225, 266, 123 and 51.
DID NOT WORK Fixed, capture-window, near-copy, one-extra-slot and two-extra-slot menus on the anchor seeds all tied 665. Nine other anchor runs at width three also tied 665. The first legal-order scout hit a HiGHS thread-scheduler conflict. Its corrected retry screened 900 proposals and ran 18 masters, with minimum priced bound 664.25 and restricted LP 665.
NEXT LEVER Transfer the exact slot duals between neighboring arithmetic orders by matching semantic uses around both late A captures and the intervening B[3,0] stage.

Attempt 0076, harness decision REJECT_UNCHANGED, report attempts/attempt_0076_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT The best changed program scores 665, tying the frozen control. work/best_changed.ir is a verified 26-copy program that retains two overlapping input forks and changes nine arithmetic positions. No strict improvement was found.
DID NOT WORK Compiled quick screens: targeted capture/use pairs produced 2,316 distinct survivors from 2,739,000 proposals (790,776 legal); explicit new-overlap insertions produced 34,243 from 125,209; slides across 24 controls screened 488,985 proposals (154,435 legal). Complete recoloring was measured separately: corrected runs produced 5,886 changed allocations, including repeated traces, with 5,880 proven optimal and six feasible without an optimality proof. Batch minima were 667 for the first corrected focus pass; 666 for paired retiming, insertions and slides; 665 for slot-price feedback, wide and escape walks and disjoint edit combinations. Seventy-two additional cutoff calls were excluded by their continuous LP bound before a complete allocation. Restricted joint CP-SAT returned UNKNOWN in 75 s after 2,523,741 branches. An initial arithmetic-birth cut indexing error was corrected before the c
NEXT LEVER Solve the two A capture windows with the B[3,0] transition using tier-history columns that also charge the physical copy gaps, keeping the late copy order explicit.

Attempt 0069, harness decision REJECT_UNCHANGED, report attempts/attempt_0069_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT The best changed program scores 665, tying the frozen 665 incumbent. work/best_changed_fork.ir is a concrete verified program with an additional overlapping input replica. No 664 program was found.
DID NOT WORK Quick screens covered 4,744 initial orders, 7,559 terminal-window orders, 1,679 orders around the original fork, 1,300 prefix/suffix compositions and 21,364 explicit insertions plus 2,402 probe edits and 1,184 insertions on the two-fork witness. The 145 completed history-master calls left a minimum lower bound of 664 and minimum restricted objective of 665. Exact coloring of the terminal shortlist, compositions, and explicit insertions all reached 665. A six-dual cross-screen excluded 5,106 of 7,200 terminal survivors. Three composition allocations and one second-insertion allocation returned feasible assignments without proven optimality at the reporting cutoff. The explicit existing-copy retiming sweep had no completed summary by that cutoff.
NEXT LEVER Use the twin-fork 665 witness to jointly retime the two tier-one captures and redirect one late read across the competing B[3,0] stage.
