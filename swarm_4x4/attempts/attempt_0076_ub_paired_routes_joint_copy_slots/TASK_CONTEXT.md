# Attempt 0076 — Lane `ub_paired_routes` (`joint_copy_slots`)

- **Created:** 2026-11-27T22:41:48Z
- **Base snapshot:** snap_0070_adeae94f_684dbab9
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0076_ub_paired_routes_joint_copy_slots`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0076_ub_paired_routes_joint_copy_slots/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0076_ub_paired_routes_joint_copy_slots/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0076_ub_paired_routes_joint_copy_slots/work`

## Assigned Single-Lever Task
Explore overlapping live copies of an input or partial sum on the frozen incumbent. Attempt 0052 certified the 666 trace for single-live-copy placements. Change a replica use and a copy lifetime together, use compiled pricing to shortlist, exactly recolor contenders, and emit a concrete improving program. Measure complete allocations separately from quick screens.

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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [437, 665]. Latest KEEP was attempt 70 in lb_minimizers at frozen snapshot snap_0070_adeae94f_684dbab9.
Read the accepted contribution in attempts/attempt_0070_lb_minimizers_extremal_counts/REPORT.md.
Use 76 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Start with the most recent actionable NEXT LEVER below that is still open at this snapshot. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0069, harness decision REJECT_UNCHANGED, report attempts/attempt_0069_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT The best changed program scores 665, tying the frozen 665 incumbent. work/best_changed_fork.ir is a concrete verified program with an additional overlapping input replica. No 664 program was found.
DID NOT WORK Quick screens covered 4,744 initial orders, 7,559 terminal-window orders, 1,679 orders around the original fork, 1,300 prefix/suffix compositions and 21,364 explicit insertions plus 2,402 probe edits and 1,184 insertions on the two-fork witness. The 145 completed history-master calls left a minimum lower bound of 664 and minimum restricted objective of 665. Exact coloring of the terminal shortlist, compositions, and explicit insertions all reached 665. A six-dual cross-screen excluded 5,106 of 7,200 terminal survivors. Three composition allocations and one second-insertion allocation returned feasible assignments without proven optimality at the reporting cutoff. The explicit existing-copy retiming sweep had no completed summary by that cutoff.
NEXT LEVER Use the twin-fork 665 witness to jointly retime the two tier-one captures and redirect one late read across the competing B[3,0] stage.

Attempt 0060, harness decision KEEP, report attempts/attempt_0060_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT candidate/best_4x4.ir scores 665, improving the frozen 666 program by one. A solver-free integer replay also establishes 665 as the minimum for this arithmetic order and operand DAG with arbitrary copies.
DID NOT WORK Quick screens: the initial 0.33 s native probe individually priced 8,295 single edits, 257,411 same-root double edits and 13,044 two-root pairs. Its one distinct overlapping survivor was excluded by the allocation LP bound of 672, without a complete allocation. Two-resident history pricing took 45 master solves and about 4.2 s before integer selection. The all-mask follow-up took 43 master solves and about 4.4 s, and excluded 664 by exact dual replay (665000000/1000000).
NEXT LEVER On a reordered arithmetic trace, reprice the full live-tier sets to locate another profitable overlap.

Attempt 0047, harness decision REJECT_UNCHANGED, report attempts/attempt_0047_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT The best validated changed trace scores 667. No strict improvement found in the completed runs. The candidate IR matches the frozen snapshot byte for byte.
DID NOT WORK The wide beam in 1.610 s priced 186,849 two-origin pairs individually and 777,115 same-origin double edits. Componentwise group bounds excluded 291,682,731,226 further Cartesian-product pairs. Its 2,038 strict-cutoff survivors took 56.928 s in the exact pipeline and produced no witness. The exhaustive two-stage pass in 20.458 s priced 4,914,420 new two-stage shapes and 117,462 two-origin pairs individually. Its group bounds excluded 11,295,628,023,120 further pairs. Its 1,471 strict-cutoff survivors took 55.648 s and produced no witness. Both attained cheap bound 664 without a matching feasible score. Neutral restagings and alternate same-gap orders on the original and sibling outer witnesses also yielded zero strict witnesses. The cross-run audit in work/summary_final.log counted 14,079 distinct SSA schedules across 15,706 completed route recolor calls, including the three main passes. 
NEXT LEVER Search connected copy clusters using both relative orders at every shared gap inside the native screen, so reversed orders can rescue routes that the original ordering prunes.
