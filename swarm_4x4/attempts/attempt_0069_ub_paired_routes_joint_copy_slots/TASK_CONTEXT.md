# Attempt 0069 — Lane `ub_paired_routes` (`joint_copy_slots`)

- **Created:** 2026-11-27T22:25:01Z
- **Base snapshot:** snap_0056_adeae94f_a2c20a9e
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0069_ub_paired_routes_joint_copy_slots`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0069_ub_paired_routes_joint_copy_slots/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0069_ub_paired_routes_joint_copy_slots/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0069_ub_paired_routes_joint_copy_slots/work`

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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [436, 665]. Latest KEEP was attempt 56 in lb_operand_pairs at frozen snapshot snap_0056_adeae94f_a2c20a9e.
Read the accepted contribution in attempts/attempt_0056_lb_operand_pairs_four_cell_pairs/REPORT.md.
Use 69 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Start with the most recent actionable NEXT LEVER below that is still open at this snapshot. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0060, harness decision KEEP, report attempts/attempt_0060_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT candidate/best_4x4.ir scores 665, improving the frozen 666 program by one. A solver-free integer replay also establishes 665 as the minimum for this arithmetic order and operand DAG with arbitrary copies.
DID NOT WORK Quick screens: the initial 0.33 s native probe individually priced 8,295 single edits, 257,411 same-root double edits and 13,044 two-root pairs. Its one distinct overlapping survivor was excluded by the allocation LP bound of 672, without a complete allocation. Two-resident history pricing took 45 master solves and about 4.2 s before integer selection. The all-mask follow-up took 43 master solves and about 4.4 s, and excluded 664 by exact dual replay (665000000/1000000).
NEXT LEVER On a reordered arithmetic trace, reprice the full live-tier sets to locate another profitable overlap.

Attempt 0047, harness decision REJECT_UNCHANGED, report attempts/attempt_0047_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT The best validated changed trace scores 667. No strict improvement found in the completed runs. The candidate IR matches the frozen snapshot byte for byte.
DID NOT WORK The wide beam in 1.610 s priced 186,849 two-origin pairs individually and 777,115 same-origin double edits. Componentwise group bounds excluded 291,682,731,226 further Cartesian-product pairs. Its 2,038 strict-cutoff survivors took 56.928 s in the exact pipeline and produced no witness. The exhaustive two-stage pass in 20.458 s priced 4,914,420 new two-stage shapes and 117,462 two-origin pairs individually. Its group bounds excluded 11,295,628,023,120 further pairs. Its 1,471 strict-cutoff survivors took 55.648 s and produced no witness. Both attained cheap bound 664 without a matching feasible score. Neutral restagings and alternate same-gap orders on the original and sibling outer witnesses also yielded zero strict witnesses. The cross-run audit in work/summary_final.log counted 14,079 distinct SSA schedules across 15,706 completed route recolor calls, including the three main passes. 
NEXT LEVER Search connected copy clusters using both relative orders at every shared gap inside the native screen, so reversed orders can rescue routes that the original ordering prunes.

Attempt 0036, harness decision REJECT_NO_GAIN, report attempts/attempt_0036_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT Best verified cost is 667. No strict improvement in 5,549 completed cutoff trials.
DID NOT WORK opening completed 1100 trials (dual=1100); minimum recorded rational bound 666.5.
NEXT LEVER Jointly retime the row-1/row-2 shared-B capture pair around the adjacent B[3,0] and B[3,3] staging cuts, with both copy orders enabled.
