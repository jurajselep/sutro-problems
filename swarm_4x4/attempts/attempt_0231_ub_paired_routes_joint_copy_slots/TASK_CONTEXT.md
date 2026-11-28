# Attempt 0231 — Lane `ub_paired_routes` (`joint_copy_slots`)

- **Created:** 2026-11-28T02:23:08Z
- **Base snapshot:** snap_0196_adeae94f_479ce782
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0231_ub_paired_routes_joint_copy_slots`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0231_ub_paired_routes_joint_copy_slots/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0231_ub_paired_routes_joint_copy_slots/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0231_ub_paired_routes_joint_copy_slots/work`

## Assigned Single-Lever Task
Start from a legal trace with two overlapping copies of one value. Enumerate opportunities to coalesce their consumers into a shorter-lived copy and spend the freed cheap slot on a competing value. Verify the concrete whole-program score.

## Selected approach
Coalesce replica branches (`replica_coalescing`)

Selection reason — Attempt 213 used relay_chain and ended REJECT_NO_GAIN. Switch to replica_coalescing, tried 1 times at ub_score 665 and 1 times across decided experiments.

Previous experiment using this method. Change the mathematical case, lemma, or search neighborhood; identify the difference in your report.
#119 Coalesce replica branches (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0119_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT candidate/best_4x4.ir scores 665, tying the frozen control after coalescing A[1,3] and giving its former address-one capture window to A[2,3].
DID NOT WORK The fixed-order first probe gave 666 for A[1,3] on both seeds and 665 for A[2,3]. The full fixed-order 838-trace gap sweep gave exact minima of 666 for A[1,3] and 665 for A[2,3] and B[3,1]. Consumer compaction priced 3,419 distinct traces and emitted 73 ties.
NEXT LEVER Allow two competing capture edits in the same released window, using the A[2,3]-merged and A[3,3]-relay tie to price their simultaneous storage demand.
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
2026-11-28T00:58:37Z | attempt=0152 | lane=ub_paired_routes | slug=truncated_three_leg_cycles | ctrl=665 | cand=672 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The best genuine three-leg orbit circuit costs 672. Frozen control costs 665.
2026-11-28T01:09:05Z | attempt=0161 | lane=ub_paired_routes | slug=joint_copy_slots | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying the frozen control. It uses 28 copies and four inputs have overlapping replicas that each serve a real read.
2026-11-28T01:40:55Z | attempt=0185 | lane=ub_paired_routes | slug=joint_copy_slots | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The frozen incumbent and best emitted full schedule both score 665. candidate/best_4x4.ir has six input roots with useful overlapping replicas and 30 copies ver
2026-11-28T02:19:36Z | attempt=0213 | lane=ub_paired_routes | slug=joint_copy_slots | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, tying the frozen control with a new B[3,2] two-hop route and a retimed B[3,3] capture.
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [448, 665]. Latest KEEP was attempt 196 in lb_minimizers at frozen snapshot snap_0196_adeae94f_479ce782.
Read the accepted contribution in attempts/attempt_0196_lb_minimizers_parallel_character_replay/REPORT.md.
Use 231 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0213, harness decision REJECT_NO_GAIN, report attempts/attempt_0213_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT candidate/best_4x4.ir scores 665, tying the frozen control with a new B[3,2] two-hop route and a retimed B[3,3] capture.
DID NOT WORK The first separated B[3,2] relay scored 666 with partition (relay,relay,final,final). The 463-trace slide and 2,185-trace sampled paired probes tied 665. The B[3,2]/B[3,3] cap-665 price screen left 1,132 pairs, and the first 350 distinct full traces yielded one 665.
NEXT LEVER Hold the separated descending B[3,2] chain and jointly free the placement of the B[3,1] and B[3,3] captures at its two boundaries.

Attempt 0185, harness decision REJECT_NO_GAIN, report attempts/attempt_0185_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT The frozen incumbent and best emitted full schedule both score 665. candidate/best_4x4.ir has six input roots with useful overlapping replicas and 30 copies versus one such root and 25 copies in the incumbent. CP-SAT proved six is maximal and 30 copies are necessary for six in the final model.
DID NOT WORK The four-root probe reached 665 with 25 copies. An eight-root untrimmed model optimized five useful forks at 665 with 29 copies. Its width-three retry emitted the same score and fork count, with objective 3137 and bound 3143 at 45 s. The untrimmed 32-input runs emitted 665 with six forks and 30 copies, but left secondary objective gaps at 70 s and 50 s. Exact-last-read trimming closed the gap. Requiring one three-way overlap with three later arithmetic consumers was infeasible in both the width-three input model and the final seven-tier all-root model. Early probe errors in the exit index, OR-Tools Boolean comparison and NumPy JSON serialization were fixed before replay.
NEXT LEVER On one neighboring dependency-respecting arithmetic order, move the first B[3,3] product across the adjacent tier-one capture and reprice the fixed trace before solving its copy slots.

Attempt 0161, harness decision REJECT_NO_GAIN, report attempts/attempt_0161_ub_paired_routes_joint_copy_slots/REPORT.md
RESULT candidate/best_4x4.ir scores 665, tying the frozen control. It uses 28 copies and four inputs have overlapping replicas that each serve a real read.
DID NOT WORK The fixed-slot model ties 665. Last-read trimming reduced its complete menu from 3,647 to 586 columns. The smaller relay slot menu cannot fork both A[2,3] and A[3,3] at 665 after trimming. The untrimmed solve counted replicas that had already served their last read. The first eight-tier test hit the inherited 320-cut assertion. At the corrected 512-cut limit, the width-three dense relay and full-width dense four-fork models both priced at 665.
NEXT LEVER Jointly stagger the first products of B[3,1] and B[3,2] across their panel boundary, preserving each output reduction's dependencies, and use the unrestricted-gap dual to screen before physical allocation.
