# Attempt 0075 — Lane `ub_outer_tempering` (`incumbent_tempering`)

- **Created:** 2026-11-27T22:41:48Z
- **Base snapshot:** snap_0070_adeae94f_684dbab9
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0075_ub_outer_tempering_incumbent_tempering`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0075_ub_outer_tempering_incumbent_tempering/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0075_ub_outer_tempering_incumbent_tempering/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0075_ub_outer_tempering_incumbent_tempering/work`

## Assigned Single-Lever Task
Start from the frozen candidate IR supplied with this attempt. Use the native schedule search from attempt 0048, with distinct recorded seeds and coupled neutral mutations that move both products and copies. Allow temporary uphill moves. Return the best concrete program if it strictly beats the frozen score. Log wall time, valid proposals and exact read costs.

## Shared Memory Files to Read First
1. `/home/mnau/Projects/sutro-problems/swarm_4x4/CONTRACT.md`
2. `/home/mnau/Projects/sutro-problems/swarm_4x4/BRIEF.md`
3. `/home/mnau/Projects/sutro-problems/swarm_4x4/GAPS.md`
4. `/home/mnau/Projects/sutro-problems/swarm_4x4/BETS.md`
5. `/home/mnau/Projects/sutro-problems/swarm_4x4/DEAD_ENDS.md`
6. `/home/mnau/Projects/sutro-problems/swarm_4x4/PRIOR_ART.md`

## Last 50 Attempts in Lane `ub_outer_tempering`
```text
2026-11-27T20:20:55Z | attempt=0048 | lane=ub_outer_tempering | slug=outer_667_tempering | ctrl=667 | cand=666 | eval=v1.0.0 | decision=KEEP | snapshot=snap_0048_ee3356cc_4a5b4db6 | bounds=[430, 666] | note=Goal reached. candidate/best_4x4.ir scores 666 with 64 mul, 48 add, 24 copy and maximum address 44. SHA-256 ee3356ccb878f9005b17f5b3c8f11fb160abe9cf62f751fc2fa6
2026-11-27T22:21:32Z | attempt=0062 | lane=ub_outer_tempering | slug=incumbent_tempering | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, one unit below the frozen 666. Seed 6201 reached 665 at 26.1003 s.
2026-11-27T22:36:36Z | attempt=0065 | lane=ub_outer_tempering | slug=incumbent_tempering | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [437, 665]. Latest KEEP was attempt 70 in lb_minimizers at frozen snapshot snap_0070_adeae94f_684dbab9.
Read the accepted contribution in attempts/attempt_0070_lb_minimizers_extremal_counts/REPORT.md.
Use 75 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Start with the most recent actionable NEXT LEVER below that is still open at this snapshot. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0065, harness decision REJECT_UNCHANGED, report attempts/attempt_0065_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Native search and exact recoloring both reached 665, tying the supplied 665 program. No strict improvement was found. Elapsed wall time from dispatch through reporting was 576.1 s.
DID NOT WORK Seeds 65 and 6501 through 6510 all tied 665. Across 1,283.131 summed run seconds, overlapping in wall time, they produced 99,520,670 valid proposals, including 12,405,346 coupled proposals. The runs accepted 142,067 neutral coupled moves, 1,121,909 uphill moves and 258 replica exchanges. See work/run_metrics.tsv for wall time, scores and exact read costs by seed, and the replica logs for each RNG stream.
NEXT LEVER Reprice overlapping copy histories on reordered arithmetic traces that tied at 665.

Attempt 0062, harness decision REJECT_NO_GAIN, report attempts/attempt_0062_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT candidate/best_4x4.ir scores 665, one unit below the frozen 666. Seed 6201 reached 665 at 26.1003 s.
DID NOT WORK Seed 62 tied 666 with 2,137,365 valid proposals in 10.0003 s. Seed 6202 tied 666 with 28,358,470 in 225.004 s. Bundle seeds 6203, 6204 and 6205 tied 666 with 1,405,499 in 20.0041 s, 19,262,569 in 150.006 s and 16,599,126 in 150.002 s. Independent-displacement seeds 6206 and 6207 tied 666 with 16,744,541 in 115.001 s and 14,954,129 in 115.003 s. Across all seeds, 131,307,956 proposals passed native validity checks and 914,024 uphill steps were accepted.
NEXT LEVER On the 665 witness, couple staging and product displacements across two competing output reductions with expensive addition reads.

Attempt 0048, harness decision KEEP, report attempts/attempt_0048_ub_outer_tempering_outer_667_tempering/REPORT.md
RESULT Goal reached. candidate/best_4x4.ir scores 666 with 64 mul, 48 add, 24 copy and maximum address 44. SHA-256 ee3356ccb878f9005b17f5b3c8f11fb160abe9cf62f751fc2fa66887078dac85.
DID NOT WORK RNG 4801 on original 667 tied 667 (22.000 s, 2,960,967 valid, 134,589/s). Hot RNG 4802 on original 667 tied 667 (205.011 s, 18,935,141 valid, 92,361/s). Semantic-block RNG 4804 took a 668 seed to 667 (170.002 s, 14,043,057 valid, 82,606/s). Restaging RNG 4805 on original 667 tied 667 (160.001 s, 12,520,567 valid, 78,253/s). Six-replica tempering RNG 4806 seeded with the 666 and two 667 traces stayed at 666 (125.014 s, 14,811,822 valid, 118,482/s, 144 swaps). Exact coloring batches of 41 and 277 pre-win SSA traces had minimum 667. Post-win coloring reached a minimum of 666 over 814 trace optima.
NEXT LEVER Jointly reschedule the multiply/add windows around the changed reduction trees of the new 24-copy witness.
