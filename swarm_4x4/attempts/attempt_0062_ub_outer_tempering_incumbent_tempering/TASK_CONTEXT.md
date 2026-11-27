# Attempt 0062 — Lane `ub_outer_tempering` (`incumbent_tempering`)

- **Created:** 2026-11-27T22:06:55Z
- **Base snapshot:** snap_0051_ee3356cc_94a34d28
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0062_ub_outer_tempering_incumbent_tempering`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0062_ub_outer_tempering_incumbent_tempering/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0062_ub_outer_tempering_incumbent_tempering/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0062_ub_outer_tempering_incumbent_tempering/work`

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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [433, 666]. Latest KEEP was attempt 51 in lb_copy_charge at frozen snapshot snap_0051_ee3356cc_94a34d28.
Read the accepted contribution in attempts/attempt_0051_lb_copy_charge_clean_directions/REPORT.md.
Use 62 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Start with the most recent actionable NEXT LEVER below that is still open at this snapshot. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0048, harness decision KEEP, report attempts/attempt_0048_ub_outer_tempering_outer_667_tempering/REPORT.md
RESULT Goal reached. candidate/best_4x4.ir scores 666 with 64 mul, 48 add, 24 copy and maximum address 44. SHA-256 ee3356ccb878f9005b17f5b3c8f11fb160abe9cf62f751fc2fa66887078dac85.
DID NOT WORK RNG 4801 on original 667 tied 667 (22.000 s, 2,960,967 valid, 134,589/s). Hot RNG 4802 on original 667 tied 667 (205.011 s, 18,935,141 valid, 92,361/s). Semantic-block RNG 4804 took a 668 seed to 667 (170.002 s, 14,043,057 valid, 82,606/s). Restaging RNG 4805 on original 667 tied 667 (160.001 s, 12,520,567 valid, 78,253/s). Six-replica tempering RNG 4806 seeded with the 666 and two 667 traces stayed at 666 (125.014 s, 14,811,822 valid, 118,482/s, 144 swaps). Exact coloring batches of 41 and 277 pre-win SSA traces had minimum 667. Post-win coloring reached a minimum of 666 over 814 trace optima.
NEXT LEVER Jointly reschedule the multiply/add windows around the changed reduction trees of the new 24-copy witness.
