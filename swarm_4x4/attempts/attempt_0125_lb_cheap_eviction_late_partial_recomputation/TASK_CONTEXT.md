# Attempt 0125 — Lane `lb_cheap_eviction` (`late_partial_recomputation`)

- **Created:** 2026-11-28T00:04:13Z
- **Base snapshot:** snap_0100_adeae94f_cd402534
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0125_lb_cheap_eviction_late_partial_recomputation`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0125_lb_cheap_eviction_late_partial_recomputation/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0125_lb_cheap_eviction_late_partial_recomputation/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0125_lb_cheap_eviction_late_partial_recomputation/work`

## Assigned Single-Lever Task
Starting with attempt 112's 13-high-read witness, recompute or split its high C00, C02 and C21 partial sums and minimize actual instruction and output reads above 25.

## Shared Memory Files to Read First
1. `/home/mnau/Projects/sutro-problems/swarm_4x4/CONTRACT.md`
2. `/home/mnau/Projects/sutro-problems/swarm_4x4/BRIEF.md`
3. `/home/mnau/Projects/sutro-problems/swarm_4x4/GAPS.md`
4. `/home/mnau/Projects/sutro-problems/swarm_4x4/BETS.md`
5. `/home/mnau/Projects/sutro-problems/swarm_4x4/DEAD_ENDS.md`
6. `/home/mnau/Projects/sutro-problems/swarm_4x4/PRIOR_ART.md`

## Last 50 Attempts in Lane `lb_cheap_eviction`
```text
2026-11-27T19:59:52Z | attempt=0035 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=428 | cand=426 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Candidate Lean lower bound 426, up from attempt 0032’s 425. The private locked gate reports [426, 667] and axioms_ok=true.
2026-11-27T20:32:44Z | attempt=0049 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=432 | cand=430 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean excludes two of the seven projected count rows at cap 430. Five survive and the private locked gate reports [430, 667] with axioms_ok=true.
2026-11-27T22:19:49Z | attempt=0059 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=436 | cand=433 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean checks six possible four-cell count tuples at cost 433 and a new chronology-and-rank cut for their tight one-read cases. The local locked gate reports [433
2026-11-27T22:36:36Z | attempt=0067 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=437 | cand=436 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean excludes eight of the 43 projected cost-436 rows and certifies five surviving four-cell tuples. The locked gate reports [436, 665] with axioms_ok=true.
2026-11-27T22:55:57Z | attempt=0072 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=438 | cand=438 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean raises the unconditional lower bound from 437 to 438. The cached locked gate reports [438, 665], gap 227, and axioms_ok=true.
2026-11-27T23:12:45Z | attempt=0081 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=439 | cand=438 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean checks a nested-capacity inequality at one instruction boundary. The occupancy model retains all 14 cost-438 rows and the checked lower bound remains 438.
2026-11-27T23:25:47Z | attempt=0092 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=440 | cand=440 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean checks the unconditional lower bound 440, up from 439. The two-cut inequality excludes all ten cost-439 projected rows and leaves ten at 440.
2026-11-27T23:39:50Z | attempt=0101 | lane=lb_cheap_eviction | slug=first_final_output | decision=REJECT_UNCHANGED | reason=Frozen lb proposal is byte-identical to snap_0090_adeae94f_df67752e. Scoring skipped.
2026-11-28T00:00:01Z | attempt=0112 | lane=lb_cheap_eviction | slug=high_read_counterexample | decision=REJECT_UNCHANGED | reason=Frozen lb proposal is byte-identical to current control. Scoring skipped.
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [443, 665]. Latest KEEP was attempt 100 in lb_quadratic_lifetimes at frozen snapshot snap_0100_adeae94f_cd402534.
Read the accepted contribution in attempts/attempt_0100_lb_quadratic_lifetimes_suffix_rank_separator/REPORT.md.
Use 125 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0112, harness decision REJECT_UNCHANGED, report attempts/attempt_0112_lb_cheap_eviction_high_read_counterexample/REPORT.md
RESULT The best canonically verified program uses 13 reads above address 25, all instruction sources. It has zero expensive exit reads and total Sutro cost 1038. This probe leaves the proposed universal R25≥11 open.
DID NOT WORK Whole-interval allocation reached 20 on the current 665 witness, 14 on the historical 667 witness and 13 on a three-inner-index prefix / one-inner-index suffix order. Annealing and the segment relaxation did not improve 13. The auxiliary witness is evaluated for R25 only and remains in work.
NEXT LEVER The 13-read witness charges ten source reads of original inputs and three quadrant partial sums. Test late recomputation of those three partial sums while preserving the ten initial-input reads; audit the resulting program and all its exit reads.

Attempt 0101, harness decision REJECT_UNCHANGED, report attempts/attempt_0101_lb_cheap_eviction_first_final_output/REPORT.md
RESULT A Lean-checked 4×4 witness refutes a general expensive read after the first cheap-input overwrite. It recovers the still-needed operand from cheap linear combinations. The certified lower bound stays 440.
DID NOT WORK The incumbent's first structural overwrite at threshold four reads its old version at step 29; its first downstream use at step 30 is cheap. All 41 cap-440 Hall rows have c=0 and N4=28, but the scalar projection gives no way to force a written nonmultiplication read after the overwrite, so no row is excluded.
NEXT LEVER For Q4=0 tight rows, show that a future cheap operand after an overwrite lies outside the span of the cheap residents plus unwritten expensive input vectors. This would force a written nonmultiplication read and contradict the saturated N4 budget.

Attempt 0092, harness decision REJECT_NO_GAIN, report attempts/attempt_0092_lb_cheap_eviction_first_final_output/REPORT.md
RESULT Lean checks the unconditional lower bound 440, up from 439. The two-cut inequality excludes all ten cost-439 projected rows and leaves ten at 440.
DID NOT WORK Fixed late cuts lose strength when the boundary instruction reads a quadratic above four. Using only cuts nine and ten leaves a 36-read Q4=2 case. Adding cut eight raises that floor to 39.
NEXT LEVER Refine the interval rank accounting by tracking the identities of carried quadratics in the ten surviving cost-440 rows.
