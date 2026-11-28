# Attempt 0132 — Lane `lb_cheap_eviction` (`first_final_output`)

- **Created:** 2026-11-28T00:11:38Z
- **Base snapshot:** snap_0100_adeae94f_cd402534
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0132_lb_cheap_eviction_first_final_output`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0132_lb_cheap_eviction_first_final_output/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0132_lb_cheap_eviction_first_final_output/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0132_lb_cheap_eviction_first_final_output/work`

## Assigned Single-Lever Task
At one common instruction boundary, count permanent outputs and still-needed operands in cells 1–4 and cells 5–9 separately. Derive a nested-capacity inequality and test it against the current minimum rows.

## Selected approach
Nested four- and nine-cell residency (`nested_residency`)

Selection reason — Attempt 115 used resident_automaton and ended REJECT_NO_GAIN. Switch to nested_residency, tried 0 times at lb_score 443 and 1 times across decided experiments.

Previous experiment using this method. Change the mathematical case, lemma, or search neighborhood; identify the difference in your report.
#81 Nested four- and nine-cell residency (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0081_lb_cheap_eviction_first_final_output/REPORT.md
RESULT Lean checks a nested-capacity inequality at one instruction boundary. The occupancy model retains all 14 cost-438 rows and the checked lower bound remains 438.
DID NOT WORK Exact band occupancy and charging the middle-band reads against R_4-R_9 exclude zero rows. A conditional clean-projection and first-suffix-product argument would force Q4>=1 and excludes two rows in the model, leaving 12. The arithmetic equality split checks in Lean, while the operand-mask provenance and scratch implications remain unformalized.
NEXT LEVER Prove that a permanently finalized address never read in the suffix has zero coefficient in every suffix multiplication operand mask, then carry the tight-cut quadratic rank to the first suffix product.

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
2026-11-28T00:07:11Z | attempt=0115 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=443 | cand=443 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=All 23 cost-443 rows survive the four-cell residency automaton. The imported Lean proposal checks at lower bound 443.
2026-11-28T00:11:38Z | attempt=0125 | lane=lb_cheap_eviction | slug=late_partial_recomputation | decision=REJECT_UNCHANGED | reason=Frozen lb proposal is byte-identical to current control. Scoring skipped.
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [443, 665]. Latest KEEP was attempt 100 in lb_quadratic_lifetimes at frozen snapshot snap_0100_adeae94f_cd402534.
Read the accepted contribution in attempts/attempt_0100_lb_quadratic_lifetimes_suffix_rank_separator/REPORT.md.
Use 132 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0125, harness decision REJECT_UNCHANGED, report attempts/attempt_0125_lb_cheap_eviction_late_partial_recomputation/REPORT.md
RESULT Best independently scored auxiliary witness has 13 instruction reads above address 25 and zero expensive exits. Its total cost is 1038. Recomputing the three named partial sums produced no lower count.
DID NOT WORK None of the sampled recomputation schedules lowered the 13 physical high reads. They change the lifetimes of the source input values retained until each new product.
NEXT LEVER Cross the boundary by changing the arithmetic representation of two outputs together, allowing shared recomputation or a nonclassical cancellation. The R25≥11 conjecture remains open.

Attempt 0115, harness decision REJECT_NO_GAIN, report attempts/attempt_0115_lb_cheap_eviction_first_final_output/REPORT.md
RESULT All 23 cost-443 rows survive the four-cell residency automaton. The imported Lean proposal checks at lower bound 443.
DID NOT WORK The initial CP-SAT unrolling returned UNKNOWN on rows 1 and 2 after four seconds each. Explicit reachable paths settle all 23 rows, including the Q4=0 row, so zero exclusions follow.
NEXT LEVER Bound the number of new output pivots an unchanged subset of transient cheap quadratics can supply between overwrites. The surviving paths currently reuse one transient cell for all final writes.

Attempt 0112, harness decision REJECT_UNCHANGED, report attempts/attempt_0112_lb_cheap_eviction_high_read_counterexample/REPORT.md
RESULT The best canonically verified program uses 13 reads above address 25, all instruction sources. It has zero expensive exit reads and total Sutro cost 1038. This probe leaves the proposed universal R25≥11 open.
DID NOT WORK Whole-interval allocation reached 20 on the current 665 witness, 14 on the historical 667 witness and 13 on a three-inner-index prefix / one-inner-index suffix order. Annealing and the segment relaxation did not improve 13. The auxiliary witness is evaluated for R25 only and remains in work.
NEXT LEVER The 13-read witness charges ten source reads of original inputs and three quadrant partial sums. Test late recomputation of those three partial sums while preserving the ten initial-input reads; audit the resulting program and all its exit reads.
