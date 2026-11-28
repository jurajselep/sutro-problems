# Attempt 0115 — Lane `lb_cheap_eviction` (`first_final_output`)

- **Created:** 2026-11-27T23:53:12Z
- **Base snapshot:** snap_0100_adeae94f_cd402534
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0115_lb_cheap_eviction_first_final_output`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0115_lb_cheap_eviction_first_final_output/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0115_lb_cheap_eviction_first_final_output/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0115_lb_cheap_eviction_first_final_output/work`

## Assigned Single-Lever Task
Build a small finite-state relaxation with transitions for final writes, operand reads and evictions. Preserve ordering and record which final-cell subsets are occupied. Test the minimum rows and prove that every concrete event maps to an allowed transition before using exclusions.

## Selected approach
Abstract residency automaton (`resident_automaton`)

Selection reason — Attempt 101 used reverse_overwrite and ended REJECT_UNCHANGED. Switch to resident_automaton, tried 0 times at lb_score 443 and 0 times across decided experiments.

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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [443, 665]. Latest KEEP was attempt 100 in lb_quadratic_lifetimes at frozen snapshot snap_0100_adeae94f_cd402534.
Read the accepted contribution in attempts/attempt_0100_lb_quadratic_lifetimes_suffix_rank_separator/REPORT.md.
Use 115 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0101, harness decision REJECT_UNCHANGED, report attempts/attempt_0101_lb_cheap_eviction_first_final_output/REPORT.md
RESULT A Lean-checked 4×4 witness refutes a general expensive read after the first cheap-input overwrite. It recovers the still-needed operand from cheap linear combinations. The certified lower bound stays 440.
DID NOT WORK The incumbent's first structural overwrite at threshold four reads its old version at step 29; its first downstream use at step 30 is cheap. All 41 cap-440 Hall rows have c=0 and N4=28, but the scalar projection gives no way to force a written nonmultiplication read after the overwrite, so no row is excluded.
NEXT LEVER For Q4=0 tight rows, show that a future cheap operand after an overwrite lies outside the span of the cheap residents plus unwritten expensive input vectors. This would force a written nonmultiplication read and contradict the saturated N4 budget.

Attempt 0092, harness decision REJECT_NO_GAIN, report attempts/attempt_0092_lb_cheap_eviction_first_final_output/REPORT.md
RESULT Lean checks the unconditional lower bound 440, up from 439. The two-cut inequality excludes all ten cost-439 projected rows and leaves ten at 440.
DID NOT WORK Fixed late cuts lose strength when the boundary instruction reads a quadratic above four. Using only cuts nine and ten leaves a 36-read Q4=2 case. Adding cut eight raises that floor to 39.
NEXT LEVER Refine the interval rank accounting by tracking the identities of carried quadratics in the ten surviving cost-440 rows.

Attempt 0081, harness decision REJECT_NO_GAIN, report attempts/attempt_0081_lb_cheap_eviction_first_final_output/REPORT.md
RESULT Lean checks a nested-capacity inequality at one instruction boundary. The occupancy model retains all 14 cost-438 rows and the checked lower bound remains 438.
DID NOT WORK Exact band occupancy and charging the middle-band reads against R_4-R_9 exclude zero rows. A conditional clean-projection and first-suffix-product argument would force Q4>=1 and excludes two rows in the model, leaving 12. The arithmetic equality split checks in Lean, while the operand-mask provenance and scratch implications remain unformalized.
NEXT LEVER Prove that a permanently finalized address never read in the suffix has zero coefficient in every suffix multiplication operand mask, then carry the tight-cut quadratic rank to the first suffix product.
