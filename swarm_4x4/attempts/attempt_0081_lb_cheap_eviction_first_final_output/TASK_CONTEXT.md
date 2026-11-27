# Attempt 0081 — Lane `lb_cheap_eviction` (`first_final_output`)

- **Created:** 2026-11-27T22:57:42Z
- **Base snapshot:** snap_0073_adeae94f_f19fb804
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0081_lb_cheap_eviction_first_final_output`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0081_lb_cheap_eviction_first_final_output/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0081_lb_cheap_eviction_first_final_output/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0081_lb_cheap_eviction_first_final_output/work`

## Assigned Single-Lever Task
At one common instruction boundary, count permanent outputs and still-needed operands in cells 1–4 and cells 5–9 separately. Derive a nested-capacity inequality and test it against the current minimum rows.

## Selected approach
Nested four- and nine-cell residency (`nested_residency`)

Selection reason — First registered approach for this lane. Attempt 72 has no registered method.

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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [438, 665]. Latest KEEP was attempt 73 in lb_operand_pairs at frozen snapshot snap_0073_adeae94f_f19fb804.
Read the accepted contribution in attempts/attempt_0073_lb_operand_pairs_four_cell_pairs/REPORT.md.
Use 81 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0072, harness decision REJECT_NO_GAIN, report attempts/attempt_0072_lb_cheap_eviction_first_final_output/REPORT.md
RESULT Lean raises the unconditional lower bound from 437 to 438. The cached locked gate reports [438, 665], gap 227, and axioms_ok=true.
DID NOT WORK Applying the source charge only at arrival budget 95 leaves 26 rows at 437. Strengthening just the disjunctive nine-cell inequality in those rows leaves all 35.
NEXT LEVER At cap 438, distinguish an unused nine-cell output slot from an above-nine quadratic import and track the import across the first permanent nine-cell output.

Attempt 0067, harness decision REJECT_NO_GAIN, report attempts/attempt_0067_lb_cheap_eviction_first_final_output/REPORT.md
RESULT Lean excludes eight of the 43 projected cost-436 rows and certifies five surviving four-cell tuples. The locked gate reports [436, 665] with axioms_ok=true.
DID NOT WORK The new constraints still admit 35 aggregate rows at 436, including nine with (N4,M4,Q4,E4) = (28,11,1,12). The unconditional lower bound remains 436.
NEXT LEVER Charge the residency of the unique imported quadratic from before the seventh permanent write until all twelve expensive outputs are permanent.

Attempt 0059, harness decision REJECT_NO_GAIN, report attempts/attempt_0059_lb_cheap_eviction_first_final_output/REPORT.md
RESULT Lean checks six possible four-cell count tuples at cost 433 and a new chronology-and-rank cut for their tight one-read cases. The local locked gate reports [433, 666].
DID NOT WORK The older cases frontend rejects the copy-charge flag. The joint relaxation still has cost-433 rows, including (28,8,2,12). The new rank and residency facts do not yet force another aggregate read.
NEXT LEVER Charge the high-rank import and the fully occupied cheap tier in the per-instruction quadratic potential to force an extra read.
