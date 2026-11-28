# Attempt 0507 — Lane `ub_native_verification` (`compound_moves`)

- **Created:** 2026-11-28T13:59:00Z
- **Base snapshot:** snap_0196_adeae94f_479ce782
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0507_ub_native_verification_compound_moves`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0507_ub_native_verification_compound_moves/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0507_ub_native_verification_compound_moves/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0507_ub_native_verification_compound_moves/work`

## Assigned Single-Lever Task
Search the frozen upper-bound witness with a fresh single-core compound-move trajectory.

## Shared Memory Files to Read First
1. `/home/mnau/Projects/sutro-problems/swarm_4x4/CONTRACT.md`
2. `/home/mnau/Projects/sutro-problems/swarm_4x4/BRIEF.md`
3. `/home/mnau/Projects/sutro-problems/swarm_4x4/GAPS.md`
4. `/home/mnau/Projects/sutro-problems/swarm_4x4/BETS.md`
5. `/home/mnau/Projects/sutro-problems/swarm_4x4/DEAD_ENDS.md`
6. `/home/mnau/Projects/sutro-problems/swarm_4x4/PRIOR_ART.md`

## Last 50 Attempts in Lane `ub_native_verification`
```text
2026-11-28T08:12:00Z | attempt=0361 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T08:41:15Z | attempt=0370 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T08:41:15Z | attempt=0371 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T08:41:15Z | attempt=0372 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T08:41:15Z | attempt=0373 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T08:42:00Z | attempt=0374 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T09:14:39Z | attempt=0383 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T09:14:39Z | attempt=0384 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T09:14:39Z | attempt=0385 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T09:14:39Z | attempt=0386 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T09:17:00Z | attempt=0387 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T09:48:32Z | attempt=0396 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T09:48:32Z | attempt=0397 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T09:48:32Z | attempt=0398 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T09:48:33Z | attempt=0399 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T09:50:00Z | attempt=0400 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T10:13:50Z | attempt=0409 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T10:13:50Z | attempt=0410 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T10:14:00Z | attempt=0411 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T10:43:12Z | attempt=0420 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T10:43:12Z | attempt=0421 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T10:43:12Z | attempt=0422 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T10:44:00Z | attempt=0423 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T11:12:35Z | attempt=0432 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T11:12:35Z | attempt=0433 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T11:12:35Z | attempt=0434 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T11:14:00Z | attempt=0435 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T11:41:53Z | attempt=0444 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T11:41:53Z | attempt=0445 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T11:41:53Z | attempt=0446 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T11:43:00Z | attempt=0447 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T12:16:30Z | attempt=0456 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T12:16:30Z | attempt=0457 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T12:16:30Z | attempt=0458 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T12:16:30Z | attempt=0459 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T12:17:00Z | attempt=0460 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T12:47:48Z | attempt=0469 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T12:47:48Z | attempt=0470 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T12:47:48Z | attempt=0471 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T12:47:48Z | attempt=0472 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T12:57:18Z | attempt=0473 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T13:17:51Z | attempt=0482 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T13:17:51Z | attempt=0483 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T13:17:51Z | attempt=0484 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T13:18:00Z | attempt=0485 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T13:48:01Z | attempt=0494 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T13:48:01Z | attempt=0495 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T13:48:02Z | attempt=0496 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T13:48:02Z | attempt=0497 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T13:53:00Z | attempt=0498 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [448, 665]. Latest KEEP was attempt 196 in lb_minimizers at frozen snapshot snap_0196_adeae94f_479ce782.
Read the accepted contribution in attempts/attempt_0196_lb_minimizers_parallel_character_replay/REPORT.md.
Use 507 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0498, harness decision REJECT_UNCHANGED, report attempts/attempt_0498_ub_native_verification_compound_moves/REPORT.md
RESULT Frozen program cost 665. Best emitted program cost 665.
DID NOT WORK Only this trajectory and mode were tested. Candidate score after selection is 665.
NEXT LEVER Vary the trajectory or change the arithmetic order and overlapping replica placement.

Attempt 0497, harness decision REJECT_UNCHANGED, report attempts/attempt_0497_ub_native_verification_compound_moves/REPORT.md
RESULT Frozen program cost 665. Best emitted program cost 665.
DID NOT WORK Only this trajectory and mode were tested. Candidate score after selection is 665.
NEXT LEVER Vary the trajectory or change the arithmetic order and overlapping replica placement.

Attempt 0496, harness decision REJECT_UNCHANGED, report attempts/attempt_0496_ub_native_verification_compound_moves/REPORT.md
RESULT Frozen program cost 665. Best emitted program cost 665.
DID NOT WORK Only this trajectory and mode were tested. Candidate score after selection is 665.
NEXT LEVER Vary the trajectory or change the arithmetic order and overlapping replica placement.
