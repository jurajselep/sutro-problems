# Attempt 0445 — Lane `ub_native_verification` (`compound_moves`)

- **Created:** 2026-11-28T11:28:00Z
- **Base snapshot:** snap_0196_adeae94f_479ce782
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0445_ub_native_verification_compound_moves`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0445_ub_native_verification_compound_moves/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0445_ub_native_verification_compound_moves/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0445_ub_native_verification_compound_moves/work`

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
2026-11-28T05:52:35Z | attempt=0306 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T05:52:35Z | attempt=0307 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T05:53:00Z | attempt=0308 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T06:25:32Z | attempt=0317 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T06:25:32Z | attempt=0318 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T06:25:32Z | attempt=0319 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T06:25:32Z | attempt=0320 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T06:28:00Z | attempt=0321 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T07:00:18Z | attempt=0330 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T07:00:18Z | attempt=0331 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T07:00:18Z | attempt=0332 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T07:00:18Z | attempt=0333 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T07:01:00Z | attempt=0334 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T07:31:14Z | attempt=0343 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T07:31:14Z | attempt=0344 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T07:31:14Z | attempt=0345 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T07:31:14Z | attempt=0346 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T07:36:00Z | attempt=0347 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T08:07:01Z | attempt=0356 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T08:07:01Z | attempt=0357 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T08:07:01Z | attempt=0358 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T08:07:01Z | attempt=0359 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T08:07:01Z | attempt=0360 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [448, 665]. Latest KEEP was attempt 196 in lb_minimizers at frozen snapshot snap_0196_adeae94f_479ce782.
Read the accepted contribution in attempts/attempt_0196_lb_minimizers_parallel_character_replay/REPORT.md.
Use 445 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0435, harness decision REJECT_UNCHANGED, report attempts/attempt_0435_ub_native_verification_compound_moves/REPORT.md
RESULT Frozen program cost 665. Best emitted program cost 665.
DID NOT WORK Only this trajectory and mode were tested. Candidate score after selection is 665.
NEXT LEVER Vary the trajectory or change the arithmetic order and overlapping replica placement.

Attempt 0434, harness decision REJECT_UNCHANGED, report attempts/attempt_0434_ub_native_verification_compound_moves/REPORT.md
RESULT Frozen program cost 665. Best emitted program cost 665.
DID NOT WORK Only this trajectory and mode were tested. Candidate score after selection is 665.
NEXT LEVER Vary the trajectory or change the arithmetic order and overlapping replica placement.

Attempt 0433, harness decision REJECT_UNCHANGED, report attempts/attempt_0433_ub_native_verification_compound_moves/REPORT.md
RESULT Frozen program cost 665. Best emitted program cost 665.
DID NOT WORK Only this trajectory and mode were tested. Candidate score after selection is 665.
NEXT LEVER Vary the trajectory or change the arithmetic order and overlapping replica placement.
