# Attempt 0646 — Lane `ub_native_verification` (`compound_moves`)

- **Created:** 2026-11-28T18:48:00Z
- **Base snapshot:** snap_0607_69f8b429_475e3c7b
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0646_ub_native_verification_compound_moves`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0646_ub_native_verification_compound_moves/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0646_ub_native_verification_compound_moves/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0646_ub_native_verification_compound_moves/work`

## Assigned Single-Lever Task
Search a verified schedule at the frozen upper bound with a fresh single-core compound-move trajectory.

## Shared Memory Files to Read First
1. `/home/mnau/Projects/sutro-problems/swarm_4x4/CONTRACT.md`
2. `/home/mnau/Projects/sutro-problems/swarm_4x4/BRIEF.md`
3. `/home/mnau/Projects/sutro-problems/swarm_4x4/GAPS.md`
4. `/home/mnau/Projects/sutro-problems/swarm_4x4/BETS.md`
5. `/home/mnau/Projects/sutro-problems/swarm_4x4/DEAD_ENDS.md`
6. `/home/mnau/Projects/sutro-problems/swarm_4x4/PRIOR_ART.md`

## Last 50 Attempts in Lane `ub_native_verification`
```text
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
2026-11-28T14:20:51Z | attempt=0507 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T14:20:51Z | attempt=0508 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T14:20:51Z | attempt=0509 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T14:20:51Z | attempt=0510 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T14:24:00Z | attempt=0511 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T14:52:40Z | attempt=0520 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T14:52:41Z | attempt=0521 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T14:52:41Z | attempt=0522 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T14:52:41Z | attempt=0523 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T14:56:00Z | attempt=0524 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T15:19:32Z | attempt=0533 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T15:19:32Z | attempt=0534 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T15:19:32Z | attempt=0535 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T15:23:00Z | attempt=0536 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T15:54:38Z | attempt=0547 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T15:54:38Z | attempt=0549 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T15:54:38Z | attempt=0551 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T15:54:39Z | attempt=0554 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T15:55:00Z | attempt=0556 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T16:21:51Z | attempt=0566 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T16:21:51Z | attempt=0568 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T16:21:52Z | attempt=0569 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T16:25:00Z | attempt=0571 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T17:11:30Z | attempt=0581 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T17:14:39Z | attempt=0583 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T17:14:39Z | attempt=0585 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T17:18:06Z | attempt=0586 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T17:18:06Z | attempt=0588 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T17:21:04Z | attempt=0589 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T17:21:05Z | attempt=0591 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T17:24:47Z | attempt=0592 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T17:59:30Z | attempt=0603 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T18:05:52Z | attempt=0605 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T18:07:26Z | attempt=0607 | lane=ub_native_verification | slug=compound_moves | ctrl=665 | cand=664 | eval=v1.0.0 | decision=KEEP | snapshot=snap_0607_69f8b429_475e3c7b | bounds=[449, 664] | note=Frozen program cost 665. Best emitted program cost 664.
2026-11-28T18:13:34Z | attempt=0608 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to snap_0196_adeae94f_479ce782. Scoring skipped.
2026-11-28T18:13:34Z | attempt=0610 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to snap_0196_adeae94f_479ce782. Scoring skipped.
2026-11-28T18:19:54Z | attempt=0612 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to snap_0602_adeae94f_475e3c7b. Scoring skipped.
2026-11-28T18:25:46Z | attempt=0614 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to snap_0602_adeae94f_475e3c7b. Scoring skipped.
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [449, 664]. Latest KEEP was attempt 607 in ub_native_verification at frozen snapshot snap_0607_69f8b429_475e3c7b.
Read the accepted contribution in attempts/attempt_0607_ub_native_verification_compound_moves/REPORT.md.
Use 646 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.
Report unique candidate screens per elapsed second, full checks and elapsed time separately. Identify repeated trajectory steps, cache hits and setup costs when measured.
Prioritize construction families that change the complete program. A fast neighborhood search can optimize their physical layouts. Check finalists with the canonical symbolic scorer.

Attempt 0614, harness decision REJECT_UNCHANGED, report attempts/attempt_0614_ub_native_verification_compound_moves/REPORT.md
RESULT Frozen program cost 665. Best emitted program cost 665.
DID NOT WORK Only this trajectory and mode were tested. Candidate score after selection is 665.
NEXT LEVER Vary the trajectory or change the arithmetic order and overlapping replica placement.

Attempt 0612, harness decision REJECT_UNCHANGED, report attempts/attempt_0612_ub_native_verification_compound_moves/REPORT.md
RESULT Frozen program cost 665. Best emitted program cost 665.
DID NOT WORK Only this trajectory and mode were tested. Candidate score after selection is 665.
NEXT LEVER Vary the trajectory or change the arithmetic order and overlapping replica placement.

Attempt 0610, harness decision REJECT_UNCHANGED, report attempts/attempt_0610_ub_native_verification_compound_moves/REPORT.md
RESULT Frozen program cost 665. Best emitted program cost 665.
DID NOT WORK Only this trajectory and mode were tested. Candidate score after selection is 665.
NEXT LEVER Vary the trajectory or change the arithmetic order and overlapping replica placement.
