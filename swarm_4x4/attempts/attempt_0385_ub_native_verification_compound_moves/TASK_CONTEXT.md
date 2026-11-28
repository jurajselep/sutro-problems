# Attempt 0385 — Lane `ub_native_verification` (`compound_moves`)

- **Created:** 2026-11-28T09:02:00Z
- **Base snapshot:** snap_0196_adeae94f_479ce782
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0385_ub_native_verification_compound_moves`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0385_ub_native_verification_compound_moves/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0385_ub_native_verification_compound_moves/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0385_ub_native_verification_compound_moves/work`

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
2026-11-28T03:27:12Z | attempt=0245 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T03:27:12Z | attempt=0246 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T03:27:13Z | attempt=0247 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T03:28:00Z | attempt=0248 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T03:56:19Z | attempt=0257 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T03:56:19Z | attempt=0258 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T03:56:19Z | attempt=0259 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T03:58:00Z | attempt=0260 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T04:26:28Z | attempt=0269 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T04:26:28Z | attempt=0270 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T04:26:28Z | attempt=0271 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T04:27:00Z | attempt=0272 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T04:53:00Z | attempt=0281 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T04:53:00Z | attempt=0282 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T04:53:00Z | attempt=0283 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T05:02:18Z | attempt=0284 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T05:22:36Z | attempt=0293 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T05:22:36Z | attempt=0294 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T05:22:36Z | attempt=0295 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T05:24:00Z | attempt=0296 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T05:52:35Z | attempt=0305 | lane=ub_native_verification | slug=compound_moves | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [448, 665]. Latest KEEP was attempt 196 in lb_minimizers at frozen snapshot snap_0196_adeae94f_479ce782.
Read the accepted contribution in attempts/attempt_0196_lb_minimizers_parallel_character_replay/REPORT.md.
Use 385 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0374, harness decision REJECT_UNCHANGED, report attempts/attempt_0374_ub_native_verification_compound_moves/REPORT.md
RESULT Frozen program cost 665. Best emitted program cost 665.
DID NOT WORK Only this trajectory and mode were tested. Candidate score after selection is 665.
NEXT LEVER Vary the trajectory or change the arithmetic order and overlapping replica placement.

Attempt 0373, harness decision REJECT_UNCHANGED, report attempts/attempt_0373_ub_native_verification_compound_moves/REPORT.md
RESULT Frozen program cost 665. Best emitted program cost 665.
DID NOT WORK Only this trajectory and mode were tested. Candidate score after selection is 665.
NEXT LEVER Vary the trajectory or change the arithmetic order and overlapping replica placement.

Attempt 0372, harness decision REJECT_UNCHANGED, report attempts/attempt_0372_ub_native_verification_compound_moves/REPORT.md
RESULT Frozen program cost 665. Best emitted program cost 665.
DID NOT WORK Only this trajectory and mode were tested. Candidate score after selection is 665.
NEXT LEVER Vary the trajectory or change the arithmetic order and overlapping replica placement.
