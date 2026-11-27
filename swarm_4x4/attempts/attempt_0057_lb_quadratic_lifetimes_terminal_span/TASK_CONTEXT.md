# Attempt 0057 — Lane `lb_quadratic_lifetimes` (`terminal_span`)

- **Created:** 2026-11-27T22:06:55Z
- **Base snapshot:** snap_0051_ee3356cc_94a34d28
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0057_lb_quadratic_lifetimes_terminal_span`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0057_lb_quadratic_lifetimes_terminal_span/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0057_lb_quadratic_lifetimes_terminal_span/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0057_lb_quadratic_lifetimes_terminal_span/work`

## Assigned Single-Lever Task
Starting from the accepted exact-product liveness theorem, track an additional quadratic read above four across a cut or explain a schedule that defeats it. Measure the effect with the cached finite scan before a Lean proof.

## Shared Memory Files to Read First
1. `/home/mnau/Projects/sutro-problems/swarm_4x4/CONTRACT.md`
2. `/home/mnau/Projects/sutro-problems/swarm_4x4/BRIEF.md`
3. `/home/mnau/Projects/sutro-problems/swarm_4x4/GAPS.md`
4. `/home/mnau/Projects/sutro-problems/swarm_4x4/BETS.md`
5. `/home/mnau/Projects/sutro-problems/swarm_4x4/DEAD_ENDS.md`
6. `/home/mnau/Projects/sutro-problems/swarm_4x4/PRIOR_ART.md`

## Last 50 Attempts in Lane `lb_quadratic_lifetimes`
```text
2026-11-27T19:56:13Z | attempt=0033 | lane=lb_quadratic_lifetimes | slug=terminal_span | ctrl=425 | cand=428 | eval=v1.0.0 | decision=KEEP | snapshot=snap_0033_7bf91daf_b08b7caa | bounds=[428, 667] | note=Lean proves the unconditional lower bound 428, up from 425. The locked gate reported LB 428, UB 667, gap 239, axioms_ok true.
2026-11-27T20:25:15Z | attempt=0046 | lane=lb_quadratic_lifetimes | slug=terminal_span | ctrl=431 | cand=430 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Unconditional lower bound 430. The Lean candidate proves 430 plus the number of quadratic copy reads above address one, hence at least 431 in the above-four cop
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [433, 666]. Latest KEEP was attempt 51 in lb_copy_charge at frozen snapshot snap_0051_ee3356cc_94a34d28.
Read the accepted contribution in attempts/attempt_0051_lb_copy_charge_clean_directions/REPORT.md.
Use 57 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Start with the most recent actionable NEXT LEVER below that is still open at this snapshot. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0046, harness decision REJECT_NO_GAIN, report attempts/attempt_0046_lb_quadratic_lifetimes_terminal_span/REPORT.md
RESULT Unconditional lower bound 430. The Lean candidate proves 430 plus the number of quadratic copy reads above address one, hence at least 431 in the above-four copy branch. Three exact schedules defeat a blanket second above-four quadratic charge.
DID NOT WORK E4+Q4≥14 removes all seven rows at 430 but the schedules refute it. Q4≥1 retains all seven projected rows after actual Q4 is restored. The initial cached Lean overlay had stale dependencies, so verification uses a private clean project.
NEXT LEVER Test whether a non-copy suffix read can survive the exact live-product and low-rank budgets at the seventh permanent write when P is 38 or 39.

Attempt 0033, harness decision KEEP, report attempts/attempt_0033_lb_quadratic_lifetimes_terminal_span/REPORT.md
RESULT Lean proves the unconditional lower bound 428, up from 425. The locked gate reported LB 428, UB 667, gap 239, axioms_ok true.
DID NOT WORK List equality fails on work/cancelled_product.ir. The original scan selects an extra wedge whose value is cancelled by self-subtraction before contributing to an output.
NEXT LEVER Test whether exact quadratic live ranges across successive products force a stronger read bound above address four.
