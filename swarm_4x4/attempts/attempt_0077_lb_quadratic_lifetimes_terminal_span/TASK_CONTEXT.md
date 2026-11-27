# Attempt 0077 — Lane `lb_quadratic_lifetimes` (`terminal_span`)

- **Created:** 2026-11-27T22:41:48Z
- **Base snapshot:** snap_0070_adeae94f_684dbab9
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0077_lb_quadratic_lifetimes_terminal_span`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0077_lb_quadratic_lifetimes_terminal_span/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0077_lb_quadratic_lifetimes_terminal_span/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0077_lb_quadratic_lifetimes_terminal_span/work`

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
2026-11-27T22:23:15Z | attempt=0057 | lane=lb_quadratic_lifetimes | slug=terminal_span | ctrl=436 | cand=433 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The sharper seventh-write cut reduces the cost-433 finite projection from 29 rows to 16. A 62-essential-product hybrid defeats a blanket second quadratic charge
2026-11-27T22:40:01Z | attempt=0068 | lane=lb_quadratic_lifetimes | slug=terminal_span | ctrl=437 | cand=436 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The singleton seventh-write cut reduces the cost-436 projection from 14 rows to 12 and removes 8 of 43 explicit assignments. Lean proves that four cheap exits a
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [437, 665]. Latest KEEP was attempt 70 in lb_minimizers at frozen snapshot snap_0070_adeae94f_684dbab9.
Read the accepted contribution in attempts/attempt_0070_lb_minimizers_extremal_counts/REPORT.md.
Use 77 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Start with the most recent actionable NEXT LEVER below that is still open at this snapshot. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0068, harness decision REJECT_NO_GAIN, report attempts/attempt_0068_lb_quadratic_lifetimes_terminal_span/REPORT.md
RESULT The singleton seventh-write cut reduces the cost-436 projection from 14 rows to 12 and removes 8 of 43 explicit assignments. Lean proves that four cheap exits and at most one above-four quadratic read force that read after the last cheap multiplication, with image dimension at least six. The universal bound remains 436.
DID NOT WORK A blanket second above-four quadratic read is refuted by the new four-cheap-exit witness. Even forcing a second read only when all four exits are cheap would retain 13 explicit cost-436 assignments with three cheap exits and zero expensive quadratic reads. The shared scan alone retained 1712 rows at 436 under Q4≥2 because its projection omits the accepted paired-cover constraint.
NEXT LEVER Use the exact-product budget to bound the image of the carry and the three retained cheap forms at the last cheap multiplication in the P=36 branch.

Attempt 0057, harness decision REJECT_NO_GAIN, report attempts/attempt_0057_lb_quadratic_lifetimes_terminal_span/REPORT.md
RESULT The sharper seventh-write cut reduces the cost-433 finite projection from 29 rows to 16. A 62-essential-product hybrid defeats a blanket second quadratic charge, and the universal bound remains 433.
DID NOT WORK A blanket Q4≥2 leaves eight rows and is refuted by the hybrid. Counting only suffix reads, without checking their origin or the sharp singleton coefficient, leaves all 29 rows at 433. Two rereads of the same carried pair cover none of the two-read rows. The initial lower-bound replay hit stale cached UntouchedRank and FourUse modules.
NEXT LEVER For the eight rows needing two distinct carries, use the exact-product low-rank potential at the cut to charge the births of both carried values.

Attempt 0046, harness decision REJECT_NO_GAIN, report attempts/attempt_0046_lb_quadratic_lifetimes_terminal_span/REPORT.md
RESULT Unconditional lower bound 430. The Lean candidate proves 430 plus the number of quadratic copy reads above address one, hence at least 431 in the above-four copy branch. Three exact schedules defeat a blanket second above-four quadratic charge.
DID NOT WORK E4+Q4≥14 removes all seven rows at 430 but the schedules refute it. Q4≥1 retains all seven projected rows after actual Q4 is restored. The initial cached Lean overlay had stale dependencies, so verification uses a private clean project.
NEXT LEVER Test whether a non-copy suffix read can survive the exact live-product and low-rank budgets at the seventh permanent write when P is 38 or 39.
