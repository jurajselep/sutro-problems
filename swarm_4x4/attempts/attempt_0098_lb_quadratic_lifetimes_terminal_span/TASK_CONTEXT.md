# Attempt 0098 — Lane `lb_quadratic_lifetimes` (`terminal_span`)

- **Created:** 2026-11-27T23:14:34Z
- **Base snapshot:** snap_0089_adeae94f_55cbaa4b
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0098_lb_quadratic_lifetimes_terminal_span`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0098_lb_quadratic_lifetimes_terminal_span/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0098_lb_quadratic_lifetimes_terminal_span/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0098_lb_quadratic_lifetimes_terminal_span/work`

## Assigned Single-Lever Task
Model information flow from prefix quadratic producers to independent suffix outputs. Seek a cut or vertex-disjoint path bound that exceeds the cheap-cell capacity. A certificate must allow copy and recomputation in the original program.

## Selected approach
Disjoint producer-to-output paths (`dependency_paths`)

Selection reason — Attempt 85 used quotient_output_span and ended REJECT_NO_GAIN. Switch to dependency_paths, tried 0 times at lb_score 439 and 0 times across decided experiments.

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
2026-11-27T22:54:12Z | attempt=0077 | lane=lb_quadratic_lifetimes | slug=terminal_span | ctrl=438 | cand=437 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Valid 56-essential-product traces realize both low-read branches. One rank-ten quadratic value crosses both the seventh permanent write and the last cheap multi
2026-11-27T23:14:33Z | attempt=0085 | lane=lb_quadratic_lifetimes | slug=terminal_span | ctrl=439 | cand=438 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean proves that the dimension of the target output span modulo exact suffix products and free cut values lower-bounds expensive suffix quadratic instruction re
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [439, 665]. Latest KEEP was attempt 89 in lb_minimizers at frozen snapshot snap_0089_adeae94f_55cbaa4b.
Read the accepted contribution in attempts/attempt_0089_lb_minimizers_replay_joint_dependencies/REPORT.md.
Use 98 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0085, harness decision REJECT_NO_GAIN, report attempts/attempt_0085_lb_quadratic_lifetimes_terminal_span/REPORT.md
RESULT Lean proves that the dimension of the target output span modulo exact suffix products and free cut values lower-bounds expensive suffix quadratic instruction reads. The terminal cut restricts 13 of 14 cost-438 count rows, and all 14 survive. The unconditional bound remains 438.
DID NOT WORK Counting finalized exits as paid cut values overcharges the traces. Accounting for exits gives peak exact paid ranks 0, 1, and 1 on the three witnesses. Thirteen rows have e4+q4=13 and need at least one above-four source in each of the last three essential products. Their m4 budgets are at least 9, so work/terminal_projection.py retains all 14 rows.
NEXT LEVER At the last essential multiplication with a cheap destination, use exact suffix characters to distinguish a paid crossing value from a readback of a newly born expensive product.

Attempt 0077, harness decision REJECT_NO_GAIN, report attempts/attempt_0077_lb_quadratic_lifetimes_terminal_span/REPORT.md
RESULT Valid 56-essential-product traces realize both low-read branches. One rank-ten quadratic value crosses both the seventh permanent write and the last cheap multiplication, then pays the sole quadratic read above four. A separate trace has three cheap exits and zero such reads. The lower bound remains 437.
DID NOT WORK A second read confined to four cheap exits leaves 13 cost-437 assignments. The first four-exit witness parks the carry at 202, after the seventh permanent write at 109. Deferring an exclusive product in a different tile resolves that chronology at fixed P=56.
NEXT LEVER Test whether product sharing forced by P=36 creates two exact-live expensive non-exiting values at a common cut, using the prefix-image budget to constrain the carry and retained cheap forms.

Attempt 0068, harness decision REJECT_NO_GAIN, report attempts/attempt_0068_lb_quadratic_lifetimes_terminal_span/REPORT.md
RESULT The singleton seventh-write cut reduces the cost-436 projection from 14 rows to 12 and removes 8 of 43 explicit assignments. Lean proves that four cheap exits and at most one above-four quadratic read force that read after the last cheap multiplication, with image dimension at least six. The universal bound remains 436.
DID NOT WORK A blanket second above-four quadratic read is refuted by the new four-cheap-exit witness. Even forcing a second read only when all four exits are cheap would retain 13 explicit cost-436 assignments with three cheap exits and zero expensive quadratic reads. The shared scan alone retained 1712 rows at 436 under Q4≥2 because its projection omits the accepted paired-cover constraint.
NEXT LEVER Use the exact-product budget to bound the image of the carry and the three retained cheap forms at the last cheap multiplication in the P=36 branch.
