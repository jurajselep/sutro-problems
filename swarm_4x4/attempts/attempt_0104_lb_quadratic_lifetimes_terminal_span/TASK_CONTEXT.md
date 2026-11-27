# Attempt 0104 — Lane `lb_quadratic_lifetimes` (`terminal_span`)

- **Created:** 2026-11-27T23:30:22Z
- **Base snapshot:** snap_0090_adeae94f_df67752e
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0104_lb_quadratic_lifetimes_terminal_span`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0104_lb_quadratic_lifetimes_terminal_span/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0104_lb_quadratic_lifetimes_terminal_span/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0104_lb_quadratic_lifetimes_terminal_span/work`

## Assigned Single-Lever Task
For one discarded quadratic component that appears in a later output, partition traces into retention and recomputation cases. Charge an actual later read or new producing operation and test both branches on the same minimum rows.

## Selected approach
Recomputation or retention (`recompute_charge`)

Selection reason — Attempt 98 used dependency_paths and ended REJECT_GATE. Switch to recompute_charge, tried 0 times at lb_score 440 and 0 times across decided experiments.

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
2026-11-27T23:30:22Z | attempt=0098 | lane=lb_quadratic_lifetimes | slug=terminal_span | decision=REJECT_GATE | reason=roj/.lake/build/lib/lean/Matmul4x4/Proofs/DependencyPaths.ilean -c /tmp/sutro_gate_2_87o5f_/lean_eval__fktwpqu/lean_proj/.lake/build/ir/Matmul4x4/Proofs/DependencyPaths.c --setup /tmp/sutro_gate_2_87o5f_/lean_eval__fktwpqu/lean_proj/.lake/build/ir/Matmul4x4/Proofs/DependencyPaths.setup.json --json error: Matmul4x4/Proofs/DependencyPaths.lean:104:8: Unknown identifier `essMulWedgesExact_span_from_quads` Some required targets logged failures: - Matmul4x4.Proofs.DependencyPaths  error: build failed
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [440, 665]. Latest KEEP was attempt 90 in lb_minimizers at frozen snapshot snap_0090_adeae94f_df67752e.
Read the accepted contribution in attempts/attempt_0090_lb_minimizers_hall_joint_reserve/REPORT.md.
Use 104 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0098, harness decision REJECT_GATE, report attempts/attempt_0098_lb_quadratic_lifetimes_terminal_span/REPORT.md
RESULT The rank-loss cut gives a mathematical argument for R25 ≥ 10 and would exclude every cost-439 and cost-440 row. Lean checks the generic suffix replay and read charge. The universal candidate theorem remains 439 pending the critical-cut instantiation.
DID NOT WORK The initial quadrant-only SSA flow exceeds the sampled quotient-rank excess by one on terminal_early but does not exclude the count minima. The direct terminal birth reserve also does not establish a stronger scalar floor.
NEXT LEVER Instantiate certified_suffix_reads at the last full-rank suffix boundary using the annihilator of its post-critical operand span.

Attempt 0085, harness decision REJECT_NO_GAIN, report attempts/attempt_0085_lb_quadratic_lifetimes_terminal_span/REPORT.md
RESULT Lean proves that the dimension of the target output span modulo exact suffix products and free cut values lower-bounds expensive suffix quadratic instruction reads. The terminal cut restricts 13 of 14 cost-438 count rows, and all 14 survive. The unconditional bound remains 438.
DID NOT WORK Counting finalized exits as paid cut values overcharges the traces. Accounting for exits gives peak exact paid ranks 0, 1, and 1 on the three witnesses. Thirteen rows have e4+q4=13 and need at least one above-four source in each of the last three essential products. Their m4 budgets are at least 9, so work/terminal_projection.py retains all 14 rows.
NEXT LEVER At the last essential multiplication with a cheap destination, use exact suffix characters to distinguish a paid crossing value from a readback of a newly born expensive product.

Attempt 0077, harness decision REJECT_NO_GAIN, report attempts/attempt_0077_lb_quadratic_lifetimes_terminal_span/REPORT.md
RESULT Valid 56-essential-product traces realize both low-read branches. One rank-ten quadratic value crosses both the seventh permanent write and the last cheap multiplication, then pays the sole quadratic read above four. A separate trace has three cheap exits and zero such reads. The lower bound remains 437.
DID NOT WORK A second read confined to four cheap exits leaves 13 cost-437 assignments. The first four-exit witness parks the carry at 202, after the seventh permanent write at 109. Deferring an exclusive product in a different tile resolves that chronology at fixed P=56.
NEXT LEVER Test whether product sharing forced by P=36 creates two exact-live expensive non-exiting values at a common cut, using the prefix-image budget to constrain the carry and retained cheap forms.
