# Attempt 0120 — Lane `lb_quadratic_lifetimes` (`terminal_span`)

- **Created:** 2026-11-27T23:53:12Z
- **Base snapshot:** snap_0100_adeae94f_cd402534
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0120_lb_quadratic_lifetimes_terminal_span`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0120_lb_quadratic_lifetimes_terminal_span/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0120_lb_quadratic_lifetimes_terminal_span/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0120_lb_quadratic_lifetimes_terminal_span/work`

## Assigned Single-Lever Task
Group unfinished outputs at a finalization cut by the rank of their residual bilinear forms. Bound the minimum cheap and expensive quadratic operand reads needed to complete that residual map.

## Selected approach
Rank of unfinished outputs (`partial_rank`)

Selection reason — Attempt 104 used recompute_charge and ended REJECT_NO_GAIN. Switch to partial_rank, tried 0 times at lb_score 443 and 0 times across decided experiments.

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
2026-11-27T23:37:07Z | attempt=0100 | lane=lb_quadratic_lifetimes | slug=suffix_rank_separator | ctrl=441 | cand=443 | eval=v1.0.0 | decision=KEEP | snapshot=snap_0100_adeae94f_cd402534 | bounds=[443, 665] | note=A clean source build of the locked CheckGate gives LB 443 and UB 665 with the three standard axioms. Independent harness comparison requested.
2026-11-27T23:48:52Z | attempt=0104 | lane=lb_quadratic_lifetimes | slug=terminal_span | ctrl=443 | cand=442 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The retention and recomputation branches each require ten reads above address 25 and exclude all 41 cost-440 Hall rows. The candidate targets an unconditional l
2026-11-27T23:53:12Z | attempt=0111 | lane=lb_quadratic_lifetimes | slug=multi_cut_annihilator | ctrl=443 | cand=443 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Twelve symbolically checked programs yielded 332 critical cuts and 534 pairs of width at least 35. The unconditional candidate lower bound stays at 443. The bes
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [443, 665]. Latest KEEP was attempt 100 in lb_quadratic_lifetimes at frozen snapshot snap_0100_adeae94f_cd402534.
Read the accepted contribution in attempts/attempt_0100_lb_quadratic_lifetimes_suffix_rank_separator/REPORT.md.
Use 120 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0111, harness decision REJECT_NO_GAIN, report attempts/attempt_0111_lb_quadratic_lifetimes_multi_cut_annihilator/REPORT.md
RESULT Twelve symbolically checked programs yielded 332 critical cuts and 534 pairs of width at least 35. The unconditional candidate lower bound stays at 443. The best measured prefix-plus-suffix floor ranges from 13 to 121 high reads across the suite, including 19 on the score-665 witness (actual R25=20).
DID NOT WORK Width 35 at each of two cuts does not by itself force a high read between them. The valid 667 witness has width 35 at gates 20,23,41,45 and no high reads before gate 45, although later cuts do have intervening high reads.
NEXT LEVER A hypothetical R25=10 trace must keep the early annihilator on one common row or column direction while the pre-head operand rank is at least 30. Test compatibility of that restriction with the repeated-operand constraints for 35–40 essential products.

Attempt 0104, harness decision REJECT_NO_GAIN, report attempts/attempt_0104_lb_quadratic_lifetimes_terminal_span/REPORT.md
RESULT The retention and recomputation branches each require ten reads above address 25 and exclude all 41 cost-440 Hall rows. The candidate targets an unconditional lower bound of 442.
DID NOT WORK The first Lean elaboration needed explicit finite-list and zero-projection lemmas. Cached and clean builds are in progress.
NEXT LEVER At the same cut, test whether any earlier expensive read is disjoint from the ten first uses.

Attempt 0100, harness decision KEEP, report attempts/attempt_0100_lb_quadratic_lifetimes_suffix_rank_separator/REPORT.md
RESULT A clean source build of the locked CheckGate gives LB 443 and UB 665 with the three standard axioms. Independent harness comparison requested.
DID NOT WORK Attempt 98's standalone source omitted an imported proof needed only by its earlier quotient argument. We retained the generic port replay used here and rebuilt the complete package. The accepted 665 schedule has a rank-loss boundary with exactly 35 live values, so a blanket 36-value claim at that cut fails.
NEXT LEVER For a cost-443 equality trace, bound the contractions supplied by the untouched high-address inputs. A 665 schedule attains 35 live cells but still uses many other expensive reads. Investigate whether the equality trace must spend one high read before that cut or repeat one afterward.
