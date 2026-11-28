# Attempt 0136 — Lane `lb_quadratic_lifetimes` (`terminal_span`)

- **Created:** 2026-11-28T00:11:38Z
- **Base snapshot:** snap_0100_adeae94f_cd402534
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0136_lb_quadratic_lifetimes_terminal_span`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0136_lb_quadratic_lifetimes_terminal_span/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0136_lb_quadratic_lifetimes_terminal_span/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0136_lb_quadratic_lifetimes_terminal_span/work`

## Assigned Single-Lever Task
At an instruction cut, quotient the target output span by quadratics that can still be produced from the suffix operands. Bound the prefix quadratic information that must survive the cut and test whether it forces an expensive read.

## Selected approach
Quadratic output quotient (`quotient_output_span`)

Selection reason — Attempt 120 used partial_rank and ended REJECT_NO_GAIN. Switch to quotient_output_span, tried 0 times at lb_score 443 and 1 times across decided experiments.

Previous experiment using this method. Change the mathematical case, lemma, or search neighborhood; identify the difference in your report.
#85 Quadratic output quotient (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0085_lb_quadratic_lifetimes_terminal_span/REPORT.md
RESULT Lean proves that the dimension of the target output span modulo exact suffix products and free cut values lower-bounds expensive suffix quadratic instruction reads. The terminal cut restricts 13 of 14 cost-438 count rows, and all 14 survive. The unconditional bound remains 438.
DID NOT WORK Counting finalized exits as paid cut values overcharges the traces. Accounting for exits gives peak exact paid ranks 0, 1, and 1 on the three witnesses. Thirteen rows have e4+q4=13 and need at least one above-four source in each of the last three essential products. Their m4 budgets are at least 9, so work/terminal_projection.py retains all 14 rows
NEXT LEVER At the last essential multiplication with a cheap destination, use exact suffix characters to distinguish a paid crossing value from a readback of a newly born expensive product.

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
2026-11-27T23:56:12Z | attempt=0113 | lane=lb_quadratic_lifetimes | slug=high_original_contractions | ctrl=443 | cand=443 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The candidate preserves unconditional LB 443 and proves a source-identity restriction at a rank-loss cut. Every high original still unread through the critical 
2026-11-28T00:09:23Z | attempt=0120 | lane=lb_quadratic_lifetimes | slug=terminal_span | ctrl=443 | cand=443 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The seventh final write of the score-665 witness leaves nine rank-six residuals. They need 18 expensive boundary reads in the exact support relaxation versus ni
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [443, 665]. Latest KEEP was attempt 100 in lb_quadratic_lifetimes at frozen snapshot snap_0100_adeae94f_cd402534.
Read the accepted contribution in attempts/attempt_0100_lb_quadratic_lifetimes_suffix_rank_separator/REPORT.md.
Use 136 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0120, harness decision REJECT_NO_GAIN, report attempts/attempt_0120_lb_quadratic_lifetimes_terminal_span/REPORT.md
RESULT The seventh final write of the score-665 witness leaves nine rank-six residuals. They need 18 expensive boundary reads in the exact support relaxation versus nine by quotient dimension, even with all suffix products free. Charging fresh products by destination yields simultaneous floors of eight cheap and nineteen expensive suffix quadratic reads at threshold four. The unconditional lower bound stays 443.
DID NOT WORK The two tier minima can be incompatible. In 48 cut-threshold pairs the exact total support exceeded their sum, by up to four for the full suffix. A rank-eight singleton at the fifteenth final write needs one expensive boundary read on the 665 witness and three on the 667 witness. The rank class alone thus loses source information. Seventh-write controls still admit zero or one expensive quadratic read.
NEXT LEVER Test whether the cost-443 equality trace can realize its residual support at consecutive finalization cuts after reserving finalized cheap output cells.

Attempt 0113, harness decision REJECT_NO_GAIN, report attempts/attempt_0113_lb_quadratic_lifetimes_high_original_contractions/REPORT.md
RESULT The independent evaluator returned control 443, candidate 443 (REJECT_NO_GAIN). The candidate proves a source-identity restriction at a rank-loss cut. Every high original still unread through the critical head has zero contracted output coordinate for every functional annihilating all later nonzero product operands.
DID NOT WORK For seven high originals, 551392 of 3365856 placements admit some dimension-three product-only flag, and 441760 admit the stronger pure-read flag. At dimension four 22880 and 6240 survive. All tested high-set sizes have feasible placements.
NEXT LEVER Track the row/column families at consecutive critical heads with a budget for early high reads, and test compatibility of each surviving high placement with all heads simultaneously.

Attempt 0111, harness decision REJECT_NO_GAIN, report attempts/attempt_0111_lb_quadratic_lifetimes_multi_cut_annihilator/REPORT.md
RESULT Twelve symbolically checked programs yielded 332 critical cuts and 534 pairs of width at least 35. The independent evaluator returned control 443, candidate 443 (REJECT_NO_GAIN). The best measured prefix-plus-suffix floor ranges from 13 to 121 high reads across the suite, including 19 on the score-665 witness (actual R25=20).
DID NOT WORK Width 35 at each of two cuts does not by itself force a high read between them. The valid 667 witness has width 35 at gates 20,23,41,45 and no high reads before gate 45, although later cuts do have intervening high reads.
NEXT LEVER A hypothetical R25=10 trace must keep the early annihilator on one common row or column direction while the pre-head operand rank is at least 30. Test compatibility of that restriction with the repeated-operand constraints for 35–40 essential products.
