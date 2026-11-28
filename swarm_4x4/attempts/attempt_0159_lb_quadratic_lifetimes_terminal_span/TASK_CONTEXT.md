# Attempt 0159 — Lane `lb_quadratic_lifetimes` (`terminal_span`)

- **Created:** 2026-11-28T00:39:58Z
- **Base snapshot:** snap_0137_adeae94f_9def7e33
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0159_lb_quadratic_lifetimes_terminal_span`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0159_lb_quadratic_lifetimes_terminal_span/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0159_lb_quadratic_lifetimes_terminal_span/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0159_lb_quadratic_lifetimes_terminal_span/work`

## Assigned Single-Lever Task
Model information flow from prefix quadratic producers to independent suffix outputs. Seek a cut or vertex-disjoint path bound that exceeds the cheap-cell capacity. A certificate must allow copy and recomputation in the original program.

## Selected approach
Disjoint producer-to-output paths (`dependency_paths`)

Selection reason — Attempt 136 used quotient_output_span and ended REJECT_NO_GAIN. Switch to dependency_paths, tried 0 times at lb_score 444 and 1 times across decided experiments.

Previous experiment using this method. Change the mathematical case, lemma, or search neighborhood; identify the difference in your report.
#98 Disjoint producer-to-output paths (REJECT_GATE) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0098_lb_quadratic_lifetimes_terminal_span/REPORT.md
RESULT The rank-loss cut gives a mathematical argument for R25 ≥ 10 and would exclude every cost-439 and cost-440 row. Lean checks the generic suffix replay and read charge. The universal candidate theorem remains 439 pending the critical-cut instantiation.
DID NOT WORK The initial quadrant-only SSA flow exceeds the sampled quotient-rank excess by one on terminal_early but does not exclude the count minima. The direct terminal birth reserve also does not establish a stronger scalar floor.
NEXT LEVER Instantiate certified_suffix_reads at the last full-rank suffix boundary using the annihilator of its post-critical operand span.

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
2026-11-28T00:36:26Z | attempt=0136 | lane=lb_quadratic_lifetimes | slug=terminal_span | ctrl=444 | cand=443 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean proves that with at most ten reads above address 25 the last full-rank suffix begins with an in-place multiplication at a cheap address, whose live product
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [444, 665]. Latest KEEP was attempt 137 in lb_minimizers at frozen snapshot snap_0137_adeae94f_9def7e33.
Read the accepted contribution in attempts/attempt_0137_lb_minimizers_extremal_counts/REPORT.md.
Use 159 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0136, harness decision REJECT_NO_GAIN, report attempts/attempt_0136_lb_quadratic_lifetimes_terminal_span/REPORT.md
RESULT Lean proves that with at most ten reads above address 25 the last full-rank suffix begins with an in-place multiplication at a cheap address, whose live product contributes a nonzero contraction. The locked check remains LB 443, UB 665.
DID NOT WORK The same preceding-cut quotient dimensions three and four occur on the 667 and 1038 controls. The 667 first-drop cut after the head forces only nine above-25 instruction boundary reads with finalized exits granted free. Exact fixed-trace recoloring gives above-25 minima of 20, 14 and 13 on the 665, 667 and 1038 controls, respectively. The cost-443 native scan still contains 23 aggregate rows, or 18 with rounded covers.
NEXT LEVER Test whether the rank-one head operand family can occur in a cost-443 rounded-cover equality trace with its ten high reads already committed to cut ports.

Attempt 0120, harness decision REJECT_NO_GAIN, report attempts/attempt_0120_lb_quadratic_lifetimes_terminal_span/REPORT.md
RESULT The seventh final write of the score-665 witness leaves nine rank-six residuals. They need 18 expensive boundary reads in the exact support relaxation versus nine by quotient dimension, even with all suffix products free. Charging fresh products by destination yields simultaneous floors of eight cheap and nineteen expensive suffix quadratic reads at threshold four. The unconditional lower bound stays 443.
DID NOT WORK The two tier minima can be incompatible. In 48 cut-threshold pairs the exact total support exceeded their sum, by up to four for the full suffix. A rank-eight singleton at the fifteenth final write needs one expensive boundary read on the 665 witness and three on the 667 witness. The rank class alone thus loses source information. Seventh-write controls still admit zero or one expensive quadratic read.
NEXT LEVER Test whether the cost-443 equality trace can realize its residual support at consecutive finalization cuts after reserving finalized cheap output cells.

Attempt 0113, harness decision REJECT_NO_GAIN, report attempts/attempt_0113_lb_quadratic_lifetimes_high_original_contractions/REPORT.md
RESULT The independent evaluator returned control 443, candidate 443 (REJECT_NO_GAIN). The candidate proves a source-identity restriction at a rank-loss cut. Every high original still unread through the critical head has zero contracted output coordinate for every functional annihilating all later nonzero product operands.
DID NOT WORK For seven high originals, 551392 of 3365856 placements admit some dimension-three product-only flag, and 441760 admit the stronger pure-read flag. At dimension four 22880 and 6240 survive. All tested high-set sizes have feasible placements.
NEXT LEVER Track the row/column families at consecutive critical heads with a budget for early high reads, and test compatibility of each surviving high placement with all heads simultaneously.
