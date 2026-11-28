# Attempt 0392 — Lane `lb_quadratic_lifetimes` (`terminal_span`)

- **Created:** 2026-11-28T09:14:39Z
- **Base snapshot:** snap_0196_adeae94f_479ce782
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0392_lb_quadratic_lifetimes_terminal_span`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0392_lb_quadratic_lifetimes_terminal_span/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0392_lb_quadratic_lifetimes_terminal_span/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0392_lb_quadratic_lifetimes_terminal_span/work`

## Assigned Single-Lever Task
Group unfinished outputs at a finalization cut by the rank of their residual bilinear forms. Bound the minimum cheap and expensive quadratic operand reads needed to complete that residual map.

## Selected approach
Rank of unfinished outputs (`partial_rank`)

Selection reason — Attempt 379 used recompute_charge and ended REJECT_NO_GAIN. Switch to partial_rank, tried 2 times at lb_score 448 and 4 times across decided experiments.

Previous experiment using this method. Change the mathematical case, lemma, or search neighborhood; identify the difference in your report.
#325 Rank of unfinished outputs (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0325_lb_quadratic_lifetimes_terminal_span/REPORT.md
RESULT At the seventh cut of the new score-707 control, eight rank-six residuals and one rank-eight residual need at least (14 cheap, 21 expensive) quadratic reads at address four. The matched rank-and-residency baseline gives (14,20). The control attains (14,21). The cached locked interval is [448,665].
DID NOT WORK Seven of the eight existing controls show no gain. The rank-eight fingerprint adds no gain beyond rank-six fingerprints on the 707 cut. The one-free-cell bound still permits one expensive read on the score-950 rank-eight control.
NEXT LEVER At the third cheap finalization, constrain the tag ranks and fingerprints of the resident sources that could supply the single expensive read under the tight sixteen- and twenty-five-cell budgets.
Earlier open proposals:
#277 Odd-prime torsion in the quadratic read quotient (REJECT_NO_GAIN). NEXT LEVER At a width-35 cut with R25=10, test whether any ternary separator forces an additional high read beyond the binary-visible high versions that already exhaust the budget.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0277_lb_quadratic_lifetimes_terminal_span/REPORT.md
#337 Nested residency conflicts between the sixteen- and twenty-five-cell read budgets (REJECT_NO_GAIN). NEXT LEVER At a saturated width-35 cut, keep the joint choice of ten one-read high versions when projecting onto the sixteen-cell budget, and test whether the adjacent cuts force R16≥21 for every such choice.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0337_lb_quadratic_lifetimes_terminal_span/REPORT.md

The latest native lower-bound experiment for this proof is /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0219_lb_native_frontier_character_groups/work/frontier.json. Its surviving direction counts are hypotheses for the next proof.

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
2026-11-28T01:01:04Z | attempt=0150 | lane=lb_quadratic_lifetimes | slug=final_rank_joint_tiers | ctrl=447 | cand=443 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Proved R16=20 implies E16+Q16+M16≤4, tightening the proposed residual of five by one. Every surviving cap-447 tuple still has a feasible scalar extension. The t
2026-11-28T01:11:45Z | attempt=0159 | lane=lb_quadratic_lifetimes | slug=terminal_span | ctrl=447 | cand=444 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean proves that a post-critical above-25 read of a newly written version forces R25 ≥ 11, even when the address held a different live critical-cut value. Exact
2026-11-28T01:40:54Z | attempt=0182 | lane=lb_quadratic_lifetimes | slug=terminal_span | ctrl=447 | cand=447 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean proves a conditional cost floor of 448 for an extra above-25 read at a width-35 cut and 449 for an unread discarded multiplication. The locked local check 
2026-11-28T02:14:34Z | attempt=0207 | lane=lb_quadratic_lifetimes | slug=terminal_span | ctrl=448 | cand=447 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Disjoint finalization windows plus terminal derived-value charges certify at least 45 cheap and 38 expensive quadratic instruction reads at address four on the 
2026-11-28T02:57:41Z | attempt=0225 | lane=lb_quadratic_lifetimes | slug=terminal_span | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean certifies that the rank of the tagged prefix residual modulo cheap cut values and stable exits lower-bounds expensive quadratic instruction reads. A new va
2026-11-28T03:16:50Z | attempt=0240 | lane=lb_quadratic_lifetimes | slug=terminal_span | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=A two-rank-loss argument gives a proposed universal peak of 36 useful versions, hence R25≥11 including exits. Lean checks the window and wedge-signature lemmas.
2026-11-28T03:51:08Z | attempt=0250 | lane=lb_quadratic_lifetimes | slug=terminal_span | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean verifies the single-coefficient retention/recomputation split and the disjoint read charges at a width-35 cut. The cached locked gate gives LB 448, UB 665,
2026-11-28T04:21:19Z | attempt=0264 | lane=lb_quadratic_lifetimes | slug=terminal_span | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=On the 665 witness, the rank-and-residency relaxation raises the address-four floors to 53 cheap and 43 expensive quadratic instruction reads, both attained. Af
2026-11-28T04:37:38Z | attempt=0277 | lane=lb_quadratic_lifetimes | slug=terminal_span | ctrl=448 | cand=448 | eval=v1.0.0 | approach=open_lb_quadratic_lifetimes_0277 | decision=REJECT_NO_GAIN | note=At cut 115 of the valid 970-cost stress trace, mod 3 forces one expensive instruction read that mod 2 misses at each of five tiers. Above address four the best 
2026-11-28T05:07:21Z | attempt=0291 | lane=lb_quadratic_lifetimes | slug=terminal_span | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean proves that a square separator at the last full-rank cut forces 36 cut ports and at least 11 above-25 reads including exits. The valid 688-cost stress trac
2026-11-28T05:37:09Z | attempt=0303 | lane=lb_quadratic_lifetimes | slug=terminal_span | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean proves that a mixed-side or rank-at-least-two separator at the last full pure-read cut forces 36 useful versions and at least 11 reads above address 25, in
2026-11-28T06:20:19Z | attempt=0311 | lane=lb_quadratic_lifetimes | slug=terminal_span | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Both branches were tested on the same 21 cap-448 rows and the same discarded coefficient (input homes 5 and 7). A high retention relay or a high post-cut operan
2026-11-28T06:45:07Z | attempt=0325 | lane=lb_quadratic_lifetimes | slug=terminal_span | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=At the seventh cut of the new score-707 control, eight rank-six residuals and one rank-eight residual need at least (14 cheap, 21 expensive) quadratic reads at 
2026-11-28T07:21:06Z | attempt=0337 | lane=lb_quadratic_lifetimes | slug=terminal_span | ctrl=448 | cand=448 | eval=v1.0.0 | approach=open_lb_quadratic_lifetimes_0337 | decision=REJECT_NO_GAIN | note=For the valid 1038-cost fixed trace, independent tier minima are (R16,R25)=(37,13), but with R25 fixed at 13 the exact R16 minimum is 40. At R25=14, R16=37 is a
2026-11-28T07:55:28Z | attempt=0351 | lane=lb_quadratic_lifetimes | slug=terminal_span | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=At cut 3 of the score-665 witness, the above-25 read floor including exits rises from 11 to 17 when high-written suffix products require a read, then to 18 when
2026-11-28T08:36:09Z | attempt=0365 | lane=lb_quadratic_lifetimes | slug=terminal_span | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The paired second-cut certificate raises the fixed-trace width floor from 35 to 36 on the score-1076 and 1107 controls and a new score-1093 control with a live 
2026-11-28T09:14:37Z | attempt=0379 | lane=lb_quadratic_lifetimes | slug=terminal_span | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Both branches conditionally exclude all 21 cap-448 rows when the tested trace rewrite saves a read. Cheap tier charges alone leave 21/21 in both matched control
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [448, 665]. Latest KEEP was attempt 196 in lb_minimizers at frozen snapshot snap_0196_adeae94f_479ce782.
Read the accepted contribution in attempts/attempt_0196_lb_minimizers_parallel_character_replay/REPORT.md.
Use 392 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0379, harness decision REJECT_NO_GAIN, report attempts/attempt_0379_lb_quadratic_lifetimes_terminal_span/REPORT.md
RESULT Both branches conditionally exclude all 21 cap-448 rows when the tested trace rewrite saves a read. Cheap tier charges alone leave 21/21 in both matched controls. The locked interval remains [448,665].
DID NOT WORK A 686-cost trace defeats eager and delayed endpoint rewrites, but two interior insertion points each save 4. The 689-cost control defeats all same-operand insertions and leaves 21/21 under the tier charges. Reading a saved operand instead saves 1 in the physical layout. The 693-cost recomputation control blocks unread erasure. Charging its two old-version cancellation slots plus the fresh result leaves 4/21, and a checked cancellation rewrite saves 9 at the original addresses.
NEXT LEVER Price the surviving relay against every available version of its killed operand at the last destination use, and charge the first above-tier alias read when the direct replacement cannot be made cheaply.

Attempt 0365, harness decision REJECT_NO_GAIN, report attempts/attempt_0365_lb_quadratic_lifetimes_terminal_span/REPORT.md
RESULT The paired second-cut certificate raises the fixed-trace width floor from 35 to 36 on the score-1076 and 1107 controls and a new score-1093 control with a live copy and an independently recomputed suffix product. The new control's fixed-allocation read floor above 25 rises from 12 to 13 including exits. The unconditional bound stays 448.
DID NOT WORK The score-1041 low-read control carries no qualifying prefix wedge at the second cut and stays at width floor 35 there, although the measured earlier peak is 36. Three first-loss stress controls have no later productive loss. The Lean argument does not yet derive the two carried wedges and the shared-factor envelope from the width-35 assumption for every valid program.
NEXT LEVER Instantiate the saturated transition at the first head and extract a physical prefix wedge from the last useful multiplication before that head, then transport both wedges to the second loss.

Attempt 0351, harness decision REJECT_NO_GAIN, report attempts/attempt_0351_lb_quadratic_lifetimes_terminal_span/REPORT.md
RESULT At cut 3 of the score-665 witness, the above-25 read floor including exits rises from 11 to 17 when high-written suffix products require a read, then to 18 when free contributions stop at every expensive read. Ten dimensions are linear deficits and eight are additional quadratic dimensions in the final certificate. The above-16 sequence is 20, 26, 30. The locked interval stays [448,665].
DID NOT WORK Crediting cheap-destination products alone gives zero strict above-25 cuts on all four low-R25 reallocations. Ordinary transfer coupling improves some cuts of all six new grafted controls and leaves their critical widths unchanged. The cap-448 projection supplies no physical suffix with which to instantiate the new certificate.
NEXT LEVER In the ten-read branch, use its one-read high versions to force linear deficit plus quadratic barrier rank of at least eleven at some cut.
