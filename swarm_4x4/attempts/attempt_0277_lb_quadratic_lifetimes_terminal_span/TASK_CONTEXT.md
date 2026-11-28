# Attempt 0277 — Lane `lb_quadratic_lifetimes` (`terminal_span`)

- **Created:** 2026-11-28T04:26:28Z
- **Base snapshot:** snap_0196_adeae94f_479ce782
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0277_lb_quadratic_lifetimes_terminal_span`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0277_lb_quadratic_lifetimes_terminal_span/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0277_lb_quadratic_lifetimes_terminal_span/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0277_lb_quadratic_lifetimes_terminal_span/work`

## Assigned Single-Lever Task
Propose and test one mathematical mechanism outside this lane's four registered methods. Read the four completed experiments and previous open proposals below. Consult PRIOR_ART.md if a related result could supply the mechanism. Before the probe, write work/APPROACH.md with TITLE and MECHANISM lines identifying a specific hypothesis and how it differs from each relevant prior approach. State a cheap test that can refute it, run it, and report a concrete result and NEXT LEVER. A seed or parameter change alone repeats the same mechanism.

## Selected approach
Open research in lb quadratic lifetimes (`open_lb_quadratic_lifetimes_0277`)

Selection reason — All 4 methods returned unsuccessful results at lb_score 448. Fund one new hypothesis.

Completed methods on this bound:
#225 Quadratic output quotient (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0225_lb_quadratic_lifetimes_terminal_span/REPORT.md
RESULT Lean certifies that the rank of the tagged prefix residual modulo cheap cut values and stable exits lower-bounds expensive quadratic instruction reads. A new valid 690-cost stress control raises the exact joint width at the last full-rank cut from 35 to 36 and the above-25 cut read floor from 11 to 12. The cached locked gate gives LB 448, UB 665.
DID NOT WORK The classical 665, 667 and 1038 controls and 13 mixed-product controls show zero strict cuts. Tagging did not raise the maximum prefix-plus-cut read floor on any tested trace. No cost-448 row is unconditionally excluded.
NEXT LEVER Try to force tagged residual rank four at the last full-rank cut when R16=20 and R25=10, by coupling the residual support to the one-read high versions and their physical output coefficients.
#240 Disjoint producer-to-output paths (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0240_lb_quadratic_lifetimes_terminal_span/REPORT.md
RESULT A two-rank-loss argument gives a proposed universal peak of 36 useful versions, hence R25≥11 including exits. Lean checks the window and wedge-signature lemmas. The cached locked check remains LB 448, UB 665.
DID NOT WORK No same-instruction single-use nonpure merge appeared in the five controls. The single-cut ranks of three original controls stay at 35. The full two-rank-loss theorem and the conversion of the native cap-448 screen into a Lean integration are unfinished, so the certified score did not increase.
NEXT LEVER Formalize the two-functional output contraction rank and the live quadratic kernel argument, then intersect the resulting R25≥11 certificate with the cap-448 frontier.
#250 Recomputation or retention (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0250_lb_quadratic_lifetimes_terminal_span/REPORT.md
RESULT Lean verifies the single-coefficient retention/recomputation split and the disjoint read charges at a width-35 cut. The cached locked gate gives LB 448, UB 665, axioms_ok true.
DID NOT WORK Single-read retention (671) and cheap recomputation (670) each leave 21/21. A 703-cost cancellation control has two live cut sources with even terminal parity and one fresh source with odd parity. Its three distinct quadratic reads above four leave 4/21 under that pattern. The earlier 678-cost repeated-read probe used a dead copy. The 696-cost cont
NEXT LEVER At the width-35 cut, prove a selected output coefficient has either a repeated retained high read or three distinct above-four quadratic reads across the retained and fresh contributions.
#264 Rank of unfinished outputs (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0264_lb_quadratic_lifetimes_terminal_span/REPORT.md
RESULT On the 665 witness, the rank-and-residency relaxation raises the address-four floors to 53 cheap and 43 expensive quadratic instruction reads, both attained. After the seventh finalization the nine rank-six residuals require 17 cheap and 19 expensive reads, also attained. The cached locked gate remains [448,665].
DID NOT WORK Global rank alone initially reached (35,39) at tier four and did not finish the tier-16 exact solve in one second. The rank-six and rank-eight controls score 948 and 950 and need only one expensive quadratic read, so one free cheap cell alone cannot rule out Q4=1. The 21 cap-448 rows remain; a conditional Q4>=2 or >=3 would leave 18 or four.
NEXT LEVER At the third permanent cheap write, use tight R16/R25 budgets to bound the two largest eligible projected root ranks of an unfinished output. A sum below eight forces two expensive quadratic reads in the one-cell suffix.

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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [448, 665]. Latest KEEP was attempt 196 in lb_minimizers at frozen snapshot snap_0196_adeae94f_479ce782.
Read the accepted contribution in attempts/attempt_0196_lb_minimizers_parallel_character_replay/REPORT.md.
Use 277 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0264, harness decision REJECT_NO_GAIN, report attempts/attempt_0264_lb_quadratic_lifetimes_terminal_span/REPORT.md
RESULT On the 665 witness, the rank-and-residency relaxation raises the address-four floors to 53 cheap and 43 expensive quadratic instruction reads, both attained. After the seventh finalization the nine rank-six residuals require 17 cheap and 19 expensive reads, also attained. The cached locked gate remains [448,665].
DID NOT WORK Global rank alone initially reached (35,39) at tier four and did not finish the tier-16 exact solve in one second. The rank-six and rank-eight controls score 948 and 950 and need only one expensive quadratic read, so one free cheap cell alone cannot rule out Q4=1. The 21 cap-448 rows remain; a conditional Q4>=2 or >=3 would leave 18 or four.
NEXT LEVER At the third permanent cheap write, use tight R16/R25 budgets to bound the two largest eligible projected root ranks of an unfinished output. A sum below eight forces two expensive quadratic reads in the one-cell suffix.

Attempt 0250, harness decision REJECT_NO_GAIN, report attempts/attempt_0250_lb_quadratic_lifetimes_terminal_span/REPORT.md
RESULT Lean verifies the single-coefficient retention/recomputation split and the disjoint read charges at a width-35 cut. The cached locked gate gives LB 448, UB 665, axioms_ok true.
DID NOT WORK Single-read retention (671) and cheap recomputation (670) each leave 21/21. A 703-cost cancellation control has two live cut sources with even terminal parity and one fresh source with odd parity. Its three distinct quadratic reads above four leave 4/21 under that pattern. The earlier 678-cost repeated-read probe used a dead copy. The 696-cost control consumes the copy in a cancelling pair. No row is ruled out independently of the lifetime pattern.
NEXT LEVER At the width-35 cut, prove a selected output coefficient has either a repeated retained high read or three distinct above-four quadratic reads across the retained and fresh contributions.

Attempt 0240, harness decision REJECT_NO_GAIN, report attempts/attempt_0240_lb_quadratic_lifetimes_terminal_span/REPORT.md
RESULT A two-rank-loss argument gives a proposed universal peak of 36 useful versions, hence R25≥11 including exits. Lean checks the window and wedge-signature lemmas. The cached locked check remains LB 448, UB 665.
DID NOT WORK No same-instruction single-use nonpure merge appeared in the five controls. The single-cut ranks of three original controls stay at 35. The full two-rank-loss theorem and the conversion of the native cap-448 screen into a Lean integration are unfinished, so the certified score did not increase.
NEXT LEVER Formalize the two-functional output contraction rank and the live quadratic kernel argument, then intersect the resulting R25≥11 certificate with the cap-448 frontier.
