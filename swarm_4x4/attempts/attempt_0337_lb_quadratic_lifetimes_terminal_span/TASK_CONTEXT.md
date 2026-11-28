# Attempt 0337 — Lane `lb_quadratic_lifetimes` (`terminal_span`)

- **Created:** 2026-11-28T07:00:18Z
- **Base snapshot:** snap_0196_adeae94f_479ce782
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0337_lb_quadratic_lifetimes_terminal_span`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0337_lb_quadratic_lifetimes_terminal_span/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0337_lb_quadratic_lifetimes_terminal_span/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0337_lb_quadratic_lifetimes_terminal_span/work`

## Assigned Single-Lever Task
Propose and test one mathematical mechanism outside this lane's four registered methods. Read the four completed experiments and previous open proposals below. Consult PRIOR_ART.md if a related result could supply the mechanism. Before the probe, write work/APPROACH.md with TITLE and MECHANISM lines identifying a specific hypothesis and how it differs from each relevant prior approach. State a cheap test that can refute it, run it, and report a concrete result and NEXT LEVER. A seed or parameter change alone repeats the same mechanism.

## Selected approach
Open research in lb quadratic lifetimes (`open_lb_quadratic_lifetimes_0337`)

Selection reason — All 4 methods returned unsuccessful results at lb_score 448. Fund one new hypothesis.

Completed methods on this bound:
#291 Quadratic output quotient (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0291_lb_quadratic_lifetimes_terminal_span/REPORT.md
RESULT Lean proves that a square separator at the last full-rank cut forces 36 cut ports and at least 11 above-25 reads including exits. The valid 688-cost stress trace has exact cut width 36 versus 35 in the alternating quotient, so four quadratic dimensions survive alongside the 32 linear dimensions. Its above-25 floor rises from 11 to 12. The cached lo
DID NOT WORK The 13 pre-existing controls show zero strict widths. The whole-trace maximum read floors are unchanged. A tight program may avoid the separating-square pattern, so no row is excluded unconditionally.
NEXT LEVER Evaluate the homogeneous quadratic part on an arbitrary one-sided missing suffix direction to replace the single-coordinate hypothesis, then check whether tight rank loss can force both head factors to evaluate to one.
#303 Disjoint producer-to-output paths (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0303_lb_quadratic_lifetimes_terminal_span/REPORT.md
RESULT Lean proves that a mixed-side or rank-at-least-two separator at the last full pure-read cut forces 36 useful versions and at least 11 reads above address 25, including exits. The cached locked gate reports LB 448, UB 665, axioms_ok true.
DID NOT WORK Every existing control has a one-sided rank-one separator in the replay, including the 665 witness with a width floor of 35. All 21 native cap-448 survivors have exactly ten above-25 reads. The new condition excludes the mixed and higher-rank separator cases for these tuples but leaves the one-sided rank-one case open for every tuple.
NEXT LEVER At the second rank loss, use the shared-factor lemma to classify the two-functional contraction image, then test whether it can contain both the surviving prefix wedge and the first head wedge with distinct first signatures.
#311 Recomputation or retention (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0311_lb_quadratic_lifetimes_terminal_span/REPORT.md
RESULT Both branches were tested on the same 21 cap-448 rows and the same discarded coefficient (input homes 5 and 7). A high retention relay or a high post-cut operand of a fresh producer forces R25≥11 and leaves 0/21. Two medium reads in either branch force R16≥21 and leave 0/21. Cheap retention leaves 18/21 and cheap recomputation leaves 21/21. The loc
DID NOT WORK In the 678-cost auxiliary control, staging before the critical multiplication moves the rank-loss cut. The high operand is a reserved cut read and leaves 21/21 in the width-only replay. The matched 681-cost cheap retention trace has Q4≥2 and leaves 18/21. The matched 673-cost cheap producer leaves all 21 rows.
NEXT LEVER Use the critical head's missing direction to force either a high prefix relay or a fresh post-cut operand on one coefficient shared by both branches.
#325 Rank of unfinished outputs (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0325_lb_quadratic_lifetimes_terminal_span/REPORT.md
RESULT At the seventh cut of the new score-707 control, eight rank-six residuals and one rank-eight residual need at least (14 cheap, 21 expensive) quadratic reads at address four. The matched rank-and-residency baseline gives (14,20). The control attains (14,21). The cached locked interval is [448,665].
DID NOT WORK Seven of the eight existing controls show no gain. The rank-eight fingerprint adds no gain beyond rank-six fingerprints on the 707 cut. The one-free-cell bound still permits one expensive read on the score-950 rank-eight control.
NEXT LEVER At the third cheap finalization, constrain the tag ranks and fingerprints of the resident sources that could supply the single expensive read under the tight sixteen- and twenty-five-cell budgets.
Earlier open proposals:
#277 Odd-prime torsion in the quadratic read quotient (REJECT_NO_GAIN). NEXT LEVER At a width-35 cut with R25=10, test whether any ternary separator forces an additional high read beyond the binary-visible high versions that already exhaust the budget.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0277_lb_quadratic_lifetimes_terminal_span/REPORT.md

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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [448, 665]. Latest KEEP was attempt 196 in lb_minimizers at frozen snapshot snap_0196_adeae94f_479ce782.
Read the accepted contribution in attempts/attempt_0196_lb_minimizers_parallel_character_replay/REPORT.md.
Use 337 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0325, harness decision REJECT_NO_GAIN, report attempts/attempt_0325_lb_quadratic_lifetimes_terminal_span/REPORT.md
RESULT At the seventh cut of the new score-707 control, eight rank-six residuals and one rank-eight residual need at least (14 cheap, 21 expensive) quadratic reads at address four. The matched rank-and-residency baseline gives (14,20). The control attains (14,21). The cached locked interval is [448,665].
DID NOT WORK Seven of the eight existing controls show no gain. The rank-eight fingerprint adds no gain beyond rank-six fingerprints on the 707 cut. The one-free-cell bound still permits one expensive read on the score-950 rank-eight control.
NEXT LEVER At the third cheap finalization, constrain the tag ranks and fingerprints of the resident sources that could supply the single expensive read under the tight sixteen- and twenty-five-cell budgets.

Attempt 0311, harness decision REJECT_NO_GAIN, report attempts/attempt_0311_lb_quadratic_lifetimes_terminal_span/REPORT.md
RESULT Both branches were tested on the same 21 cap-448 rows and the same discarded coefficient (input homes 5 and 7). A high retention relay or a high post-cut operand of a fresh producer forces R25≥11 and leaves 0/21. Two medium reads in either branch force R16≥21 and leave 0/21. Cheap retention leaves 18/21 and cheap recomputation leaves 21/21. The local locked interval remains [448,665].
DID NOT WORK In the 678-cost auxiliary control, staging before the critical multiplication moves the rank-loss cut. The high operand is a reserved cut read and leaves 21/21 in the width-only replay. The matched 681-cost cheap retention trace has Q4≥2 and leaves 18/21. The matched 673-cost cheap producer leaves all 21 rows.
NEXT LEVER Use the critical head's missing direction to force either a high prefix relay or a fresh post-cut operand on one coefficient shared by both branches.

Attempt 0303, harness decision REJECT_NO_GAIN, report attempts/attempt_0303_lb_quadratic_lifetimes_terminal_span/REPORT.md
RESULT Lean proves that a mixed-side or rank-at-least-two separator at the last full pure-read cut forces 36 useful versions and at least 11 reads above address 25, including exits. The cached locked gate reports LB 448, UB 665, axioms_ok true.
DID NOT WORK Every existing control has a one-sided rank-one separator in the replay, including the 665 witness with a width floor of 35. All 21 native cap-448 survivors have exactly ten above-25 reads. The new condition excludes the mixed and higher-rank separator cases for these tuples but leaves the one-sided rank-one case open for every tuple.
NEXT LEVER At the second rank loss, use the shared-factor lemma to classify the two-functional contraction image, then test whether it can contain both the surviving prefix wedge and the first head wedge with distinct first signatures.
