# Attempt 0166 — Lane `lb_minimizers` (`independent_exception_catalogue`)

- **Created:** 2026-11-28T00:48:15Z
- **Base snapshot:** snap_0143_adeae94f_1271ba8f
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0166_lb_minimizers_independent_exception_catalogue`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0166_lb_minimizers_independent_exception_catalogue/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0166_lb_minimizers_independent_exception_catalogue/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0166_lb_minimizers_independent_exception_catalogue/work`

## Assigned Single-Lever Task
Independently enumerate GF(16) leaf inverse-functionals, all degree profiles and exceptional-character graph capacity for the five cost-447 endpoint triples. Audit zero tags, loops and the 33-active physical bridge.

## Shared Memory Files to Read First
1. `/home/mnau/Projects/sutro-problems/swarm_4x4/CONTRACT.md`
2. `/home/mnau/Projects/sutro-problems/swarm_4x4/BRIEF.md`
3. `/home/mnau/Projects/sutro-problems/swarm_4x4/GAPS.md`
4. `/home/mnau/Projects/sutro-problems/swarm_4x4/BETS.md`
5. `/home/mnau/Projects/sutro-problems/swarm_4x4/DEAD_ENDS.md`
6. `/home/mnau/Projects/sutro-problems/swarm_4x4/PRIOR_ART.md`

## Last 50 Attempts in Lane `lb_minimizers`
```text
2026-11-27T20:04:57Z | attempt=0037 | lane=lb_minimizers | slug=extremal_counts | ctrl=428 | cand=426 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The candidate proves 426 for every valid program, up one from 425. The locked Lean gate reports lb=426, ub=667, gap=241 and axioms_ok=true.
2026-11-27T20:23:30Z | attempt=0045 | lane=lb_minimizers | slug=extremal_counts | ctrl=430 | cand=431 | eval=v1.0.0 | decision=KEEP | snapshot=snap_0045_ee3356cc_59334d2d | bounds=[431, 666] | note=The full Lean theorem raises the unconditional floor from 430 to 431. The original locked gate reports [431,667], gap 236, axioms_ok=true.
2026-11-27T22:21:32Z | attempt=0063 | lane=lb_minimizers | slug=extremal_counts | ctrl=436 | cand=434 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The complete Lean theorem raises the universal lower bound from 433 to 434. The private locked gate with the frozen 666 witness reports [434,666], gap 232, axio
2026-11-27T22:30:17Z | attempt=0070 | lane=lb_minimizers | slug=extremal_counts | ctrl=436 | cand=437 | eval=v1.0.0 | decision=KEEP | snapshot=snap_0070_adeae94f_684dbab9 | bounds=[437, 665] | note=The independent integer model raises the minimum from 436 to 437 when the frozen paired-cover constraints and the proved eight-read floor above address 25 are i
2026-11-27T22:43:32Z | attempt=0078 | lane=lb_minimizers | slug=extremal_counts | decision=REJECT_UNCHANGED | reason=Frozen lb proposal is byte-identical to current control. Scoring skipped.
2026-11-27T22:58:33Z | attempt=0080 | lane=lb_minimizers | slug=joint_reserve_cancellations | decision=REJECT_GATE | reason=d name:   i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲ warning: Matmul4x4/Proofs/CutwidthM1.lean:2112:12: `if_pos` has been deprecated: Use `ite_eq_left` instead  Hint: Replace the deprecated name:   i̵f̵_̵p̵o̵s̵i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲ warning: Matmul4x4/Proofs/CutwidthM1.lean:2113:12: `if_neg` has been deprecated: Use `ite_eq_right` instead  Hint: Replace the deprecated name:   i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲ Some required targets logged failures: - Matmul4x4.Proofs.ResidentCut  error: build failed
2026-11-27T23:02:23Z | attempt=0089 | lane=lb_minimizers | slug=replay_joint_dependencies | ctrl=438 | cand=439 | eval=v1.0.0 | decision=KEEP | snapshot=snap_0089_adeae94f_55cbaa4b | bounds=[439, 665] | note=Submitted the combined 439 lower-bound statement with its original residency dependency for a clean rebuild.
2026-11-27T23:07:23Z | attempt=0086 | lane=lb_minimizers | slug=extremal_counts | ctrl=439 | cand=439 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The rounded nine-cell budget excludes all 14 cap-438 assignments. Z3 finds minimum 439, and the candidate Lean theorem proves 439 from snapshot 73's 438.
2026-11-27T23:17:00Z | attempt=0090 | lane=lb_minimizers | slug=hall_joint_reserve | ctrl=439 | cand=440 | eval=v1.0.0 | decision=KEEP | snapshot=snap_0090_adeae94f_df67752e | bounds=[440, 665] | note=The clean locked evaluator returns an unconditional 440 lower bound, 665 upper bound and gap 225. The four-cell Hall constraint eliminates all ten cost-439 rows
2026-11-27T23:19:50Z | attempt=0096 | lane=lb_minimizers | slug=extremal_counts | ctrl=440 | cand=440 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=A clean private Lean build proves the unconditional lower bound 440, one above snapshot 89. The locked gate reports UB 665, gap 225 and axioms_ok=true.
2026-11-27T23:32:59Z | attempt=0099 | lane=lb_minimizers | slug=hall_two_final_cuts | ctrl=440 | cand=441 | eval=v1.0.0 | decision=KEEP | snapshot=snap_0099_adeae94f_cdc758c2 | bounds=[441, 665] | note=The clean locked evaluator verifies an unconditional 441 lower bound and the 665 upper witness. The gap is 224. No cost-440 projection satisfies both Hall cover
2026-11-27T23:51:02Z | attempt=0107 | lane=lb_minimizers | slug=extremal_counts | ctrl=443 | cand=443 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The clean private Lean build verifies LB 443 and UB 665 with axioms_ok=true, a three-point gain over the dispatch baseline and a tie with the now-accepted snaps
2026-11-28T00:04:47Z | attempt=0118 | lane=lb_minimizers | slug=extremal_counts | ctrl=443 | cand=443 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Clean private Lean replay gives LB 443, UB 665 and axioms_ok=true. All 23 cap-443 tuples survive the joined integer relaxation, so this attempt records no stric
2026-11-28T00:19:21Z | attempt=0126 | lane=lb_minimizers | slug=stripe_count_contradiction | ctrl=443 | cand=443 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean proves a support-count obstruction for the two surviving multiplication/direction counts under explicit structural hypotheses. The unconditional endpoint i
2026-11-28T00:28:47Z | attempt=0141 | lane=lb_minimizers | slug=strict_incidence_native | decision=REJECT_UNCHANGED | reason=Frozen lb proposal is byte-identical to current control. Scoring skipped.
2026-11-28T00:32:07Z | attempt=0137 | lane=lb_minimizers | slug=extremal_counts | ctrl=443 | cand=444 | eval=v1.0.0 | decision=KEEP | snapshot=snap_0137_adeae94f_9def7e33 | bounds=[444, 665] | note=The integer conjunction excludes all 23 cap-443 rows. Lean checks the strict-incidence lemma for fewer than 40 exact products. The full 444 candidate is in repl
2026-11-28T00:37:45Z | attempt=0131 | lane=lb_minimizers | slug=rank_one_pair_integration | decision=REJECT_GATE | reason=] Built Matmul4x4.Proofs.DependencyPaths (4.4s) ✔ [86/98] Built Matmul4x4.Proofs.RankLossGates (162ms) ✔ [88/98] Built Matmul4x4.Proofs.RankLossPivots (581ms) ⚠ [90/98] Built Matmul4x4.Proofs.RankLossResult (176ms) warning: Matmul4x4/Proofs/RankLossResult.lean:29:50: `dif_neg` has been deprecated: Use `dite_eq_right` instead  Hint: Replace the deprecated name:   d̵i̵f̵_̵n̵e̵g̵d̲i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲ Some required targets logged failures: - Matmul4x4.Proofs.LeafContraction  error: build failed
2026-11-28T00:43:57Z | attempt=0143 | lane=lb_minimizers | slug=strict_tier_integer_certificate | ctrl=444 | cand=445 | eval=v1.0.0 | decision=KEEP | snapshot=snap_0143_adeae94f_1271ba8f | bounds=[445, 665] | note=Pinned Lean 4.36 checks a universal cost lower bound of 445 on the Sutro 4x4 read-cost model. The independent verifier controls promotion.
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [445, 665]. Latest KEEP was attempt 143 in lb_minimizers at frozen snapshot snap_0143_adeae94f_1271ba8f.
Read the accepted contribution in attempts/attempt_0143_lb_minimizers_strict_tier_integer_certificate/REPORT.md.
Use 166 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0143, harness decision KEEP, report attempts/attempt_0143_lb_minimizers_strict_tier_integer_certificate/REPORT.md
RESULT Pinned Lean 4.36 checks a universal cost lower bound of 445 on the Sutro 4x4 read-cost model. The independent verifier controls promotion.
DID NOT WORK The six stronger tier inequalities alone allowed a cost-444 tuple with two frequent directions and 36 products. The creation-reserve disjunction excludes it. The current relaxation still allows 38 count tuples at 445.
NEXT LEVER Charge the surplus among the fifteen nonzero characters, including frequent and degree-one operands. Cross-check each new inequality against the 38 surviving tuples before certifying a higher score.

Attempt 0131, harness decision REJECT_GATE, report attempts/attempt_0131_lb_minimizers_rank_one_pair_integration/REPORT.md
RESULT The unconditional Lean lower bound rises from 443 to 444. Every valid program of cost at most 443 would saturate the operand-incidence bound with more directions than product slots.
DID NOT WORK A single grind call on the 13-counter projection consumed 19 GB after 90 seconds. Explicit exact Farkas multipliers and four integer branch splits reduced the search to direct kernel arithmetic.
NEXT LEVER Extend the strict incidence cut over the 305 cost-444 tuples that pass the rounded covers.

Attempt 0137, harness decision KEEP, report attempts/attempt_0137_lb_minimizers_extremal_counts/REPORT.md
RESULT The integer conjunction excludes all 23 cap-443 rows. Lean checks the strict-incidence lemma for fewer than 40 exact products. The full 444 candidate is in replay.
DID NOT WORK Strict incidence alone leaves two rows, with (c,P)=(1,36) and (4,40). Rounded covers alone leave 18. Early cached compilation needed a complete private module overlay.
NEXT LEVER Measure which incidence and rounded cover constraints remain tight on the cap-444 frontier.
