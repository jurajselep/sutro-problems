# Attempt 0179 — Lane `lb_cheap_eviction` (`first_final_output`)

- **Created:** 2026-11-28T01:14:30Z
- **Base snapshot:** snap_0146_adeae94f_3968f706
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0179_lb_cheap_eviction_first_final_output`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0179_lb_cheap_eviction_first_final_output/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0179_lb_cheap_eviction_first_final_output/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0179_lb_cheap_eviction_first_final_output/work`

## Assigned Single-Lever Task
Scan the trace backwards from final addresses and track the last read of a displaced live value. Test whether a necessary expensive read follows from the first overwrite of a still-needed cheap value.

## Selected approach
Last read before overwrite (`reverse_overwrite`)

Selection reason — Attempt 157 used two_disjoint_cuts and ended REJECT_NO_GAIN. Switch to reverse_overwrite, tried 0 times at lb_score 447 and 1 times across decided experiments.

Previous experiment using this method. Change the mathematical case, lemma, or search neighborhood; identify the difference in your report.
#101 Last read before overwrite (REJECT_UNCHANGED) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0101_lb_cheap_eviction_first_final_output/REPORT.md
RESULT A Lean-checked 4×4 witness refutes a general expensive read after the first cheap-input overwrite. It recovers the still-needed operand from cheap linear combinations. The certified lower bound stays 440.
DID NOT WORK The incumbent's first structural overwrite at threshold four reads its old version at step 29; its first downstream use at step 30 is cheap. All 41 cap-440 Hall rows have c=0 and N4=28, but the scalar projection gives no way to force a written nonmultiplication read after the overwrite, so no row is excluded.
NEXT LEVER For Q4=0 tight rows, show that a future cheap operand after an overwrite lies outside the span of the cheap residents plus unwritten expensive input vectors. This would force a written nonmultiplication read and contradict the saturated N4 budget.

The latest native lower-bound experiment for this proof is /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0175_lb_native_frontier_character_groups/work/frontier.json. Its surviving direction counts are hypotheses for the next proof.

## Shared Memory Files to Read First
1. `/home/mnau/Projects/sutro-problems/swarm_4x4/CONTRACT.md`
2. `/home/mnau/Projects/sutro-problems/swarm_4x4/BRIEF.md`
3. `/home/mnau/Projects/sutro-problems/swarm_4x4/GAPS.md`
4. `/home/mnau/Projects/sutro-problems/swarm_4x4/BETS.md`
5. `/home/mnau/Projects/sutro-problems/swarm_4x4/DEAD_ENDS.md`
6. `/home/mnau/Projects/sutro-problems/swarm_4x4/PRIOR_ART.md`

## Last 50 Attempts in Lane `lb_cheap_eviction`
```text
2026-11-27T19:59:52Z | attempt=0035 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=428 | cand=426 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Candidate Lean lower bound 426, up from attempt 0032’s 425. The private locked gate reports [426, 667] and axioms_ok=true.
2026-11-27T20:32:44Z | attempt=0049 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=432 | cand=430 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean excludes two of the seven projected count rows at cap 430. Five survive and the private locked gate reports [430, 667] with axioms_ok=true.
2026-11-27T22:19:49Z | attempt=0059 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=436 | cand=433 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean checks six possible four-cell count tuples at cost 433 and a new chronology-and-rank cut for their tight one-read cases. The local locked gate reports [433
2026-11-27T22:36:36Z | attempt=0067 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=437 | cand=436 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean excludes eight of the 43 projected cost-436 rows and certifies five surviving four-cell tuples. The locked gate reports [436, 665] with axioms_ok=true.
2026-11-27T22:55:57Z | attempt=0072 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=438 | cand=438 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean raises the unconditional lower bound from 437 to 438. The cached locked gate reports [438, 665], gap 227, and axioms_ok=true.
2026-11-27T23:12:45Z | attempt=0081 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=439 | cand=438 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean checks a nested-capacity inequality at one instruction boundary. The occupancy model retains all 14 cost-438 rows and the checked lower bound remains 438.
2026-11-27T23:25:47Z | attempt=0092 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=440 | cand=440 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean checks the unconditional lower bound 440, up from 439. The two-cut inequality excludes all ten cost-439 projected rows and leaves ten at 440.
2026-11-27T23:39:50Z | attempt=0101 | lane=lb_cheap_eviction | slug=first_final_output | decision=REJECT_UNCHANGED | reason=Frozen lb proposal is byte-identical to snap_0090_adeae94f_df67752e. Scoring skipped.
2026-11-28T00:00:01Z | attempt=0112 | lane=lb_cheap_eviction | slug=high_read_counterexample | decision=REJECT_UNCHANGED | reason=Frozen lb proposal is byte-identical to current control. Scoring skipped.
2026-11-28T00:07:11Z | attempt=0115 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=443 | cand=443 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=All 23 cost-443 rows survive the four-cell residency automaton. The imported Lean proposal checks at lower bound 443.
2026-11-28T00:11:38Z | attempt=0125 | lane=lb_cheap_eviction | slug=late_partial_recomputation | decision=REJECT_UNCHANGED | reason=Frozen lb proposal is byte-identical to current control. Scoring skipped.
2026-11-28T00:39:58Z | attempt=0132 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=444 | cand=443 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean checks nested rank-loss residency at one instruction boundary. The exact-band probe retains 23/23 frozen and 18/18 rounded-cover cost-443 rows. The checked
2026-11-28T01:06:27Z | attempt=0157 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=447 | cand=444 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean checks N4+M4 ≥ 36 when Q4=3 and an exact two-cut entrance inequality. The integrated bound is 444 and all 31 projected cap-444 rows survive.
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [447, 665]. Latest KEEP was attempt 146 in lb_minimizers at frozen snapshot snap_0146_adeae94f_3968f706.
Read the accepted contribution in attempts/attempt_0146_lb_minimizers_near_saturation_cost_certificate/REPORT.md.
Use 179 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0157, harness decision REJECT_NO_GAIN, report attempts/attempt_0157_lb_cheap_eviction_first_final_output/REPORT.md
RESULT Lean checks N4+M4 ≥ 36 when Q4=3 and an exact two-cut entrance inequality. The integrated bound is 444 and all 31 projected cap-444 rows survive.
DID NOT WORK Fixed after-write cuts exclude zero cap-444 rows. Rectangle support alone admits a 39-read Q4=2 witness in 255 of 561 placements, as well as witnesses at Q4=0 and Q4=1. The exact entry budgets carry information absent from the aggregate frontier.
NEXT LEVER Bound duplicated or locally generated high reads in the surviving cap-444 rows by coupling input identities to the two interval entrance budgets.

Attempt 0132, harness decision REJECT_NO_GAIN, report attempts/attempt_0132_lb_cheap_eviction_first_final_output/REPORT.md
RESULT Lean checks nested rank-loss residency at one instruction boundary. The exact-band probe retains 23/23 frozen and 18/18 rounded-cover cost-443 rows. The checked bound is 443. At R25=10 the cut has exactly 35 live cells, fills cells 1–25 and contains at most three permanent outputs.
DID NOT WORK Exact band charges and 32 linear residents exclude zero rows. The tighter probe also bounds prefix input support and completed outputs and charges six prefix product-operand reads, with zero exclusions. All rows permit P=0 in cells 1–9, and every occupancy projection has at most three permanent outputs there.
NEXT LEVER At R25=10, track where each once-read high original input lands while all 25 cheap cells carry independent joint ports.

Attempt 0125, harness decision REJECT_UNCHANGED, report attempts/attempt_0125_lb_cheap_eviction_late_partial_recomputation/REPORT.md
RESULT Best independently scored auxiliary witness has 13 instruction reads above address 25 and zero expensive exits. Its total cost is 1038. Recomputing the three named partial sums produced no lower count.
DID NOT WORK None of the sampled recomputation schedules lowered the 13 physical high reads. They change the lifetimes of the source input values retained until each new product.
NEXT LEVER Cross the boundary by changing the arithmetic representation of two outputs together, allowing shared recomputation or a nonclassical cancellation. The R25≥11 conjecture remains open.
