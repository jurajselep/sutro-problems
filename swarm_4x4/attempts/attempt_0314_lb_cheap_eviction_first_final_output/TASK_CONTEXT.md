# Attempt 0314 — Lane `lb_cheap_eviction` (`first_final_output`)

- **Created:** 2026-11-28T05:52:35Z
- **Base snapshot:** snap_0196_adeae94f_479ce782
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0314_lb_cheap_eviction_first_final_output`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0314_lb_cheap_eviction_first_final_output/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0314_lb_cheap_eviction_first_final_output/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0314_lb_cheap_eviction_first_final_output/work`

## Assigned Single-Lever Task
Scan the trace backwards from final addresses and track the last read of a displaced live value. Test whether a necessary expensive read follows from the first overwrite of a still-needed cheap value.

## Selected approach
Last read before overwrite (`reverse_overwrite`)

Selection reason — Attempt 297 used two_disjoint_cuts and ended REJECT_NO_GAIN. Switch to reverse_overwrite, tried 1 times at lb_score 448 and 3 times across decided experiments.

Previous experiment using this method. Change the mathematical case, lemma, or search neighborhood; identify the difference in your report.
#254 Last read before overwrite (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0254_lb_cheap_eviction_first_final_output/REPORT.md
RESULT Lean proves that recovering a lost linear character in a live cheap cell before the rank-loss pivot charges one read beyond the suffix budget. At cap 25 all 21 cost-448 rows fail if this recovery occurs, and all 21 survive without it. The locked gate reports [448,665].
DID NOT WORK No pre-pivot separated recovery occurs at caps 16 or 25 in the 665 or 1038 witnesses. The 675 control has the same first in-place multiplication overwrite as the 674 control and recreates the old value from an encoding in cheap address 15. Its first later use of that value is at step 5 with zero reads above 25 through that step.
NEXT LEVER Track which initially cheap linear characters remain in the cheap live pivot span when all ten reads above 25 are allocated to that suffix.
Earlier open proposals:
#274 Full-output contraction at the saturated rank-loss cut (REJECT_NO_GAIN). NEXT LEVER Use the forced rank-one separator to identify the four opposite-matrix contractions that must survive before the pivot, then test their reads against the prefix budget above address 16.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0274_lb_cheap_eviction_first_final_output/REPORT.md

The latest native lower-bound experiment for this proof is /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0219_lb_native_frontier_character_groups/work/frontier.json. Its surviving direction counts are hypotheses for the next proof.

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
2026-11-28T01:36:52Z | attempt=0179 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=447 | cand=447 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean checks a necessary equality case for ten reads above address 25. The rank-loss instruction must be a live multiplication that overwrites one of its own che
2026-11-28T02:11:06Z | attempt=0209 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=448 | cand=447 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=All 32 minimum cost-447 rows have ordered paths in a four-cell residency relaxation, including all 23 visibility rows. Every path charges exactly 447 and the bo
2026-11-28T02:41:52Z | attempt=0224 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean checks exact occupancy and a separate new-version read charge at one rank-loss boundary. All 21 character-screened cost-448 rows survive, so the checked lo
2026-11-28T03:27:12Z | attempt=0238 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean checks shape-sensitive entrance inequalities for every pair of distinct permanent output writes. All 21 character-screened cap-448 rows survive and the loc
2026-11-28T03:46:03Z | attempt=0254 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean proves that recovering a lost linear character in a live cheap cell before the rank-loss pivot charges one read beyond the suffix budget. At cap 25 all 21 
2026-11-28T04:10:54Z | attempt=0261 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=All 21 screened cost-448 rows admit ordered paths in the 36-cell, 12-coordinate residency relaxation. The local locked gate reports [448,665].
2026-11-28T04:47:49Z | attempt=0274 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=448 | cand=448 | eval=v1.0.0 | approach=open_lb_cheap_eviction_0274 | decision=REJECT_NO_GAIN | note=Lean proves every nonzero separator at a full-span rank-loss boundary has rank one on a single input matrix when there are at most ten reads above address 25. A
2026-11-28T05:22:36Z | attempt=0286 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean checks that at most two exits can lie above cell 25 when the total above-25 reads are at most ten. The integer probe excludes the three-high-exit branch of
2026-11-28T05:52:35Z | attempt=0297 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean checks sharper entrance inequalities for every pair of permanent-output writes. The local locked gate reports [448,665], and all 21 screened cost-448 rows 
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [448, 665]. Latest KEEP was attempt 196 in lb_minimizers at frozen snapshot snap_0196_adeae94f_479ce782.
Read the accepted contribution in attempts/attempt_0196_lb_minimizers_parallel_character_replay/REPORT.md.
Use 314 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0297, harness decision REJECT_NO_GAIN, report attempts/attempt_0297_lb_cheap_eviction_first_final_output/REPORT.md
RESULT Lean checks sharper entrance inequalities for every pair of permanent-output writes. The local locked gate reports [448,665], and all 21 screened cost-448 rows still have unpenalized witnesses.
DID NOT WORK The unpenalized shared-spend search excludes 0/21 rows. Requiring one lost slot per partition and the four cheap writes last rules out (Q4,N4+M4)=(1,42),(2,39),(3,36) in the before/after search, covering the penalized branches of 14/21 rows. The three searches exhausted 20,469,153, 23,381,625 and 200,438,975 states respectively. The after-only search admits the first two classes and timed out after 80 seconds for the third.
NEXT LEVER Prove the before-write entrance-rank bound with the repeat loss, then test whether a high input with no original nonmultiplication read is forced at the tight pair.

Attempt 0286, harness decision REJECT_NO_GAIN, report attempts/attempt_0286_lb_cheap_eviction_first_final_output/REPORT.md
RESULT Lean checks that at most two exits can lie above cell 25 when the total above-25 reads are at most ten. The integer probe excludes the three-high-exit branch of all 21 screened cost-448 rows. All 21 still admit a branch with fewer high exits.
DID NOT WORK Original-input read charges alone excluded no full row. The three-high-exit exclusion still leaves the two-high-exit and lower cases.
NEXT LEVER In the two-high-exit case, track the one extra operand address through the first prefix multiplication and the two completed output reductions.

Attempt 0274, harness decision REJECT_NO_GAIN, report attempts/attempt_0274_lb_cheap_eviction_first_final_output/REPORT.md
RESULT Lean proves every nonzero separator at a full-span rank-loss boundary has rank one on a single input matrix when there are at most ten reads above address 25. All 21 screened cost-448 rows fit the abstract rank-one boundary. The cached locked gate reports [448,665].
DID NOT WORK A singleton separator on A[0,0], three prefix products written above address 32 and a fourth in-place product at address 1 give a rank-36 abstract witness. Its cumulative first-read counts at thresholds 4,9,16,25 are 31,26,19,10. These fit all 21 rows, so the shape restriction alone excludes zero rows in this test.
NEXT LEVER Use the forced rank-one separator to identify the four opposite-matrix contractions that must survive before the pivot, then test their reads against the prefix budget above address 16.
