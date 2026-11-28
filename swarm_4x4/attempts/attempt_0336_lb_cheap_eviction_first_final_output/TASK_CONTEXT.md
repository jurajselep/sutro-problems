# Attempt 0336 — Lane `lb_cheap_eviction` (`first_final_output`)

- **Created:** 2026-11-28T07:00:18Z
- **Base snapshot:** snap_0196_adeae94f_479ce782
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0336_lb_cheap_eviction_first_final_output`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0336_lb_cheap_eviction_first_final_output/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0336_lb_cheap_eviction_first_final_output/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0336_lb_cheap_eviction_first_final_output/work`

## Assigned Single-Lever Task
Propose and test one mathematical mechanism outside this lane's four registered methods. Read the four completed experiments and previous open proposals below. Consult PRIOR_ART.md if a related result could supply the mechanism. Before the probe, write work/APPROACH.md with TITLE and MECHANISM lines identifying a specific hypothesis and how it differs from each relevant prior approach. State a cheap test that can refute it, run it, and report a concrete result and NEXT LEVER. A seed or parameter change alone repeats the same mechanism.

## Selected approach
Open research in lb cheap eviction (`open_lb_cheap_eviction_0336`)

Selection reason — All 4 methods returned unsuccessful results at lb_score 448. Fund one new hypothesis.

Completed methods on this bound:
#286 Nested four- and nine-cell residency (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0286_lb_cheap_eviction_first_final_output/REPORT.md
RESULT Lean checks that at most two exits can lie above cell 25 when the total above-25 reads are at most ten. The integer probe excludes the three-high-exit branch of all 21 screened cost-448 rows. All 21 still admit a branch with fewer high exits.
DID NOT WORK Original-input read charges alone excluded no full row. The three-high-exit exclusion still leaves the two-high-exit and lower cases.
NEXT LEVER In the two-high-exit case, track the one extra operand address through the first prefix multiplication and the two completed output reductions.
#297 Disjoint finalization intervals (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0297_lb_cheap_eviction_first_final_output/REPORT.md
RESULT Lean checks sharper entrance inequalities for every pair of permanent-output writes. The local locked gate reports [448,665], and all 21 screened cost-448 rows still have unpenalized witnesses.
DID NOT WORK The unpenalized shared-spend search excludes 0/21 rows. Requiring one lost slot per partition and the four cheap writes last rules out (Q4,N4+M4)=(1,42),(2,39),(3,36) in the before/after search, covering the penalized branches of 14/21 rows. The three searches exhausted 20,469,153, 23,381,625 and 200,438,975 states respectively. The after-only sear
NEXT LEVER Prove the before-write entrance-rank bound with the repeat loss, then test whether a high input with no original nonmultiplication read is forced at the tight pair.
#314 Last read before overwrite (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0314_lb_cheap_eviction_first_final_output/REPORT.md
RESULT The first still-needed cheap overwrite does not force an expensive read, even at cap 4 with no exact copy left. Lean checks a conditional bound by the rank of recovered linear directions. The cached locked gate reports [448,665].
DID NOT WORK The first relocation in the cap-4 control aliased a later write to address 43 and failed the degree check. Moving just the original version fixed it. At cap 25 the 1038 witness has three high nonmultiplication reads between first displacement and last use, all outside that value's cone. The rank screen retains 21/21 cost-448 rows at rank zero. At c
NEXT LEVER Test whether the single pre-pivot read allowed above address 16 can lie in the linear recovery cone while also serving the first cheap overwrite in every surviving tight row.
#323 Abstract residency automaton (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0323_lb_cheap_eviction_first_final_output/REPORT.md
RESULT All 21 screened minimum rows admit ordered original-version residency paths at exact cost 448. The cached locked gate reports [448,665].
DID NOT WORK All 21 old paths fail the original first-read audit. The initial explicit-capture template overspent nonmultiplication reads on all rows. Merging captures with restores found 18/21 under the first layout. Replacing exit address 9 with 16 freed a low-tier operand through the final writes and recovered the other three rows.
NEXT LEVER Carry recovered linear identities through the same ordered path to the actual rank-loss boundary.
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
2026-11-28T06:15:10Z | attempt=0314 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The first still-needed cheap overwrite does not force an expensive read, even at cap 4 with no exact copy left. Lean checks a conditional bound by the rank of r
2026-11-28T06:55:13Z | attempt=0323 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=All 21 screened minimum rows admit ordered original-version residency paths at exact cost 448. The cached locked gate reports [448,665].
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [448, 665]. Latest KEEP was attempt 196 in lb_minimizers at frozen snapshot snap_0196_adeae94f_479ce782.
Read the accepted contribution in attempts/attempt_0196_lb_minimizers_parallel_character_replay/REPORT.md.
Use 336 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0323, harness decision REJECT_NO_GAIN, report attempts/attempt_0323_lb_cheap_eviction_first_final_output/REPORT.md
RESULT All 21 screened minimum rows admit ordered original-version residency paths at exact cost 448. The cached locked gate reports [448,665].
DID NOT WORK All 21 old paths fail the original first-read audit. The initial explicit-capture template overspent nonmultiplication reads on all rows. Merging captures with restores found 18/21 under the first layout. Replacing exit address 9 with 16 freed a low-tier operand through the final writes and recovered the other three rows.
NEXT LEVER Carry recovered linear identities through the same ordered path to the actual rank-loss boundary.

Attempt 0314, harness decision REJECT_NO_GAIN, report attempts/attempt_0314_lb_cheap_eviction_first_final_output/REPORT.md
RESULT The first still-needed cheap overwrite does not force an expensive read, even at cap 4 with no exact copy left. Lean checks a conditional bound by the rank of recovered linear directions. The cached locked gate reports [448,665].
DID NOT WORK The first relocation in the cap-4 control aliased a later write to address 43 and failed the degree check. Moving just the original version fixed it. At cap 25 the 1038 witness has three high nonmultiplication reads between first displacement and last use, all outside that value's cone. The rank screen retains 21/21 cost-448 rows at rank zero. At cap 25 it retains 0/21 if rank one is required before the pivot. At cap 16 it retains 0/21 for rank two, or for rank one with a pivot destination above 16.
NEXT LEVER Test whether the single pre-pivot read allowed above address 16 can lie in the linear recovery cone while also serving the first cheap overwrite in every surviving tight row.

Attempt 0297, harness decision REJECT_NO_GAIN, report attempts/attempt_0297_lb_cheap_eviction_first_final_output/REPORT.md
RESULT Lean checks sharper entrance inequalities for every pair of permanent-output writes. The local locked gate reports [448,665], and all 21 screened cost-448 rows still have unpenalized witnesses.
DID NOT WORK The unpenalized shared-spend search excludes 0/21 rows. Requiring one lost slot per partition and the four cheap writes last rules out (Q4,N4+M4)=(1,42),(2,39),(3,36) in the before/after search, covering the penalized branches of 14/21 rows. The three searches exhausted 20,469,153, 23,381,625 and 200,438,975 states respectively. The after-only search admits the first two classes and timed out after 80 seconds for the third.
NEXT LEVER Prove the before-write entrance-rank bound with the repeat loss, then test whether a high input with no original nonmultiplication read is forced at the tight pair.
