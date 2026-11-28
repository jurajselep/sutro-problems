# Attempt 0463 — Lane `lb_cheap_eviction` (`first_final_output`)

- **Created:** 2026-11-28T12:16:30Z
- **Base snapshot:** snap_0196_adeae94f_479ce782
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0463_lb_cheap_eviction_first_final_output`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0463_lb_cheap_eviction_first_final_output/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0463_lb_cheap_eviction_first_final_output/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0463_lb_cheap_eviction_first_final_output/work`

## Assigned Single-Lever Task
Propose and test one mathematical mechanism outside this lane's four registered methods. Read the four completed experiments and previous open proposals below. Consult PRIOR_ART.md if a related result could supply the mechanism. Before the probe, write work/APPROACH.md with TITLE and MECHANISM lines identifying a specific hypothesis and how it differs from each relevant prior approach. State a cheap test that can refute it, run it, and report a concrete result and NEXT LEVER. A seed or parameter change alone repeats the same mechanism.

## Selected approach
Open research in lb cheap eviction (`open_lb_cheap_eviction_0463`)

Selection reason — All 4 methods returned unsuccessful results at lb_score 448. Fund one new hypothesis.

Completed methods on this bound:
#413 Nested four- and nine-cell residency (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0413_lb_cheap_eviction_first_final_output/REPORT.md
RESULT Lean checks a typed common-cut capacity and read inequality for cells 1–4 and 5–9. All 21 cost-448 rows survive, but only 4/21 survive the one-high-exit branch with a prefix quadratic read, a resident quadratic operand and the pivot destination all in 5–9. The cached gate reports [448,665].
DID NOT WORK The typed counts retain all 840 zero-high-exit and all 504 one-high-exit (row, permanent counts, pivot band) profiles. Requiring only a prefix quadratic read in 5–9 leaves 18/21 rows with a pivot above four. Requiring a resident quadratic operand there too reduces that branch to 4/21, all with three quadratic reads above four. The unrestricted boun
NEXT LEVER Derive a forced placement or spill for the prefix quadratic source at the last multiplication feeding the permanent high output.
#424 Disjoint finalization intervals (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0424_lb_cheap_eviction_first_final_output/REPORT.md
RESULT Lean checks an additive, label-sensitive bound on high quadratic-free reads at any two permanent output writes. All 33,405 exit selections across 21 cost-448 histories violate it at the (7,12) pair above cell four, even with arbitrary labels, hybrid operands, and cross-tier operand relocation under the original high-linear and high-quadratic budget
DID NOT WORK The previous untyped floor excluded only 16/21 supplied histories above cell 25. Deduplicating high quadratic ports adds no exclusions after typing on the original histories. Cross-tier relocation with unrestricted high quadratic reads leaves 33,405, 19,397, 17,901 and 17,901 exit selections at the four thresholds. Restoring the high quadratic budg
NEXT LEVER Change the typed write chronology under the cap-448 counters and impose the common (7,12) budget above cell four during search.
#438 Last read before overwrite (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0438_lb_cheap_eviction_first_final_output/REPORT.md
RESULT A Lean-verified cost-1059 trace refutes a forced expensive read from the first still-needed cheap overwrite at cap 25. It uses zero reads above 25 through the last encoded use. All 13 expensive reads through exit are unchanged when the displaced input is removed from the post-overwrite state. The cached gate reports [448,665].
DID NOT WORK Placing the correction product after the encoded product aliased reused operands and failed the degree-two check. Moving the correction first fixes that. The unpruned relay costs 1116 and the direct permanent encoding costs 1105. No bound above 448 follows.
NEXT LEVER At the saturated cap-25 pivot, try to find a separating pair of suffix states agreeing on cheap entry values and the already charged high entry versions.
#450 Abstract residency automaton (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0450_lb_cheap_eviction_first_final_output/REPORT.md
RESULT Lean checks an ordered rank/residency projection and a tier-one scan. All 21 supplied cost-448 tier skeletons end at two rank units at address 1, which needs four as an exit. The cached locked gate reports [448,665].
DID NOT WORK Forty-two seed-450 adjacent-swap variants of those seven skeletons were infeasible. With the supplied exit tier quotas, the untyped model can finalize at most 15 outputs in three rows and 14 in eighteen. An initial OR-Tools negative-index lookup read the lower domain endpoint and incorrectly rejected the 665 control. Explicit bounds corrected it.
NEXT LEVER Generate fresh tier skeletons from the same counters with the tier-one terminal condition enforced during search.
Earlier open proposals:
#274 Full-output contraction at the saturated rank-loss cut (REJECT_NO_GAIN). NEXT LEVER Use the forced rank-one separator to identify the four opposite-matrix contractions that must survive before the pivot, then test their reads against the prefix budget above address 16.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0274_lb_cheap_eviction_first_final_output/REPORT.md
#336 One-touch input derivative rank (REJECT_NO_GAIN). NEXT LEVER Require four output-live multiplication gates reachable from each one-touch capture before its last linear carrier disappears, and regenerate the 21 rows with the constraint.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0336_lb_cheap_eviction_first_final_output/REPORT.md
#403 Backward product-tag code versus the full output rank spectrum (REJECT_NO_GAIN). NEXT LEVER Derive a read-budget charge for versions with multiple quadratic consumers whose backward tags reach more than one output, then apply it when generating new cost-448 routings.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0403_lb_cheap_eviction_first_final_output/REPORT.md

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
2026-11-28T07:16:02Z | attempt=0336 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=448 | cand=448 | eval=v1.0.0 | approach=open_lb_cheap_eviction_0336 | decision=REJECT_NO_GAIN | note=The one-touch derivative-rank test excludes all 21 supplied cost-448 paths and every tested rerouting that changes only their one-touch capture destinations. Th
2026-11-28T07:50:13Z | attempt=0349 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean proves that a valid program with ten total reads above cell 25 can have at most one exit there. This excludes the two-high-exit branch in 21/21 screened co
2026-11-28T08:41:14Z | attempt=0363 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean checks shape-sensitive rank budgets and an additive high-linear-read floor for every pair of permanent writes. With fixed output and quadratic-read chronol
2026-11-28T09:09:26Z | attempt=0378 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The first still-needed cheap quadratic overwrite does not force an expensive read through its last exact use. At cap 25 the cost-1081 control retains 13 high re
2026-11-28T09:48:32Z | attempt=0389 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The ordered quadratic-ancestry automaton rejects 21/21 supplied cost-448 histories with fixed write destinations, even after arbitrary same-tier operand relocat
2026-11-28T10:08:38Z | attempt=0403 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=448 | cand=448 | eval=v1.0.0 | approach=open_lb_cheap_eviction_0403 | decision=REJECT_NO_GAIN | note=Backward product-tag ranks exclude all 21 supplied cost-448 routings. Eighteen need at least nine arbitrary tag replacements. Eight suffice for the rank inequal
2026-11-28T10:38:09Z | attempt=0413 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean checks a typed common-cut capacity and read inequality for cells 1–4 and 5–9. All 21 cost-448 rows survive, but only 4/21 survive the one-high-exit branch 
2026-11-28T11:12:34Z | attempt=0424 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean checks an additive, label-sensitive bound on high quadratic-free reads at any two permanent output writes. All 33,405 exit selections across 21 cost-448 hi
2026-11-28T11:31:38Z | attempt=0438 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=A Lean-verified cost-1059 trace refutes a forced expensive read from the first still-needed cheap overwrite at cap 25. It uses zero reads above 25 through the l
2026-11-28T12:16:29Z | attempt=0450 | lane=lb_cheap_eviction | slug=first_final_output | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean checks an ordered rank/residency projection and a tier-one scan. All 21 supplied cost-448 tier skeletons end at two rank units at address 1, which needs fo
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [448, 665]. Latest KEEP was attempt 196 in lb_minimizers at frozen snapshot snap_0196_adeae94f_479ce782.
Read the accepted contribution in attempts/attempt_0196_lb_minimizers_parallel_character_replay/REPORT.md.
Use 463 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0450, harness decision REJECT_NO_GAIN, report attempts/attempt_0450_lb_cheap_eviction_first_final_output/REPORT.md
RESULT Lean checks an ordered rank/residency projection and a tier-one scan. All 21 supplied cost-448 tier skeletons end at two rank units at address 1, which needs four as an exit. The cached locked gate reports [448,665].
DID NOT WORK Forty-two seed-450 adjacent-swap variants of those seven skeletons were infeasible. With the supplied exit tier quotas, the untyped model can finalize at most 15 outputs in three rows and 14 in eighteen. An initial OR-Tools negative-index lookup read the lower domain endpoint and incorrectly rejected the 665 control. Explicit bounds corrected it.
NEXT LEVER Generate fresh tier skeletons from the same counters with the tier-one terminal condition enforced during search.

Attempt 0438, harness decision REJECT_NO_GAIN, report attempts/attempt_0438_lb_cheap_eviction_first_final_output/REPORT.md
RESULT A Lean-verified cost-1059 trace refutes a forced expensive read from the first still-needed cheap overwrite at cap 25. It uses zero reads above 25 through the last encoded use. All 13 expensive reads through exit are unchanged when the displaced input is removed from the post-overwrite state. The cached gate reports [448,665].
DID NOT WORK Placing the correction product after the encoded product aliased reused operands and failed the degree-two check. Moving the correction first fixes that. The unpruned relay costs 1116 and the direct permanent encoding costs 1105. No bound above 448 follows.
NEXT LEVER At the saturated cap-25 pivot, try to find a separating pair of suffix states agreeing on cheap entry values and the already charged high entry versions.

Attempt 0424, harness decision REJECT_NO_GAIN, report attempts/attempt_0424_lb_cheap_eviction_first_final_output/REPORT.md
RESULT Lean checks an additive, label-sensitive bound on high quadratic-free reads at any two permanent output writes. All 33,405 exit selections across 21 cost-448 histories violate it at the (7,12) pair above cell four, even with arbitrary labels, hybrid operands, and cross-tier operand relocation under the original high-linear and high-quadratic budgets.
DID NOT WORK The previous untyped floor excluded only 16/21 supplied histories above cell 25. Deduplicating high quadratic ports adds no exclusions after typing on the original histories. Cross-tier relocation with unrestricted high quadratic reads leaves 33,405, 19,397, 17,901 and 17,901 exit selections at the four thresholds. Restoring the high quadratic budget leaves zero above four and the same survivor counts at 9, 16 and 25. The supplementary clean build timed out at 120 seconds before the gate.
NEXT LEVER Change the typed write chronology under the cap-448 counters and impose the common (7,12) budget above cell four during search.
