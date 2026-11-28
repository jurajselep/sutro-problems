# Attempt 0226 — Lane `lb_minimizers` (`extremal_counts`)

- **Created:** 2026-11-28T02:23:08Z
- **Base snapshot:** snap_0196_adeae94f_479ce782
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0226_lb_minimizers_extremal_counts`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0226_lb_minimizers_extremal_counts/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0226_lb_minimizers_extremal_counts/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0226_lb_minimizers_extremal_counts/work`

## Assigned Single-Lever Task
Use the complete current integer tuples. Read the latest measured bet and attempt 165 for the conditional graph exclusions at cost 447. Join independently proved premises on one trace, then emit a checked arithmetic certificate or a precise surviving tuple.

## Selected approach
Exclude a complete minimum signature (`extremal_signature`)

Selection reason — Attempt 212 used same_trace_join and ended REJECT_NO_GAIN. Switch to extremal_signature, tried 0 times at lb_score 448 and 0 times across decided experiments.

From swarm_4x4, `scripts/extremal-scan joint-reserve count 448 --frequent-surplus` counts the 14-counter tuples under the selected operand and read-tier constraints. Use cases for a small result. Include any newer proved cuts in your probe.

The latest native lower-bound experiment for this proof is /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0219_lb_native_frontier_character_groups/work/frontier.json. Its surviving direction counts are hypotheses for the next proof.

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
2026-11-28T00:52:57Z | attempt=0146 | lane=lb_minimizers | slug=near_saturation_cost_certificate | ctrl=445 | cand=447 | eval=v1.0.0 | decision=KEEP | snapshot=snap_0146_adeae94f_3968f706 | bounds=[447, 665] | note=Pinned Lean 4.36 checks a lower bound of 447 on the Sutro weighted read cost of every valid 4x4 matmul program. The independent evaluator controls promotion.
2026-11-28T00:56:03Z | attempt=0148 | lane=lb_minimizers | slug=frequent_surplus_native | decision=REJECT_UNCHANGED | reason=Frozen lb proposal is byte-identical to snap_0100_adeae94f_cd402534. Scoring skipped.
2026-11-28T00:58:37Z | attempt=0131 | lane=lb_minimizers | slug=rank_one_pair_integration | ctrl=447 | cand=444 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The unconditional Lean lower bound rises from 443 to 444. Every valid program of cost at most 443 would saturate the operand-incidence bound with more direction
2026-11-28T01:03:46Z | attempt=0160 | lane=lb_minimizers | slug=extremal_counts | ctrl=447 | cand=444 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The cached integer scan finds zero cost-at-most-444 rows with strict incidence applied at both tiers.
2026-11-28T01:14:30Z | attempt=0166 | lane=lb_minimizers | slug=independent_exception_catalogue | decision=REJECT_UNCHANGED | reason=Frozen lb proposal is byte-identical to snap_0143_adeae94f_1271ba8f. Scoring skipped.
2026-11-28T01:48:56Z | attempt=0186 | lane=lb_minimizers | slug=extremal_counts | ctrl=447 | cand=447 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The disjoint-band model has minimum 447. It lifts 20 of 23 rows after the proved small-product visibility cut, excluding three rows when original-input obligati
2026-11-28T01:55:56Z | attempt=0190 | lane=lb_minimizers | slug=five_physical_families | decision=REJECT_GATE | reason=.py", line 2155, in _communicate     self._check_timeout(endtime, orig_timeout, stdout, stderr)     ~~~~~~~~~~~~~~~~~~~^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^   File "/home/mnau/.local/share/uv/python/cpython-3.13.14-linux-x86_64-gnu/lib/python3.13/subprocess.py", line 1269, in _check_timeout     raise TimeoutExpired(     ...<2 lines>...             stderr=b''.join(stderr_seq) if stderr_seq else None) subprocess.TimeoutExpired: Command '['lake', 'build', 'Matmul4x4']' timed out after 120 seconds
2026-11-28T02:04:04Z | attempt=0196 | lane=lb_minimizers | slug=parallel_character_replay | ctrl=447 | cand=448 | eval=v1.0.0 | decision=KEEP | snapshot=snap_0196_adeae94f_479ce782 | bounds=[448, 665] | note=A clean build of the complete 448 proof and the frozen 665 program finished in 84.77 seconds across 188 jobs. The original build of the 448 supporting modules t
2026-11-28T02:19:35Z | attempt=0212 | lane=lb_minimizers | slug=extremal_counts | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Clean pinned Lean proves cost ≥448, a one-point gain over frozen 447. The locked checker reports [448,665], gap 217, and axioms_ok=true.
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [448, 665]. Latest KEEP was attempt 196 in lb_minimizers at frozen snapshot snap_0196_adeae94f_479ce782.
Read the accepted contribution in attempts/attempt_0196_lb_minimizers_parallel_character_replay/REPORT.md.
Use 226 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0212, harness decision REJECT_NO_GAIN, report attempts/attempt_0212_lb_minimizers_extremal_counts/REPORT.md
RESULT Clean pinned Lean proves cost ≥448, a one-point gain over frozen 447. The locked checker reports [448,665], gap 217, and axioms_ok=true.
DID NOT WORK Attempt 180 by itself leaves ten cost-447 rows. At cap 448 the joined screen retains 13 of the 21 previously screened read rows across four physical families, with 24 of 45 peer profiles retained. An inline omega proof failed to connect the counter expressions; the final proof uses a separately checked scalar lemma with explicit trace arguments.
NEXT LEVER Test the four surviving cap-448 families with the physical Walsh endpoint bounds and certify coverage of the relevant character masks.

Attempt 0196, harness decision KEEP, report attempts/attempt_0196_lb_minimizers_parallel_character_replay/REPORT.md
RESULT A clean build of the complete 448 proof and the frozen 665 program finished in 84.77 seconds across 188 jobs. The original build of the 448 supporting modules took 124.96 seconds on this host under concurrent use.
DID NOT WORK The original dependency chain serialized the finite lookup and the graph semantics. A full replay of the supporting modules alone took over 120 seconds under concurrent load.
NEXT LEVER Check the thirty-leaf family at cost 448 against all invertible output matrices and replay the resulting inequalities on the actual program.

Attempt 0190, harness decision REJECT_GATE, report attempts/attempt_0190_lb_minimizers_five_physical_families/REPORT.md
RESULT The candidate proves weighted read cost at least 448 for every valid Sutro 4×4 matrix multiplication. The integrated universal theorem passed a local Lean check. The independent evaluator decides promotion.
DID NOT WORK The tier inequalities admitted 23 scalar rows at 447. Counting possible operand directions separately for each matrix left five physical families. Linking the same endpoints, tags and failed leaves across matrices excludes those cases.
NEXT LEVER Test whether matching tags on both ends of every physical product excludes the 21 native-screen survivors at cost 448, then formalize any sound exclusion.
