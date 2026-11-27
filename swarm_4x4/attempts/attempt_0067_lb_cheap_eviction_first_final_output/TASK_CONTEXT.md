# Attempt 0067 — Lane `lb_cheap_eviction` (`first_final_output`)

- **Created:** 2026-11-27T22:25:01Z
- **Base snapshot:** snap_0056_adeae94f_a2c20a9e
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0067_lb_cheap_eviction_first_final_output`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0067_lb_cheap_eviction_first_final_output/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0067_lb_cheap_eviction_first_final_output/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0067_lb_cheap_eviction_first_final_output/work`

## Assigned Single-Lever Task
Track the first permanently resident output and the next quadratic read above address four. Use the residency lemma from attempt 0035, then apply a specific additional cut to the surviving count rows and discharge it in Lean.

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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [436, 665]. Latest KEEP was attempt 56 in lb_operand_pairs at frozen snapshot snap_0056_adeae94f_a2c20a9e.
Read the accepted contribution in attempts/attempt_0056_lb_operand_pairs_four_cell_pairs/REPORT.md.
Use 67 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Start with the most recent actionable NEXT LEVER below that is still open at this snapshot. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0059, harness decision REJECT_NO_GAIN, report attempts/attempt_0059_lb_cheap_eviction_first_final_output/REPORT.md
RESULT Lean checks six possible four-cell count tuples at cost 433 and a new chronology-and-rank cut for their tight one-read cases. The local locked gate reports [433, 666].
DID NOT WORK The older cases frontend rejects the copy-charge flag. The joint relaxation still has cost-433 rows, including (28,8,2,12). The new rank and residency facts do not yet force another aggregate read.
NEXT LEVER Charge the high-rank import and the fully occupied cheap tier in the per-instruction quadratic potential to force an extra read.

Attempt 0049, harness decision REJECT_NO_GAIN, report attempts/attempt_0049_lb_cheap_eviction_first_final_output/REPORT.md
RESULT Lean excludes two of the seven projected count rows at cap 430. Five survive and the private locked gate reports [430, 667] with axioms_ok=true.
DID NOT WORK The cut eliminates the P=38 and P=39 projections with N4=28, M4=10, Q4=1, but permits P=38, N4=28, M4=11..15. Minimum-Q projection hides that M4=12..15 can also admit Q4=1 with one fewer expensive exit.
NEXT LEVER At the unique expensive quadratic read, identify the live partial output it supplies and test whether its rank forces another outside-four read or a late cheap multiplication.

Attempt 0035, harness decision REJECT_NO_GAIN, report attempts/attempt_0035_lb_cheap_eviction_first_final_output/REPORT.md
RESULT Candidate Lean lower bound 426, up from attempt 0032’s 425. The private locked gate reports [426, 667] and axioms_ok=true.
DID NOT WORK The spill inequality alone ties 425 at P=39, N4=28, M4=9, Q4=1, E4=12. The valid work/late_first_resident.ir scores 1526 and puts its only cheap exit in the final instruction, so a positive post-cut read count from first residence alone is false.
NEXT LEVER Retain the first resident output explicitly in the suffix span and derive a cut inequality conditional on its placement index and the number of cheap exits.
