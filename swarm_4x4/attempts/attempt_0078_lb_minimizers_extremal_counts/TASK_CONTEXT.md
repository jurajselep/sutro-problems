# Attempt 0078 — Lane `lb_minimizers` (`extremal_counts`)

- **Created:** 2026-11-27T22:41:48Z
- **Base snapshot:** snap_0070_adeae94f_684dbab9
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0078_lb_minimizers_extremal_counts`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0078_lb_minimizers_extremal_counts/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0078_lb_minimizers_extremal_counts/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0078_lb_minimizers_extremal_counts/work`

## Assigned Single-Lever Task
Read the frozen LowerBound.lean and screen the current minimum with the resident Rust counter. Inspect the latest completed reports from two different lower-bound lanes, including ties, for proved inequalities that apply to the same trace. Test one combination in the independent integer model. If it improves the bound, copy the identified proofs into your private candidate, build the complete Lean theorem and submit it to the harness. Otherwise record a surviving minimum and the hypotheses it satisfies.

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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [437, 665]. Latest KEEP was attempt 70 in lb_minimizers at frozen snapshot snap_0070_adeae94f_684dbab9.
Read the accepted contribution in attempts/attempt_0070_lb_minimizers_extremal_counts/REPORT.md.
Use 78 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Start with the most recent actionable NEXT LEVER below that is still open at this snapshot. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0070, harness decision KEEP, report attempts/attempt_0070_lb_minimizers_extremal_counts/REPORT.md
RESULT The independent integer model raises the minimum from 436 to 437 when the frozen paired-cover constraints and the proved eight-read floor above address 25 are imposed on the same trace. The complete locked Lean check verifies LB 437, UB 665, gap 228 and axioms_ok=true.
DID NOT WORK The legacy Rust cases frontend rejects --copy-charge. The two seventh-write cuts remove the same eight cap-436 rows and give no bound gain, so they were kept in the experiment only. The initial Lean overlay lacked LoomisWhitney.olean in its first package directory; the retry populates one complete private package from the frozen cache.
NEXT LEVER Couple the eighth read above address 25 with pre- and post-cut reads in the sixteen-cell arrival bound at cap 437.

Attempt 0063, harness decision REJECT_NO_GAIN, report attempts/attempt_0063_lb_minimizers_extremal_counts/REPORT.md
RESULT The complete Lean theorem raises the universal lower bound from 433 to 434. The private locked gate with the frozen 666 witness reports [434,666], gap 232, axioms_ok=true.
DID NOT WORK The shared clean-basis budget alone leaves 142 frozen-scalar rows at 433. The explicit tier extension leaves 123 projected frozen-coordinate rows at 433. It lacks the chronology used in the new cut.
NEXT LEVER At cap 434, couple the now-required eighth read above 25 to the prefix and suffix reads in the sixteen-cell arrival cut.

Attempt 0045, harness decision KEEP, report attempts/attempt_0045_lb_minimizers_extremal_counts/REPORT.md
RESULT The full Lean theorem raises the unconditional floor from 430 to 431. The original locked gate reports [431,667], gap 236, axioms_ok=true.
DID NOT WORK --saturation returns zero at 430, but still lacks a program-level proof. The initial cached Lean overlay found a missing LoomisWhitney.olean, then an older CheapScan interface; a later cached pass also found an older FourUse interface. The first scalar proof using omega timed out after 60 seconds in the trace probe. The verified pass uses snapshot-built dependencies, eliminates M9 from the scalar cut, and closes its branches with grind.
NEXT LEVER Inspect the three Q4 reads in the surviving 40-product assignment at 431 and test whether their lifetimes can satisfy the four-cell arrival constraints.
