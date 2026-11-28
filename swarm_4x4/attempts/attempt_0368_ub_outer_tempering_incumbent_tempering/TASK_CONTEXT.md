# Attempt 0368 — Lane `ub_outer_tempering` (`incumbent_tempering`)

- **Created:** 2026-11-28T08:07:01Z
- **Base snapshot:** snap_0196_adeae94f_479ce782
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0368_ub_outer_tempering_incumbent_tempering`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0368_ub_outer_tempering_incumbent_tempering/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0368_ub_outer_tempering_incumbent_tempering/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0368_ub_outer_tempering_incumbent_tempering/work`

## Assigned Single-Lever Task
Propose and test one mathematical mechanism outside this lane's four registered methods. Read the four completed experiments and previous open proposals below. Consult PRIOR_ART.md if a related result could supply the mechanism. Before the probe, write work/APPROACH.md with TITLE and MECHANISM lines identifying a specific hypothesis and how it differs from each relevant prior approach. State a cheap test that can refute it, run it, and report a concrete result and NEXT LEVER. A seed or parameter change alone repeats the same mechanism.

## Selected approach
Open research in ub outer tempering (`open_ub_outer_tempering_0368`)

Selection reason — All 4 methods returned unsuccessful results at ub_score 665. Fund one new hypothesis.

Completed methods on this bound:
#315 Replace a classical tile (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0315_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best one-tile proposal scores 716 versus incumbent 665, a net increase of 51 read-cost units. The first probe scored 801 (+136). Multiplications fell from 64 to 63.
DID NOT WORK Product anchoring scored 801. Signed operand-tree sweeps reached 730 and 749 over 3,444 and 2,003 traces. Linked-gap placement reached 726 and 728 on those leads. Joint output factoring held 728 and 720 over 2,175 and 921 traces. The basis-shear sweep reached 753 over 1,842 traces. Initial shear and historical output probes hit SSA identifier colli
NEXT LEVER Search for a different four-product tile partial whose alternative parent can also shorten a neighboring exterior accumulator's live range.
#328 Bridge ties between schedules (REJECT_UNCHANGED) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0328_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best verified score 665. The search found equal-cost compound paths from the incumbent and alternate roots, with no strict exit. Across runs, the audited graph has 373 arithmetic orders and 359 directed edges from 420 distinct scored IRs. The candidate matches the frozen incumbent byte for byte.
DID NOT WORK The first handoff stayed at 665 and found only two alternate physical realizations. The different-value capture replacement stayed at 665 over 6,900 sampled edits. Cross-boundary paired transpositions stayed at 665 over 18,200 sampled edits.
NEXT LEVER Keep a second physical realization only when its boundary capture and consumer fanout differ, then search the paired-tree graph for a cheaper handoff.
#339 Exact large-neighborhood scheduling (REJECT_UNCHANGED) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0339_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best canonical score 665, equal to the incumbent. Five distinct variants also scored 665. candidate/best_4x4.ir matches the frozen control.
DID NOT WORK At cap 664 all eleven tier-one frontier branches (ten possible owners plus empty) were INFEASIBLE with only [82,92) movable and the two selected reduction trees. Fixed multiplication order, the strictly separated last-two B packets, the restricted terminal schedules, the packed middle interval with original output tiers, and the one-unit promotion 
NEXT LEVER Join two exact subwindow solves at the A13 capture on the complete four-cheapest-address residency and remaining consumer sets, including both replicas of A13.
#353 Transposed arithmetic trace (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0353_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT The canonically checked A-leg adjoint scores 665, tying the frozen incumbent. The first exact-colored tile scored 812 and the first canonical checkpoint scored 727.
DID NOT WORK Rectangular wavefront scheduling reached 692 in 2,837 probes. Native wavefront refinement reached 682 across 16,906,660 valid proposals. The paired packet enumeration reached 666 in 3,971 allocation probes. The forced terminal route sweep excluded 665 in 490 LP neighborhoods around the 666 witness. Paired copy-tree regeneration held 665 across 9,92
NEXT LEVER Couple the B[3,2] relay and both neighboring B capture times to product exchanges while permitting an earlier pre-seam partial sum to change tiers.
Earlier open proposals:
#134 Elementary inner-panel shear across the incumbent's staging cuts (REJECT_UNCHANGED). NEXT LEVER Test a three-coordinate triangular shear that reuses one compensating source across two transformed panels, with both form captures aligned to a complete staging-copy consumer group.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0134_ub_outer_tempering_incumbent_tempering/REPORT.md
#242 Output partial-sum sharing via elementary row and column encoding (REJECT_UNCHANGED). NEXT LEVER Probe a 4-by-2-by-3 quadratic Winograd rectangle across the k=0 and k=3 staging panels, using each B-side correction in all four row reductions so the cancellation serves products that a classical copy cannot recover.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0242_ub_outer_tempering_incumbent_tempering/REPORT.md
#300 Shared same-matrix correction products across separated inner panels (REJECT_NO_GAIN). NEXT LEVER Apply a two-axis output difference to cancel row and column corrections together. Compute the anchor row and column classically, then exact-color the mixed-product differences and interior reconstruction across the same panel seam.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0300_ub_outer_tempering_incumbent_tempering/REPORT.md

## Shared Memory Files to Read First
1. `/home/mnau/Projects/sutro-problems/swarm_4x4/CONTRACT.md`
2. `/home/mnau/Projects/sutro-problems/swarm_4x4/BRIEF.md`
3. `/home/mnau/Projects/sutro-problems/swarm_4x4/GAPS.md`
4. `/home/mnau/Projects/sutro-problems/swarm_4x4/BETS.md`
5. `/home/mnau/Projects/sutro-problems/swarm_4x4/DEAD_ENDS.md`
6. `/home/mnau/Projects/sutro-problems/swarm_4x4/PRIOR_ART.md`

## Last 50 Attempts in Lane `ub_outer_tempering`
```text
2026-11-27T20:20:55Z | attempt=0048 | lane=ub_outer_tempering | slug=outer_667_tempering | ctrl=667 | cand=666 | eval=v1.0.0 | decision=KEEP | snapshot=snap_0048_ee3356cc_4a5b4db6 | bounds=[430, 666] | note=Goal reached. candidate/best_4x4.ir scores 666 with 64 mul, 48 add, 24 copy and maximum address 44. SHA-256 ee3356ccb878f9005b17f5b3c8f11fb160abe9cf62f751fc2fa6
2026-11-27T22:21:32Z | attempt=0062 | lane=ub_outer_tempering | slug=incumbent_tempering | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=candidate/best_4x4.ir scores 665, one unit below the frozen 666. Seed 6201 reached 665 at 26.1003 s.
2026-11-27T22:36:36Z | attempt=0065 | lane=ub_outer_tempering | slug=incumbent_tempering | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-27T22:55:57Z | attempt=0075 | lane=ub_outer_tempering | slug=incumbent_tempering | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-27T23:14:34Z | attempt=0084 | lane=ub_outer_tempering | slug=incumbent_tempering | ctrl=665 | cand=720 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Best checked one-tile proposal scores 720 versus incumbent 665, a net increase of 55 read-cost units. The first probe scored 744 (+79). Multiplications fell fro
2026-11-27T23:25:47Z | attempt=0097 | lane=ub_outer_tempering | slug=incumbent_tempering | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-27T23:48:52Z | attempt=0105 | lane=ub_outer_tempering | slug=incumbent_tempering | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T00:11:37Z | attempt=0117 | lane=ub_outer_tempering | slug=incumbent_tempering | ctrl=665 | cand=669 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Best canonical score is 669, four units above the frozen 665. The first complete adjoint scored 787.
2026-11-28T00:32:07Z | attempt=0134 | lane=ub_outer_tempering | slug=incumbent_tempering | approach=open_ub_outer_tempering_0134 | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T01:11:46Z | attempt=0158 | lane=ub_outer_tempering | slug=incumbent_tempering | ctrl=665 | cand=722 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Best one-tile proposal costs 722 versus incumbent 665, a net increase of 57 read-cost units. The first probe scored 804 (+139). Multiplications fell from 64 to 
2026-11-28T01:48:56Z | attempt=0183 | lane=ub_outer_tempering | slug=incumbent_tempering | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T02:11:06Z | attempt=0210 | lane=ub_outer_tempering | slug=incumbent_tempering | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T02:57:41Z | attempt=0228 | lane=ub_outer_tempering | slug=incumbent_tempering | ctrl=665 | cand=669 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The best A/output adjoint scored 669, four units above the frozen 665. The first complete adjoint scored 690.
2026-11-28T03:05:41Z | attempt=0242 | lane=ub_outer_tempering | slug=incumbent_tempering | approach=open_ub_outer_tempering_0242 | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T03:56:18Z | attempt=0253 | lane=ub_outer_tempering | slug=incumbent_tempering | ctrl=665 | cand=727 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Best new one-tile proposal scores 727 versus incumbent 665, a net increase of 62 read-cost units. The first probe scored 740 (+75). Multiplications fell from 64
2026-11-28T04:26:28Z | attempt=0265 | lane=ub_outer_tempering | slug=incumbent_tempering | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T04:47:49Z | attempt=0276 | lane=ub_outer_tempering | slug=incumbent_tempering | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T05:17:33Z | attempt=0288 | lane=ub_outer_tempering | slug=incumbent_tempering | ctrl=665 | cand=666 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Best canonically checked adjoint with changed copy-to-reader edges scores 666 against the frozen 665. The first full adjoint scored 759. A distinct arithmetic t
2026-11-28T05:47:30Z | attempt=0300 | lane=ub_outer_tempering | slug=incumbent_tempering | ctrl=665 | cand=777 | eval=v1.0.0 | approach=open_ub_outer_tempering_0300 | decision=REJECT_NO_GAIN | note=Best mixed proposal scored 777 versus the frozen 665. The targeted k=0,3 four-row rectangle improved from 879 to 874 after retiming, with 59 multiplications.
2026-11-28T06:25:31Z | attempt=0315 | lane=ub_outer_tempering | slug=incumbent_tempering | ctrl=665 | cand=716 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Best one-tile proposal scores 716 versus incumbent 665, a net increase of 51 read-cost units. The first probe scored 801 (+136). Multiplications fell from 64 to
2026-11-28T07:00:18Z | attempt=0328 | lane=ub_outer_tempering | slug=incumbent_tempering | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T07:31:14Z | attempt=0339 | lane=ub_outer_tempering | slug=incumbent_tempering | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T08:07:01Z | attempt=0353 | lane=ub_outer_tempering | slug=incumbent_tempering | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The canonically checked A-leg adjoint scores 665, tying the frozen incumbent. The first exact-colored tile scored 812 and the first canonical checkpoint scored 
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [448, 665]. Latest KEEP was attempt 196 in lb_minimizers at frozen snapshot snap_0196_adeae94f_479ce782.
Read the accepted contribution in attempts/attempt_0196_lb_minimizers_parallel_character_replay/REPORT.md.
Use 368 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0353, harness decision REJECT_NO_GAIN, report attempts/attempt_0353_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT The canonically checked A-leg adjoint scores 665, tying the frozen incumbent. The first exact-colored tile scored 812 and the first canonical checkpoint scored 727.
DID NOT WORK Rectangular wavefront scheduling reached 692 in 2,837 probes. Native wavefront refinement reached 682 across 16,906,660 valid proposals. The paired packet enumeration reached 666 in 3,971 allocation probes. The forced terminal route sweep excluded 665 in 490 LP neighborhoods around the 666 witness. Paired copy-tree regeneration held 665 across 9,929,112 valid proposals. A global fixed-product template MIP timed out at cap 664 with no witness and LP bound 662.744444444445. The 144 seam template LPs excluded cap 664 and the neutral-path search held 665 across 1,321 allocations. CP-SAT on the last 40 operations returned UNKNOWN at cap 664 with bound 618. A separate canonical full-mode clean Lake build timed out at 120 seconds. The generic cache held an older lower-bound artifact, so the successful locked gate replay used attempt 196’s source-matched cache. Fixed-trace replica comparison ini
NEXT LEVER Couple the B[3,2] relay and both neighboring B capture times to product exchanges while permitting an earlier pre-seam partial sum to change tiers.

Attempt 0339, harness decision REJECT_UNCHANGED, report attempts/attempt_0339_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best canonical score 665, equal to the incumbent. Five distinct variants also scored 665. candidate/best_4x4.ir matches the frozen control.
DID NOT WORK At cap 664 all eleven tier-one frontier branches (ten possible owners plus empty) were INFEASIBLE with only [82,92) movable and the two selected reduction trees. Fixed multiplication order, the strictly separated last-two B packets, the restricted terminal schedules, the packed middle interval with original output tiers, and the one-unit promotion plus no-exit-spill case were also INFEASIBLE.
NEXT LEVER Join two exact subwindow solves at the A13 capture on the complete four-cheapest-address residency and remaining consumer sets, including both replicas of A13.

Attempt 0328, harness decision REJECT_UNCHANGED, report attempts/attempt_0328_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best verified score 665. The search found equal-cost compound paths from the incumbent and alternate roots, with no strict exit. Across runs, the audited graph has 373 arithmetic orders and 359 directed edges from 420 distinct scored IRs. The candidate matches the frozen incumbent byte for byte.
DID NOT WORK The first handoff stayed at 665 and found only two alternate physical realizations. The different-value capture replacement stayed at 665 over 6,900 sampled edits. Cross-boundary paired transpositions stayed at 665 over 18,200 sampled edits.
NEXT LEVER Keep a second physical realization only when its boundary capture and consumer fanout differ, then search the paired-tree graph for a cheaper handoff.
