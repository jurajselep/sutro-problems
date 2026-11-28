# Attempt 0134 — Lane `ub_outer_tempering` (`incumbent_tempering`)

- **Created:** 2026-11-28T00:11:38Z
- **Base snapshot:** snap_0100_adeae94f_cd402534
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0134_ub_outer_tempering_incumbent_tempering`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0134_ub_outer_tempering_incumbent_tempering/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0134_ub_outer_tempering_incumbent_tempering/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0134_ub_outer_tempering_incumbent_tempering/work`

## Assigned Single-Lever Task
Propose and test one mathematical mechanism outside this lane's four registered methods. Read the four completed experiments and previous open proposals below. Consult PRIOR_ART.md if a related result could supply the mechanism. Before the probe, write work/APPROACH.md with TITLE and MECHANISM lines identifying a specific hypothesis and how it differs from each relevant prior approach. State a cheap test that can refute it, run it, and report a concrete result and NEXT LEVER. A seed or parameter change alone repeats the same mechanism.

## Selected approach
Open research in ub outer tempering (`open_ub_outer_tempering_0134`)

Selection reason — All 4 methods returned unsuccessful results at ub_score 665. Fund one new hypothesis.

Completed methods on this bound:
#84 Replace a classical tile (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0084_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best checked one-tile proposal scores 720 versus incumbent 665, a net increase of 55 read-cost units. The first probe scored 744 (+79). Multiplications fell from 64 to 63.
DID NOT WORK Deadline placement scored 744. The static symmetry/shift sweep reached 740. Placement and alias annealing scored 737 and 735 for Winograd, and 757 and 751 for plain Strassen across the two tiles. Context CP-SAT reached 734 with bound 408. Output folding and local placement reached 736 and 728, both without a fold in the best trace. Native runs stay
NEXT LEVER Search for a rank-seven tile whose intermediate output sums can share an existing accumulator at a live cut.
#97 Bridge ties between schedules (REJECT_UNCHANGED) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0097_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best verified score 665. The neutral graph search found no cheaper exit. candidate/best_4x4.ir remains byte-identical to the frozen incumbent.
DID NOT WORK All four native searches tied 665. The short probe reached 18,612 orders through 293,508 legal proposals. The wider incumbent run reached 110,000 through 17,462,252. The alternate copy tie reached 420,000 through 7,014,043. The early-merge tie reached 115,084 through 3,506,850. The alternate roots shared zero orders in their saved graphs. Exact rep
NEXT LEVER Keep a second realization of a neutral order when tier-one occupancy at a staging cut differs, then test compound exits from both realizations.
#105 Exact large-neighborhood scheduling (REJECT_UNCHANGED) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0105_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best canonical score 665, equal to the incumbent. The candidate IR remains byte-identical to the frozen snapshot.
DID NOT WORK Fixed-route [109,131) proved optimum 665. At cap 664, [106,136) and [98,136) were INFEASIBLE with fixed or equivalent-copy routing. Fixed-route [88,136) and [76,136) were UNKNOWN with bounds 654 and 634. Route-enabled bounds were 654 and 630.
NEXT LEVER Enumerate cheap-address occupancies at the A[1,3] capture, then join exact half-window solves on their common boundary state.
#117 Transposed arithmetic trace (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0117_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best canonical score is 669, four units above the frozen 665. The first complete adjoint scored 787.
DID NOT WORK Bare forward/reverse eager and delayed balanced orders scored 787 and 837. The reverse native search reached 690. The 52-order panel sweep reached 692, native row repacking 685 and replica pricing 684. The 72-order mixed tile sweep reached 691. Reflected inner panels started at 698, seed 11702 reached 672, seed 11705 reached 670, and exact retiming
NEXT LEVER Jointly reroute two input stages across an adjoint panel boundary while allowing both adjacent output reductions to retime.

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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [443, 665]. Latest KEEP was attempt 100 in lb_quadratic_lifetimes at frozen snapshot snap_0100_adeae94f_cd402534.
Read the accepted contribution in attempts/attempt_0100_lb_quadratic_lifetimes_suffix_rank_separator/REPORT.md.
Use 134 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0117, harness decision REJECT_NO_GAIN, report attempts/attempt_0117_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best canonical score is 669, four units above the frozen 665. The first complete adjoint scored 787.
DID NOT WORK Bare forward/reverse eager and delayed balanced orders scored 787 and 837. The reverse native search reached 690. The 52-order panel sweep reached 692, native row repacking 685 and replica pricing 684. The 72-order mixed tile sweep reached 691. Reflected inner panels started at 698, seed 11702 reached 672, seed 11705 reached 670, and exact retiming reached 669 by changing output 11's reduction tree. Alternate retiming and restart reached 671. Whole-input rerouting from 674 tied 674. The fixed-arithmetic run from 669 tied 669 over 3,121,059 legal proposals. Extra-slot replica pricing excluded caps 671, 669 and 668 on the respective 672, 670 and 669 arithmetic orders. The opening window [0,21) excluded 668, and [105,136) returned UNKNOWN at 668 with bound 641.
NEXT LEVER Jointly reroute two input stages across an adjoint panel boundary while allowing both adjacent output reductions to retime.

Attempt 0105, harness decision REJECT_UNCHANGED, report attempts/attempt_0105_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best canonical score 665, equal to the incumbent. The candidate IR remains byte-identical to the frozen snapshot.
DID NOT WORK Fixed-route [109,131) proved optimum 665. At cap 664, [106,136) and [98,136) were INFEASIBLE with fixed or equivalent-copy routing. Fixed-route [88,136) and [76,136) were UNKNOWN with bounds 654 and 634. Route-enabled bounds were 654 and 630.
NEXT LEVER Enumerate cheap-address occupancies at the A[1,3] capture, then join exact half-window solves on their common boundary state.

Attempt 0097, harness decision REJECT_UNCHANGED, report attempts/attempt_0097_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best verified score 665. The neutral graph search found no cheaper exit. candidate/best_4x4.ir remains byte-identical to the frozen incumbent.
DID NOT WORK All four native searches tied 665. The short probe reached 18,612 orders through 293,508 legal proposals. The wider incumbent run reached 110,000 through 17,462,252. The alternate copy tie reached 420,000 through 7,014,043. The early-merge tie reached 115,084 through 3,506,850. The alternate roots shared zero orders in their saved graphs. Exact repricing excluded <=664 for 353 sampled boundary traces across 71 read-cost groups. Joint fixed-route suffix ordering and tier placement tied 665 on 160 distinct 15-slot cases and 90 distinct 20-slot cases, with no 20-slot state cap reached.
NEXT LEVER Keep a second realization of a neutral order when tier-one occupancy at a staging cut differs, then test compound exits from both realizations.
