# Attempt 0138 — Lane `ub_outer_schedule` (`joint_panel_order`)

- **Created:** 2026-11-28T00:11:38Z
- **Base snapshot:** snap_0100_adeae94f_cd402534
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0138_ub_outer_schedule_joint_panel_order`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0138_ub_outer_schedule_joint_panel_order/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0138_ub_outer_schedule_joint_panel_order/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0138_ub_outer_schedule_joint_panel_order/work`

## Assigned Single-Lever Task
Propose and test one mathematical mechanism outside this lane's four registered methods. Read the four completed experiments and previous open proposals below. Consult PRIOR_ART.md if a related result could supply the mechanism. Before the probe, write work/APPROACH.md with TITLE and MECHANISM lines identifying a specific hypothesis and how it differs from each relevant prior approach. State a cheap test that can refute it, run it, and report a concrete result and NEXT LEVER. A seed or parameter change alone repeats the same mechanism.

## Selected approach
Open research in ub outer schedule (`open_ub_outer_schedule_0138`)

Selection reason — All 4 methods returned unsuccessful results at ub_score 665. Fund one new hypothesis.

Completed methods on this bound:
#88 Dynamic programming over ready operations (REJECT_UNCHANGED) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0088_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT Best changed IR is work/tier_best.ir at 665, tying the frozen upper bound. candidate/best_4x4.ir is byte-identical to the dispatch snapshot.
DID NOT WORK The physical DP completed 955 windows and capped 151, expanding 45,809,553 states. The first tier sweep completed 449 windows and capped 269, yielding 123 replayed ties. Four prior 665 anchors supplied 308 more replays at 665 across separate runs. Priced windows of widths 10–55 on the frozen trace also tied 665.
NEXT LEVER Use coupled overlapping windows around the two late B-stage boundaries, carrying through-value tier counts across the shared cut so one DP can evaluate storage changes at both boundaries.
#95 Reduction-tree reassociation (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0095_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT The changed candidate scores 665 locally, tying the dispatch control. It reassociates seven outputs, including balanced trees for C[0,0] and C[2,1].
DID NOT WORK The original sampler hit a read-before-definition error on a negative delay; the corrected sampler scored or bounded 5,848 traces with best 665. The CP-SAT cap of 664 was infeasible in four restricted panels and unresolved in two restricted and four unrestricted-tier panels. The global pair catalogue scored or bounded 3,034 traces without reaching 
NEXT LEVER Keep the two balanced trees and jointly retime C[2,2] and C[1,2] across the two late B staging boundaries, with both outputs' tier occupancies carried across the shared cut.
#108 Interchange contraction panels (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0108_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT The changed candidate scores 665, tying the incumbent. Interchanging adjacent k=0 column panels releases the four-use B[0,2] five instructions earlier, at operation 8 instead of 13, zero-based.
DID NOT WORK The cheap B[2,2] swap scored 666. The adjacent splice sweep scored 1586 traces with 13 ties at 665. The stable-merge, full-row, and mixed-strip searches covered 981, 1,056, and 1,624 traces with best scores 665, 669, and 665. Inner-index row strips covered 621 traces and reached 692. Focused late-window retiming covered 2,665 traces, reaching 666 w
NEXT LEVER At the k=3 column 1/0 crossing, force the freed A[2,3] cell to carry the pending C[2,0] reduction while pricing the live B stages through the same cut.
#121 Separate a producer-consumer subgraph (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0121_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT The proposed IR scores 665, tying the 665 control. The three-term partial sum for C[3,1] lives for 46 operations instead of 58.
DID NOT WORK Across 11,613 distinct traces with an exact allocation, 578 tied 665. The 20-trace probe scored 677–692, with the best cut shortening a different sum from 81 to 3 operations. The full closure sweep exactly scored 665 traces with 13 ties. The proposal trades one fewer addition-read unit for one extra copy-read unit.
NEXT LEVER Extend the exact lattice to two independently ordered producer-consumer chains connected by one staged input, and jointly price their shared cut.

## Shared Memory Files to Read First
1. `/home/mnau/Projects/sutro-problems/swarm_4x4/CONTRACT.md`
2. `/home/mnau/Projects/sutro-problems/swarm_4x4/BRIEF.md`
3. `/home/mnau/Projects/sutro-problems/swarm_4x4/GAPS.md`
4. `/home/mnau/Projects/sutro-problems/swarm_4x4/BETS.md`
5. `/home/mnau/Projects/sutro-problems/swarm_4x4/DEAD_ENDS.md`
6. `/home/mnau/Projects/sutro-problems/swarm_4x4/PRIOR_ART.md`

## Last 50 Attempts in Lane `ub_outer_schedule`
```text
2026-11-27T20:03:17Z | attempt=0040 | lane=ub_outer_schedule | slug=early_output | ctrl=667 | cand=667 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The best changed 0029 outer witness scores 667, down from 670 and tied with the frozen upper bound. It is saved at work/best_early_outer.ir. The candidate remai
2026-11-27T20:32:44Z | attempt=0050 | lane=ub_outer_schedule | slug=early_output | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to snap_0042_7bf91daf_4a5b4db6. Scoring skipped.
2026-11-27T22:21:32Z | attempt=0061 | lane=ub_outer_schedule | slug=joint_panel_order | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to snap_0051_ee3356cc_94a34d28. Scoring skipped.
2026-11-27T22:41:48Z | attempt=0071 | lane=ub_outer_schedule | slug=joint_panel_order | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-27T22:55:57Z | attempt=0079 | lane=ub_outer_schedule | slug=joint_panel_order | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-27T23:12:46Z | attempt=0088 | lane=ub_outer_schedule | slug=joint_panel_order | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-27T23:27:38Z | attempt=0095 | lane=ub_outer_schedule | slug=joint_panel_order | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The changed candidate scores 665 locally, tying the dispatch control. It reassociates seven outputs, including balanced trees for C[0,0] and C[2,1].
2026-11-27T23:53:12Z | attempt=0108 | lane=ub_outer_schedule | slug=joint_panel_order | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The changed candidate scores 665, tying the incumbent. Interchanging adjacent k=0 column panels releases the four-use B[0,2] five instructions earlier, at opera
2026-11-28T00:11:37Z | attempt=0121 | lane=ub_outer_schedule | slug=joint_panel_order | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The proposed IR scores 665, tying the 665 control. The three-term partial sum for C[3,1] lives for 46 operations instead of 58.
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [443, 665]. Latest KEEP was attempt 100 in lb_quadratic_lifetimes at frozen snapshot snap_0100_adeae94f_cd402534.
Read the accepted contribution in attempts/attempt_0100_lb_quadratic_lifetimes_suffix_rank_separator/REPORT.md.
Use 138 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0121, harness decision REJECT_NO_GAIN, report attempts/attempt_0121_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT The proposed IR scores 665, tying the 665 control. The three-term partial sum for C[3,1] lives for 46 operations instead of 58.
DID NOT WORK Across 11,613 distinct traces with an exact allocation, 578 tied 665. The 20-trace probe scored 677–692, with the best cut shortening a different sum from 81 to 3 operations. The full closure sweep exactly scored 665 traces with 13 ties. The proposal trades one fewer addition-read unit for one extra copy-read unit.
NEXT LEVER Extend the exact lattice to two independently ordered producer-consumer chains connected by one staged input, and jointly price their shared cut.

Attempt 0108, harness decision REJECT_NO_GAIN, report attempts/attempt_0108_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT The changed candidate scores 665, tying the incumbent. Interchanging adjacent k=0 column panels releases the four-use B[0,2] five instructions earlier, at operation 8 instead of 13, zero-based.
DID NOT WORK The cheap B[2,2] swap scored 666. The adjacent splice sweep scored 1586 traces with 13 ties at 665. The stable-merge, full-row, and mixed-strip searches covered 981, 1,056, and 1,624 traces with best scores 665, 669, and 665. Inner-index row strips covered 621 traces and reached 692. Focused late-window retiming covered 2,665 traces, reaching 666 while releasing A[2,3] at 126 instead of 128. At cap 664, pinned-tier CP-SAT ruled out 12 of 15 windows across two encodings, leaving three open. The 27 flexible-tier queries timed out.
NEXT LEVER At the k=3 column 1/0 crossing, force the freed A[2,3] cell to carry the pending C[2,0] reduction while pricing the live B stages through the same cut.

Attempt 0095, harness decision REJECT_NO_GAIN, report attempts/attempt_0095_ub_outer_schedule_joint_panel_order/REPORT.md
RESULT The changed candidate scores 665 locally, tying the dispatch control. It reassociates seven outputs, including balanced trees for C[0,0] and C[2,1].
DID NOT WORK The original sampler hit a read-before-definition error on a negative delay; the corrected sampler scored or bounded 5,848 traces with best 665. The CP-SAT cap of 664 was infeasible in four restricted panels and unresolved in two restricted and four unrestricted-tier panels. The global pair catalogue scored or bounded 3,034 traces without reaching 664. Across 428 balanced-tree traces the best was 665. The native anchor sweep completed 120,745,000 moves and replayed 72 ties at 665 and one trace at 666.
NEXT LEVER Keep the two balanced trees and jointly retime C[2,2] and C[1,2] across the two late B staging boundaries, with both outputs' tier occupancies carried across the shared cut.
