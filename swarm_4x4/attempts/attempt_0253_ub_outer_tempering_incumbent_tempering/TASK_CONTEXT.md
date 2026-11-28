# Attempt 0253 — Lane `ub_outer_tempering` (`incumbent_tempering`)

- **Created:** 2026-11-28T03:27:13Z
- **Base snapshot:** snap_0196_adeae94f_479ce782
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0253_ub_outer_tempering_incumbent_tempering`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0253_ub_outer_tempering_incumbent_tempering/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0253_ub_outer_tempering_incumbent_tempering/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0253_ub_outer_tempering_incumbent_tempering/work`

## Assigned Single-Lever Task
Replace a closed 2×2×2 classical subproduct in the incumbent by a seven-product bilinear identity. Optimize the placement of the additional linear operations in the surrounding live context and score the entire resulting program. Start with one tile and record the net read cost.

## Selected approach
Replace a classical tile (`rank_seven_tile`)

Selection reason — Attempt 242 used open_ub_outer_tempering_0242 and ended REJECT_UNCHANGED. Switch to rank_seven_tile, tried 2 times at ub_score 665 and 2 times across decided experiments.

Previous experiment using this method. Change the mathematical case, lemma, or search neighborhood; identify the difference in your report.
#158 Replace a classical tile (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0158_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best one-tile proposal costs 722 versus incumbent 665, a net increase of 57 read-cost units. The first probe scored 804 (+139). Multiplications fell from 64 to 63.
DID NOT WORK First placement cost 804. Joint output and placement search scored 729 and 737 for the two tiles. Signed-tree enumeration lowered a 730 checkpoint to 726, input repartition lowered it to 725, and operand-chain reversal to 722. Sampled local orders held 725. Two-stage input routes, paired product-to-accumulator slides, and rerunning signed-tree enum
NEXT LEVER Move a shared tile product and both of its consumers together across the neighboring input capture.
Earlier open proposals:
#134 Elementary inner-panel shear across the incumbent's staging cuts (REJECT_UNCHANGED). NEXT LEVER Test a three-coordinate triangular shear that reuses one compensating source across two transformed panels, with both form captures aligned to a complete staging-copy consumer group.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0134_ub_outer_tempering_incumbent_tempering/REPORT.md
#242 Output partial-sum sharing via elementary row and column encoding (REJECT_UNCHANGED). NEXT LEVER Probe a 4-by-2-by-3 quadratic Winograd rectangle across the k=0 and k=3 staging panels, using each B-side correction in all four row reductions so the cancellation serves products that a classical copy cannot recover.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0242_ub_outer_tempering_incumbent_tempering/REPORT.md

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
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [448, 665]. Latest KEEP was attempt 196 in lb_minimizers at frozen snapshot snap_0196_adeae94f_479ce782.
Read the accepted contribution in attempts/attempt_0196_lb_minimizers_parallel_character_replay/REPORT.md.
Use 253 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0242, harness decision REJECT_UNCHANGED, report attempts/attempt_0242_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best encoded witness scored 672 versus the frozen 665, a 7-unit increase. Every encoding in the tested family admits a strictly cheaper classical projection with the same physical layout.
DID NOT WORK The 24 full encodings scored 699–729. The 1,858 direct partial encodings and 1,522 root-decode alternatives each reached 672. Exhausting legal capture gaps and source replicas for 20 selected singleton footprints gave 1,264 distinct traces with minimum 672. The 283 dependency-legal packet retimings also had minimum 672. Rational prices exclude 664 for all 2,742 distinct liveness signatures in the diagnostic classical projections.
NEXT LEVER Probe a 4-by-2-by-3 quadratic Winograd rectangle across the k=0 and k=3 staging panels, using each B-side correction in all four row reductions so the cancellation serves products that a classical copy cannot recover.

Attempt 0228, harness decision REJECT_NO_GAIN, report attempts/attempt_0228_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT The best A/output adjoint scored 669, four units above the frozen 665. The first complete adjoint scored 690.
DID NOT WORK The 18 initial exact probes reached 690 for reverse, 716 for adjoint-panel and 755 for row-pair weave. Native seeds 228 and 22803 reached 678 and 677. On 678, 144 four-owner and smaller route/reduction template neighborhoods had LP bounds above 677. The all-owner MIP timed out at 676 with LP bound 675.1547619. Sampling its patterns and re-coloring found 676 on trial 789 of 1601, and the rebuilt LP bound excluded 675 on that schedule. On the 677 seed, 420 product swaps and 96 coupled template neighborhoods held 677. The bridge beam reached 682 in 3493 trials and native seed 22804 reached 676. The geometry sweep reached 690 in 709 trials. The inner orientation sweep reached 686 in 774 trials before native refinement. Native seed 22806 alone reached 671. The wider template sweep held 676 over 93 LP trials, and the native restart from 676 also held 676. The final panel LP bound was 663.40310
NEXT LEVER Jointly vary product interleaving, shared capture slots and both reductions at the orientation switch between two adjacent adjoint inner panels.

Attempt 0210, harness decision REJECT_UNCHANGED, report attempts/attempt_0210_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best canonical score 665, equal to the incumbent. candidate/best_4x4.ir remains byte-identical to the frozen control.
DID NOT WORK At cutoff 664 the full unbanded fixed-route, fixed-tree model was INFEASIBLE. Fixed-replica reassociation with a six-unit promotion cap, general routing with a three-unit promotion cap, the omit-at-least-one restricted case, the address-9 tier-one capture branch, both tested panel tier restrictions, the selected middle-panel swap, and both genuine tier-one handoffs (operations 90 and 94) were INFEASIBLE.
NEXT LEVER Join two exact half-window solves on the complete cheap-address residency at the first k=3 capture, including the identity and outstanding reads of each resident replica.
