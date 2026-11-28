# Attempt 0575 — Lane `ub_outer_tempering` (`incumbent_tempering`)

- **Created:** 2026-11-28T16:21:51Z
- **Base snapshot:** snap_0196_adeae94f_479ce782
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0575_ub_outer_tempering_incumbent_tempering`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0575_ub_outer_tempering_incumbent_tempering/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0575_ub_outer_tempering_incumbent_tempering/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0575_ub_outer_tempering_incumbent_tempering/work`

## Assigned Single-Lever Task
Propose and test one mathematical mechanism outside this lane's exhausted methods. Check the current snapshot's questions in BETS.md and the experimental evidence below. Use a measured open case that fits your lane, or identify a different one. Consult PRIOR_ART.md if a related result could supply the mechanism. Before the probe, write work/APPROACH.md with TITLE and MECHANISM lines identifying a specific hypothesis and how it differs from each relevant prior approach. State a cheap test that can refute it, run it, and report a concrete result and NEXT LEVER. A seed or parameter change alone repeats the same mechanism.

## Selected approach
Open research in ub outer tempering (`open_ub_outer_tempering_0575`)

Selection reason — All 4 registered methods have been tested at ub_score 665. Try a new hypothesis.

Completed methods on this bound:
#505 Replace a classical tile (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0505_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best fresh one-tile proposal scores 724 against incumbent 665 (+59 weighted reads). The first probe scored 755 (+90). Multiplications fell from 64 to 63.
DID NOT WORK The initial placement scored 755, and the placement sweep reached 742 in 4,860 trials. Local placement and replica moves reached 728 from 744. Dependent packets with grouped replica rebinding held 728 across 3,203 distinct traces. The other closed tile reached 748 in 1,202 insertion trials and 731 after grouped retiming. Reusing a finalized tile ou
NEXT LEVER Jointly select a signed decoder correction path and the staging routes of its exterior products before fixing their insertion cuts.
#517 Bridge ties between schedules (REJECT_UNCHANGED) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0517_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best verified score 665. The audited graph has 49,855 distinct equal-cost arithmetic orders and 50,562 distinct directed edges. The incumbent-rooted search reached depth 32. No cheaper exit was found. candidate/best_4x4.ir is byte-identical to the frozen incumbent.
DID NOT WORK The 10-second native probe and two expanded native runs, totaling 3,817,435 attempted moves, held 665. Deliberately routing reader suffixes through earlier replicas reached 670 from the incumbent and 669 from the alternate root. All 72 broad two-cut cases returned UNKNOWN. Restricting tier changes by radius one and budget four excluded 664 in 25 ca
NEXT LEVER Give the A[2,3] relay a second optional capture on the opposite cut and jointly choose its reader split across the two inverted output packets.
#532 Exact large-neighborhood scheduling (REJECT_UNCHANGED) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0532_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best canonical score 665, tying the incumbent. The physical two-packet search proved 665 optimal in its scope. A dual reversal moved 21 of 31 instructions. The candidate IR is byte-identical to the incumbent.
DID NOT WORK At cap 664, the four initial bounded cases, all seven physical partition branches, tier-pinned flexible-tree core and band-8 tail, forced crossing, exit and copy tier reservoirs, left extension, and four-change active branch were INFEASIBLE.
NEXT LEVER Use the enumerated tier vectors as the inputs to a three-packet model, with a separate seam between B[3,1] and B[3,0], to test whether output-tier savings can survive the final A reads.
#543 Transposed arithmetic trace (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0543_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best canonically checked B-leg adjoint scores 665, tying the frozen incumbent. The arithmetic trace and the B[3,3] copy-to-reader topology both change.
DID NOT WORK The 22-trace initial probe went from 671 to 668. The 3,668-trace rotation sweep found 665 with the incumbent reader tree. The 4,691-trace reroute sweep found 666 with a three-plus-one B[2,2] relay, and 3,312 follow-up traces reached 665 by restoring the incumbent tree. The strict three-op exchange had zero legal orders. Dependency-closed exchange f
NEXT LEVER Permit a compensating exchange between two arithmetic value tiers across the A[0,3] and B[3,3] capture seam.
Earlier open proposals:
#134 Elementary inner-panel shear across the incumbent's staging cuts (REJECT_UNCHANGED). NEXT LEVER Test a three-coordinate triangular shear that reuses one compensating source across two transformed panels, with both form captures aligned to a complete staging-copy consumer group.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0134_ub_outer_tempering_incumbent_tempering/REPORT.md
#242 Output partial-sum sharing via elementary row and column encoding (REJECT_UNCHANGED). NEXT LEVER Probe a 4-by-2-by-3 quadratic Winograd rectangle across the k=0 and k=3 staging panels, using each B-side correction in all four row reductions so the cancellation serves products that a classical copy cannot recover.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0242_ub_outer_tempering_incumbent_tempering/REPORT.md
#300 Shared same-matrix correction products across separated inner panels (REJECT_NO_GAIN). NEXT LEVER Apply a two-axis output difference to cancel row and column corrections together. Compute the anchor row and column classically, then exact-color the mixed-product differences and interior reconstruction across the same panel seam.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0300_ub_outer_tempering_incumbent_tempering/REPORT.md
#368 Rank-23 Laderman core with shared signed operand forms (REJECT_UNCHANGED). NEXT LEVER Test a pure bilinear 2-by-2-by-3 core targeting 11 products with forms shared across all three columns. Apply the copy-independent read charge before scheduling.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0368_ub_outer_tempering_incumbent_tempering/REPORT.md
#428 Rotating additive parity for incumbent input staging (REJECT_UNCHANGED). NEXT LEVER Test two parities P=u+v and Q=v+w with one rotating anchor across the late A[1,3], A[2,3] and A[3,3] reader groups, paired against classical staging at the same decoder sites.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0428_ub_outer_tempering_incumbent_tempering/REPORT.md
MECHANISM Hypothesis: retain one linear parity P=u+v across two staging episodes and alternately reconstruct u=P-v and v=P-u from the surviving anchor. A single parity may bridge both captures while letting the expensive original copies die before they are needed again. All 64 multiplication leaves still read the original scalar values, and all 48 output merges are retained.
RESULT Rotating additive parity scored 674 at best, nine weighted reads above the frozen 665. The matched schedule with classical copies scored 666. candidate/best_4x4.ir is byte-identical to the frozen incumbent.
#491 Quadratic accumulator exchange through a shared sum (REJECT_UNCHANGED). NEXT LEVER In a signed Strassen decoder, keep the required C[0,0] prefix M1+M4 and recover M4 from it and M1 when C[1,0] consumes M4.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0491_ub_outer_tempering_incumbent_tempering/REPORT.md
MECHANISM A pair of already-computed partial output sums X and Y can cross a staging seam as X and S=X+Y. If X is about to be finalized, decode Y=S-X at its next reduction, freeing the original Y interval and allowing the retained X to serve both branches. Hypothesis: retiering the two quadratic streams at this seam saves enough expensive reads to pay for the encode and decode. Sweep both orientations and both signs of the stored combination, with the decoder at the first affected read.
RESULT The best quadratic accumulator exchange scores 673 versus the frozen 665. All-tier capacity prices bound every single exchange on the frozen instruction order at 666 or higher. The candidate IR is byte-identical to the incumbent.
#562 Two-instruction archive joins through unarchived product tiers (REJECT_UNCHANGED). NEXT LEVER Insert feasible two-operation edges into the archive graph and recompute shortest paths, allowing complementary tier savings at two separate seams.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0562_ub_outer_tempering_incumbent_tempering/REPORT.md
MECHANISM Hypothesis for BET UB-16: an archived prefix and suffix can meet at cost 664 via a MUL and disjoint-mask ADD, with the intermediate product or sum occupying a tier absent from the archived cuts. Use adjacent MUL/ADD pairs as semantic templates and try both legal orders. Synthesize physical destinations, operand replicas, and retention at the two steps, and charge the shortest archived prefix and suffix.
RESULT Across 5,004 traces and 148,973 archived seams, BET UB-16 attained 665 in both MUL→ADD and ADD→MUL order. The best layouts absent from the archive and the best synthesized pairs also attained 665.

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
2026-11-28T08:20:50Z | attempt=0368 | lane=ub_outer_tempering | slug=incumbent_tempering | approach=open_ub_outer_tempering_0368 | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T09:14:38Z | attempt=0377 | lane=ub_outer_tempering | slug=incumbent_tempering | ctrl=665 | cand=720 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Best verified one-tile proposal scores 720 versus incumbent 665, a net increase of 55 weighted reads. The first probe scored 744 (+79). Multiplications fell fro
2026-11-28T09:48:32Z | attempt=0391 | lane=ub_outer_tempering | slug=incumbent_tempering | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T10:13:50Z | attempt=0402 | lane=ub_outer_tempering | slug=incumbent_tempering | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T10:22:35Z | attempt=0416 | lane=ub_outer_tempering | slug=incumbent_tempering | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Best canonically checked B-leg adjoint scores 665, tying the frozen 665. The independent reverse-order probe scored 847 and packet-based capture regeneration re
2026-11-28T11:12:35Z | attempt=0428 | lane=ub_outer_tempering | slug=incumbent_tempering | approach=open_ub_outer_tempering_0428 | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T11:41:52Z | attempt=0440 | lane=ub_outer_tempering | slug=incumbent_tempering | ctrl=665 | cand=731 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Best verified fresh one-tile replacement scores 731 versus the frozen 665, a net increase of 66 weighted reads. The first probe scored 760 (+95). Multiplication
2026-11-28T12:11:26Z | attempt=0452 | lane=ub_outer_tempering | slug=incumbent_tempering | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T12:47:47Z | attempt=0464 | lane=ub_outer_tempering | slug=incumbent_tempering | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T13:07:33Z | attempt=0479 | lane=ub_outer_tempering | slug=incumbent_tempering | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The best canonically checked B-leg adjoint scores 665, tying the frozen incumbent. The independent paired-packet search reached 666 with a different copy tree.
2026-11-28T13:23:41Z | attempt=0491 | lane=ub_outer_tempering | slug=incumbent_tempering | approach=open_ub_outer_tempering_0491 | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T14:20:50Z | attempt=0505 | lane=ub_outer_tempering | slug=incumbent_tempering | ctrl=665 | cand=724 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Best fresh one-tile proposal scores 724 against incumbent 665 (+59 weighted reads). The first probe scored 755 (+90). Multiplications fell from 64 to 63.
2026-11-28T14:52:40Z | attempt=0517 | lane=ub_outer_tempering | slug=incumbent_tempering | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T15:19:31Z | attempt=0532 | lane=ub_outer_tempering | slug=incumbent_tempering | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
2026-11-28T15:38:53Z | attempt=0543 | lane=ub_outer_tempering | slug=incumbent_tempering | ctrl=665 | cand=665 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Best canonically checked B-leg adjoint scores 665, tying the frozen incumbent. The arithmetic trace and the B[3,3] copy-to-reader topology both change.
2026-11-28T16:11:31Z | attempt=0562 | lane=ub_outer_tempering | slug=incumbent_tempering | approach=open_ub_outer_tempering_0562 | decision=REJECT_UNCHANGED | reason=Frozen ub proposal is byte-identical to current control. Scoring skipped.
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [448, 665]. Latest KEEP was attempt 196 in lb_minimizers at frozen snapshot snap_0196_adeae94f_479ce782.
Read the accepted contribution in attempts/attempt_0196_lb_minimizers_parallel_character_replay/REPORT.md.
Use 575 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0562, harness decision REJECT_UNCHANGED, report attempts/attempt_0562_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Across 5,004 traces and 148,973 archived seams, BET UB-16 attained 665 in both MUL→ADD and ADD→MUL order. The best layouts absent from the archive and the best synthesized pairs also attained 665.
DID NOT WORK Neither the four-trace pilot nor either completed expansion found 664. A verified dependent join computes C[3,0]'s k=3 product in tier 3 and immediately merges it, costing 555+12+98. The candidate IR is byte-identical to the frozen witness.
NEXT LEVER Insert feasible two-operation edges into the archive graph and recompute shortest paths, allowing complementary tier savings at two separate seams.

Attempt 0543, harness decision REJECT_NO_GAIN, report attempts/attempt_0543_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best canonically checked B-leg adjoint scores 665, tying the frozen incumbent. The arithmetic trace and the B[3,3] copy-to-reader topology both change.
DID NOT WORK The 22-trace initial probe went from 671 to 668. The 3,668-trace rotation sweep found 665 with the incumbent reader tree. The 4,691-trace reroute sweep found 666 with a three-plus-one B[2,2] relay, and 3,312 follow-up traces reached 665 by restoring the incumbent tree. The strict three-op exchange had zero legal orders. Dependency-closed exchange found 665 across 1,550 exact-coloring trials. The compressed models for owners 26/29/30, 26 alone, and 31 alone returned UNKNOWN at cap 665. The A[0,3]/B[3,3] CP models returned UNKNOWN at 664 and found 665 by collapsing the child relay. Separate pinned-tier enumeration excluded 664 for all eight tested incident pairs, including 215 eligible route pairs at the A[0,3]/B[3,3] seam. The new native cross-operand search processed 11,885,849 and 7,973,772 valid proposals. The best changed reader trees scored 666 and 665 respectively. A final coupled-r
NEXT LEVER Permit a compensating exchange between two arithmetic value tiers across the A[0,3] and B[3,3] capture seam.

Attempt 0532, harness decision REJECT_UNCHANGED, report attempts/attempt_0532_ub_outer_tempering_incumbent_tempering/REPORT.md
RESULT Best canonical score 665, tying the incumbent. The physical two-packet search proved 665 optimal in its scope. A dual reversal moved 21 of 31 instructions. The candidate IR is byte-identical to the incumbent.
DID NOT WORK At cap 664, the four initial bounded cases, all seven physical partition branches, tier-pinned flexible-tree core and band-8 tail, forced crossing, exit and copy tier reservoirs, left extension, and four-change active branch were INFEASIBLE.
NEXT LEVER Use the enumerated tier vectors as the inputs to a three-packet model, with a separate seam between B[3,1] and B[3,0], to test whether output-tier savings can survive the final A reads.
