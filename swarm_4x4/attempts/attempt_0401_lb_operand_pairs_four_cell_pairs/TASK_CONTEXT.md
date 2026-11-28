# Attempt 0401 — Lane `lb_operand_pairs` (`four_cell_pairs`)

- **Created:** 2026-11-28T09:48:32Z
- **Base snapshot:** snap_0196_adeae94f_479ce782
- **Attempt Folder (WRITE ONLY HERE):** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0401_lb_operand_pairs_four_cell_pairs`
- **Candidate IR:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0401_lb_operand_pairs_four_cell_pairs/candidate/best_4x4.ir`
- **Candidate Lean Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0401_lb_operand_pairs_four_cell_pairs/candidate/lean`
- **Scratch/Solver Dir:** `/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0401_lb_operand_pairs_four_cell_pairs/work`

## Assigned Single-Lever Task
Propose and test one mathematical mechanism outside this lane's four registered methods. Read the four completed experiments and previous open proposals below. Consult PRIOR_ART.md if a related result could supply the mechanism. Before the probe, write work/APPROACH.md with TITLE and MECHANISM lines identifying a specific hypothesis and how it differs from each relevant prior approach. State a cheap test that can refute it, run it, and report a concrete result and NEXT LEVER. A seed or parameter change alone repeats the same mechanism.

## Selected approach
Open research in lb operand pairs (`open_lb_operand_pairs_0401`)

Selection reason — All 4 methods returned unsuccessful results at lb_score 448. Fund one new hypothesis.

Completed methods on this bound:
#362 Operand matching (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0362_lb_operand_pairs_four_cell_pairs/REPORT.md
RESULT The four-cell Hall tests exclude all 21 disclosed cap-448 rows. Lean rules out ten arrival rows, including 91, 95 and 173, for every valid trace with those counters. The locked gate remains [448, 665].
DID NOT WORK Anchor 171 lacked a cancellation mask. The first fixed-history run stopped on that field and the corrected replay skipped the anchor. Initial Lean errors from dependent simplification of the source list were corrected by explicitly rewriting the list.
NEXT LEVER Kernel-check the component merge ledger and join it to a certified cap-448 row classification.
#376 Rank of resident operands (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0376_lb_operand_pairs_four_cell_pairs/REPORT.md
RESULT Lean proves at most one failed physical leaf in a 33-active character with two selected leaves sharing a neighbor. A valid cost-1510 program exhibits this at the unique all-four selector of a full-rank physical degree-four star. The cached locked gate gives [448, 665].
DID NOT WORK The initial cost-1409 split witness had selected degree two. The final witness attains degree four. Both the H<2 forced-twin count and its annihilator extension to H<4 exclude zero configurations in the seven disclosed cap-448 direction groups. The initial Lean XOR lemma names were unavailable and were replaced with parity identities.
NEXT LEVER Couple the same-neighbor pair count to the exact common major/near masks and spend the removed characters' branch allowance in the same per-star capacity calculation.
#388 Overlapping operand lifetimes (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0388_lb_operand_pairs_four_cell_pairs/REPORT.md
RESULT Lean checks a valid-program Hall budget for overlapping operand-use windows. On the fixed 665 product order, stipulating all endpoints cheap forces exactly 12 breaks. Disjoint full-window hulls certify 8. A valid cost-849 control realizes two overlapping five-obligation cuts, with both selected breaks paid by recomputation. Unconditional LB remains
DID NOT WORK The real 665 cheap endpoints have 81 gaps, peak four, and zero required breaks. At zero returns the four fixed saved anchor orders 168/171/175/176 meet their slow-port caps exactly at 14/12/11/8. Reserving one cheap slot permanently first fits from stages 19/21/11/30 respectively, and allowing one or two more returns at the pinned writes does not i
NEXT LEVER Test whether an early cheap quadratic commitment is forced before the four measured permanent-occupancy cutoffs, starting with anchor 176.
#350 Cost of operand re-entry (REJECT_NO_GAIN) — /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0350_lb_operand_pairs_four_cell_pairs/REPORT.md
RESULT Every minimum address allocation of the frozen arithmetic and COPY order forces a four-cell debit. Its optimum is 665, versus 669 with zero four-cell debits. At cap 448, 76 sampled row-173 histories have zero-debit assignments in the independent operand-slot relaxation with all 528 contraction tests.
DID NOT WORK The initial cumulative allocation model timed out after 20 seconds with incumbent 717 and lower bound 423. Explicit per-tier cuts closed it. All four saved 448 anchors and all 2,657 compatible drafts from the older staging template are infeasible even with unrestricted debits. The latter template can spend COPY slots on values already resident at n
NEXT LEVER Couple the 74 selected port demands in the saturated row-173 histories to simultaneous exact product pairs, then compare unrestricted and zero-debit minima again.
Earlier open proposals:
#273 Joint exterior-span quotient for tiered product events (REJECT_NO_GAIN). NEXT LEVER Couple the 32 one-input contraction constraints for anchor 168 in output space to certify or refute a relabeling-independent quotient rank above its nine-event budget.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0273_lb_operand_pairs_four_cell_pairs/REPORT.md
#335 Square coefficient cancellation in tiered product spans (REJECT_NO_GAIN). NEXT LEVER Derive a cap-448 budget on square-only products from the actual quadratic read trace and test it against the robust anchor-168 nine-event cut.. /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0335_lb_operand_pairs_four_cell_pairs/REPORT.md

The latest native lower-bound experiment for this proof is /home/mnau/Projects/sutro-problems/swarm_4x4/attempts/attempt_0219_lb_native_frontier_character_groups/work/frontier.json. Its surviving direction counts are hypotheses for the next proof.

## Shared Memory Files to Read First
1. `/home/mnau/Projects/sutro-problems/swarm_4x4/CONTRACT.md`
2. `/home/mnau/Projects/sutro-problems/swarm_4x4/BRIEF.md`
3. `/home/mnau/Projects/sutro-problems/swarm_4x4/GAPS.md`
4. `/home/mnau/Projects/sutro-problems/swarm_4x4/BETS.md`
5. `/home/mnau/Projects/sutro-problems/swarm_4x4/DEAD_ENDS.md`
6. `/home/mnau/Projects/sutro-problems/swarm_4x4/PRIOR_ART.md`

## Last 50 Attempts in Lane `lb_operand_pairs`
```text
2026-11-27T20:03:16Z | attempt=0034 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=428 | cand=426 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The candidate Lean theorem raises the universal lower bound from 425 to 426. The locked gate reports LB 426, UB 667, gap 241 and axioms_ok=true.
2026-11-27T20:26:57Z | attempt=0043 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=431 | cand=431 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean proves the universal lower bound 431, up from 430. The locked local gate reports UB 667, gap 236, and axioms_ok=true.
2026-11-27T22:18:02Z | attempt=0056 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=433 | cand=436 | eval=v1.0.0 | decision=KEEP | snapshot=snap_0056_adeae94f_a2c20a9e | bounds=[436, 665] | note=The candidate Lean theorem raises the universal lower bound from 433 to 436. The full locked evaluator reports LB 436, UB 666, gap 230 and axioms_ok=true.
2026-11-27T22:38:19Z | attempt=0064 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=437 | cand=436 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean proves 437 if a direction incurs two four-cell cover charges. All 43 projected cost-436 rows have zero allowance for a repeated or unused charge. The uncon
2026-11-27T22:52:27Z | attempt=0073 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=437 | cand=438 | eval=v1.0.0 | decision=KEEP | snapshot=snap_0073_adeae94f_f19fb804 | bounds=[438, 665] | note=Lean proves the unconditional lower bound 438, up from 437. The full locked evaluator reports LB 438, UB 665, gap 227, with only permitted axioms.
2026-11-27T23:10:58Z | attempt=0082 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=439 | cand=439 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean proves the unconditional lower bound 439, up from 438. The locked Lean gate on the candidate IR reports UB 665, gap 226 and axioms_ok=true.
2026-11-27T23:29:25Z | attempt=0091 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=440 | cand=439 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The retained-prefix quotient-rank probe excludes all ten cost-439 rows. The candidate Lean lower bound is 439 because the finite rank argument still needs a ker
2026-11-27T23:42:03Z | attempt=0102 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=443 | cand=440 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean proves cost ≥441 for any valid program with five distinct cheap operand directions crossing one instruction cut. All 41 cap-440 projected rows exhaust the 
2026-11-27T23:44:17Z | attempt=0109 | lane=lb_operand_pairs | slug=isolated_high_inputs | ctrl=443 | cand=443 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The candidate retains unconditional LB 443 and proves that distinct original inputs cannot have their sole reads at the same ADD or SUB, including when the dest
2026-11-28T00:02:36Z | attempt=0122 | lane=lb_operand_pairs | slug=rounded_integer_covers | ctrl=443 | cand=443 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Two universal Lean lemmas sharpen 10 tier-4/tier-9 constraints on operand covers. They exclude 5 of the 23 cap-443 count tuples from snapshot 100. The certified
2026-11-28T00:11:36Z | attempt=0114 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=443 | cand=443 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The cap-443 re-entry probe excludes two of 23 rows by coupling bounds on the same Hall cover. All 21 remaining rows have zero-charge schedules in the enriched r
2026-11-28T00:21:49Z | attempt=0129 | lane=lb_operand_pairs | slug=leaf_character_inverses | ctrl=443 | cand=443 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean proves that each of the 15 nonzero product tags selects three invertible output forms whose inverse matrices XOR to zero. The certified score in this stand
2026-11-28T00:28:47Z | attempt=0142 | lane=lb_operand_pairs | slug=strict_tier_covers | ctrl=443 | cand=443 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=StrictTierCovers.at_tier and StrictTierCovers.creation_reserve compile for every valid program. The candidate retains the existing certified cost of 443 pending
2026-11-28T00:34:19Z | attempt=0135 | lane=lb_operand_pairs | slug=four_cell_pairs | decision=EVALUATOR_LIMIT | reason=evaluator exceeded its 11G memory limit. systemd recorded oom-kill.
2026-11-28T00:56:03Z | attempt=0147 | lane=lb_operand_pairs | slug=stronger_tier_incidence | ctrl=447 | cand=443 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The stronger field-character floor now holds unconditionally in all three operand-cover and all three creation-reserve inequalities at every positive tier. The 
2026-11-28T01:09:04Z | attempt=0155 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=447 | cand=444 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The anchored quotient-rank scan leaves 4 of 31 snapshot-137 cost-444 rows and 1 of 32 frequent-surplus cost-447 rows. The candidate's certified LB remains 444.
2026-11-28T01:24:10Z | attempt=0171 | lane=lb_operand_pairs | slug=small_product_tier_visibility | ctrl=447 | cand=447 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Cost ≥447 passes a clean 93-job Lean build. A stronger necessary tier floor removes nine of 32 cap-447 counter rows.
2026-11-28T01:28:14Z | attempt=0178 | lane=lb_operand_pairs | slug=full_rank_degree_four_capacity | ctrl=447 | cand=447 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean verifies the U+1 bound on the joint excess of four full-rank incident tags over any U distinct near characters. This discharges the degree-four refinement 
2026-11-28T01:44:45Z | attempt=0180 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=447 | cand=447 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=A Lean-checked matching compression eliminates 13 of 32 cost-447 rows. With the separately proved small-product visibility filter it leaves 10 of 23 rows at 447
2026-11-28T02:23:07Z | attempt=0208 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=448 | cand=447 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean proves cost ≥448 whenever disjoint four-cell windows have total crossing deficit ≥2. One six-direction cut or two disjoint five-direction windows suffice. 
2026-11-28T02:47:05Z | attempt=0227 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=At cap 448, three projected rows admit zero last-copy loss charges at both four and nine cells with real ADD/COPY sources. A fourth admits zero charges with one
2026-11-28T03:21:58Z | attempt=0237 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The aggregate four-cell Hall graph reproduces eight known exclusions among 21 cost-448 frontier rows. The new coordinate test finds deficits in all four saved s
2026-11-28T03:40:59Z | attempt=0249 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=At full local tag rank, Lean bounds a physical degree-four vertex's branch excess by min(2U,U+1,6) across U characters with exactly 33 active operands. A valid 
2026-11-28T04:26:28Z | attempt=0263 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean verifies a product-destination obstruction that counts a fifth obligation and charges recomputation. The refined finite probe excludes anchor 168's fixed l
2026-11-28T04:42:44Z | attempt=0273 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=448 | cand=448 | eval=v1.0.0 | approach=open_lb_operand_pairs_0273 | decision=REJECT_NO_GAIN | note=The exterior quotient rejects both saved perfect-Hall relabelings and rules out retimed anchor 176 under every input relabeling of its saved skeleton. The cache
2026-11-28T05:17:32Z | attempt=0285 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=No tested minimum assignment forced a paid re-entry. The four saved cost-448 endpoint assignments have zero charges at four and nine cells, but their fixed line
2026-11-28T05:42:22Z | attempt=0298 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The component Hall bound rejects 16 of 21 cap-448 projection rows, including 10 that pass the earlier four-cell untouched-input test. Their intersection leaves 
2026-11-28T06:10:09Z | attempt=0310 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean proves that one full-rank degree-four physical star contributes at most min(2U,U+1,6) across U near characters, sharpened to 3 when the three near characte
2026-11-28T06:50:09Z | attempt=0322 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean verifies a fifth-obligation budget with one reserved high-rank import when the four cheap addresses are all final output locations and at most two slow qua
2026-11-28T07:11:00Z | attempt=0335 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=448 | cand=448 | eval=v1.0.0 | approach=open_lb_operand_pairs_0335 | decision=REJECT_NO_GAIN | note=Keeping square coefficients raises the strongest quotient deficit from 2 to 3 for anchor 168's saved quotient-search relabeling and from 13 to 15 for anchor 176
2026-11-28T08:07:00Z | attempt=0350 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Every minimum address allocation of the frozen arithmetic and COPY order forces a four-cell debit. Its optimum is 665, versus 669 with zero four-cell debits. At
2026-11-28T08:31:05Z | attempt=0362 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=The four-cell Hall tests exclude all 21 disclosed cap-448 rows. Lean rules out ten arrival rows, including 91, 95 and 173, for every valid trace with those coun
2026-11-28T09:04:21Z | attempt=0376 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean proves at most one failed physical leaf in a 33-active character with two selected leaves sharing a neighbor. A valid cost-1510 program exhibits this at th
2026-11-28T09:43:27Z | attempt=0388 | lane=lb_operand_pairs | slug=four_cell_pairs | ctrl=448 | cand=448 | eval=v1.0.0 | decision=REJECT_NO_GAIN | note=Lean checks a valid-program Hall budget for overlapping operand-use windows. On the fixed 665 product order, stipulating all endpoints cheap forces exactly 12 b
```

## Ongoing campaign
Campaign sutro-20261127T220655Z ends at 2026-11-28T22:06:55+00:00.
At dispatch the certified interval was [448, 665]. Latest KEEP was attempt 196 in lb_minimizers at frozen snapshot snap_0196_adeae94f_479ce782.
Read the accepted contribution in attempts/attempt_0196_lb_minimizers_parallel_character_replay/REPORT.md.
Use 401 as a distinct seed for stochastic probes. For proofs or deterministic enumeration, choose one distinct constraint, structural case or unsupported proof step. Use earlier NEXT LEVER suggestions when they support the assigned method. Run a cheap probe first. Explain how this attempt differs from earlier experiments.

Attempt 0388, harness decision REJECT_NO_GAIN, report attempts/attempt_0388_lb_operand_pairs_four_cell_pairs/REPORT.md
RESULT Lean checks a valid-program Hall budget for overlapping operand-use windows. On the fixed 665 product order, stipulating all endpoints cheap forces exactly 12 breaks. Disjoint full-window hulls certify 8. A valid cost-849 control realizes two overlapping five-obligation cuts, with both selected breaks paid by recomputation. Unconditional LB remains 448.
DID NOT WORK The real 665 cheap endpoints have 81 gaps, peak four, and zero required breaks. At zero returns the four fixed saved anchor orders 168/171/175/176 meet their slow-port caps exactly at 14/12/11/8. Reserving one cheap slot permanently first fits from stages 19/21/11/30 respectively, and allowing one or two more returns at the pinned writes does not improve those cutoffs. The first synthetic example tied the two methods at two. Lean needed List.Pairwise.filter and Nat.le_trans rather than the initial field names.
NEXT LEVER Test whether an early cheap quadratic commitment is forced before the four measured permanent-occupancy cutoffs, starting with anchor 176.

Attempt 0376, harness decision REJECT_NO_GAIN, report attempts/attempt_0376_lb_operand_pairs_four_cell_pairs/REPORT.md
RESULT Lean proves at most one failed physical leaf in a 33-active character with two selected leaves sharing a neighbor. A valid cost-1510 program exhibits this at the unique all-four selector of a full-rank physical degree-four star. The cached locked gate gives [448, 665].
DID NOT WORK The initial cost-1409 split witness had selected degree two. The final witness attains degree four. Both the H<2 forced-twin count and its annihilator extension to H<4 exclude zero configurations in the seven disclosed cap-448 direction groups. The initial Lean XOR lemma names were unavailable and were replaced with parity identities.
NEXT LEVER Couple the same-neighbor pair count to the exact common major/near masks and spend the removed characters' branch allowance in the same per-star capacity calculation.

Attempt 0362, harness decision REJECT_NO_GAIN, report attempts/attempt_0362_lb_operand_pairs_four_cell_pairs/REPORT.md
RESULT The four-cell Hall tests exclude all 21 disclosed cap-448 rows. Lean rules out ten arrival rows, including 91, 95 and 173, for every valid trace with those counters. The locked gate remains [448, 665].
DID NOT WORK Anchor 171 lacked a cancellation mask. The first fixed-history run stopped on that field and the corrected replay skipped the anchor. Initial Lean errors from dependent simplification of the source list were corrected by explicitly rewriting the list.
NEXT LEVER Kernel-check the component merge ledger and join it to a certified cap-448 row classification.
