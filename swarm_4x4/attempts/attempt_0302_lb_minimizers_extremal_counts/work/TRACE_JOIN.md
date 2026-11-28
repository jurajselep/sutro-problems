# Rank-loss source and trace audit

The common control is snap_0196_adeae94f_479ce782. The complete recursive source patches are full-peer-0286.diff and full-peer-0291.diff. The other named peer patches and all four entry-point diffs are in this directory as well.

- Attempt 0286 exposes existing declarations in DependencyPaths, RankLossGates, and RankLossPivots and adds the eviction, nested residency, input, and exit modules.
- Attempt 0291 makes the identical visibility change in RankLossGates and adds SquareCut. The candidate imports both through RankLossJoin.
- Attempt 0285 adds an exact-coordinate incidence floor and tier-dependent re-entry charges. Its archived finite exclusions fix linear schedules. The cut ledger has no exact support or direction-loss sequence on which to instantiate those exclusions.
- Attempt 0287 checks weighted major-mask caps. Its finite counterexamples concern the proposed unit charge. Its mask variables lack a verified correspondence to the original-input and exit variables of this cut.

Both primary parents use Spec.Program, stepInst, runOps, and collectOutputs from the same immutable model. The candidate and both parents carry identical control IR bytes. In the Lean join, EvictionCharge.tight_boundary fixes the prefix, head, tail, and memory states. runOps_append and determinism identify the successful boundary replay with the valid program's output memory. The SquareCut functional receives those exact states. NestedExitReserve.exit_reserve counts exits of the same program using exitReadsAbove 25.

In both parents, pureReads tests qOfPoly v = qZero in the alternating quotient. That test permits diagonal square coefficients. The square theorem needs the separate coefficient-functional hypothesis on its selected full-span clean source list. In the integer model, the separator indicator means the complete Lean Separator premise on this suffix. Its false branch makes no assertion that individual square coefficients vanish.

The cumulative variables at thresholds 0, 1, 4, 9, 16, and 25 count occurrences. Taking adjacent differences counts disjoint bands. Permanent exits and operands count distinct live addresses at the cut. For the high band, the tight-boundary proof makes each high read address unique and live at the cut, so all high exits are permanent. The pivot charges a second read of its address after overwrite. The full ledger leaves every archived row feasible for every exit count in 0–2 with separator indicator zero.
