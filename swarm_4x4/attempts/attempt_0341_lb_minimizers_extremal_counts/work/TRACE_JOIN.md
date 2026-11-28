# Source and trace compatibility

The reference is snapshot `snap_0196_adeae94f_479ce782`. The complete recursive
source comparisons are `0322.diff`, `0323.diff`, `0324.diff`, and `0325.diff`.
The 0322 tree changes `CheapScan` and `ResidentCut` and adds
`ProductWindowSpill`; 0323 adds `OriginalReadResidency`. Their LowerBound
changes are imports only. The peer trees do not change the frozen 665 IR
(SHA-256 `adeae94f80fefe06569ae4fab6f187283e6be8f0e4a3e3c9e145a0d144dac979`).

Both selected parents start from `List.zip p.inputs (symbolicInputs 4)`
and process the same `p.ops` with `stepInst`. Source slots count with
multiplicity and use the pre-write memory. The quadratic flag in 0323 is
`decide (isQNonZero v)`, which is the predicate in the total quadratic-read
counter in 0322. The low/high split in 0322 distinguishes nonzero image
dimension at most two from image dimension greater than two. That distinction
cannot be recovered from the Boolean flag alone. The join uses the actual
machine state for ranks and the observed trace state for occupancy. It
does not equate original-version credits with distinct operand directions.

The 0322 live spill counter uses `qLiveExactBefore` and `essMulDelta`.
The Python fixed-path mirror takes the same backwards liveness steps using
the archived quadratic flags. It counts a live nonzero product write above
address four, rather than a generic slow write or every read of that write.
Neither slow quadratic source counter includes exits. The exit hypothesis
checks separately that exactly twelve of the sixteen exits are above four.
The join at an observed cut verifies that both analyses see the same
intermediate state by matching two evaluations of the prefix. A vacant or
quadratic-free four-cell slot has rank zero, leaving a distinct high-rank
read obligation in that suffix when at most two slow quadratic reads remain.

0324 compares rank of the actual parity adjacency to raw active vertex count.
Its rank-major masks and nullity variables cannot be substituted for the
frozen proof's raw-support major and near masks. The reported exclusions of
the two 36-product direction profiles still require the indicated
program-to-rank and selected-component steps. Even granting both exclusions
provisionally leaves the other product families. 0325 reconstructs constituent
quadratic tags on the same execution values, but its appearance bound
requires a separate trace certificate. The cap-448 rows do not establish the
required third-finalization profile or the certificate. Neither incomplete
bridge was applied as a universal constraint.

The fixed-path ablation preserves original credits, output masks and exact
tier counts. Freeing spill placement restores all 21 rows. The distinct
repair moves two or three product seeds into a slow accumulator before
the high-address cut and re-solves the read counts instead of retyping a
product as high rank. The separate ordered rank model propagates integer
upper and lower rank bounds through every write and tests the same suffix
read list at each cut. It rejects all archived and repaired paths after
requiring the cheap cell rank floors when no high import remains.
The scored 665 witness passes this overlay. These are fixed-shape
experiments, and the row-wide minimum spill placement remains open.
