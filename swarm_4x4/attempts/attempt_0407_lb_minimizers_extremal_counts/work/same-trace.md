# Trace and counter audit

The parent comparisons in `source-audit.sh` include every file in each
`Matmul4x4/Proofs` tree, the four `LowerBound.lean` entry files, and the IR
bytes against snapshot 0196. The peer source deltas have disjoint names.

Both temporal proofs start at `p.inputs.zip (symbolicInputs 4)` and sample the
two source ports before a write with the same `Spec.stepInst`. The Hall cut is
a boundary indexed by the number of executed instructions. The permanent-write
flag is defined by absence of a later write to an output destination.
`blocked_of_permanent_outputs` identifies the actual cut value with the
collected exit value. Its alternating rank is eight, so the address can be
included among the Hall cut's occupied cells. Epoch rank charges use the
quadratic instruction-port predicate `isQNonZero`. The corresponding Q4
counter omits exit reads, while R9, R16 and R25 include them. The fixed-skeleton
experiment uses prices on both ports and write-destination tiers, tracks
per-tier capacity, and leaves port choice and finalization time free.

For the graph join, P counts positions of the same ordered exact-wedge list
expanded into tagged rows, D counts its distinct physical endpoint directions,
and the integer profile's frequent count c is a lower bound on the number of
endpoints with at least four incidences. Each physical leaf has exactly one
neighboring slot. Select one representative for every physical edge with a
nonzero-tag leaf. Two leaves can share a representative only on an isolated
edge. Its leaf unit coordinate is in the exact parity-adjacency image in
every selecting character, by applying the adjacency to the partner unit.
If L is the number of nonzero-tag physical leaves and M is the number of
representatives, exactly 2M-L representatives are nonisolated. Each such
representative contributes at most once to the missing-coordinate count per
singular character. A character with 32 active endpoints has full row rank
on those endpoints. The remaining profile has two major and three near
characters, so the missing count is at most 5(2M-L). Lean checks the local
image fact, both list counts, and the final scalar contradiction. The joint
component and character-rank ledger for an arbitrary tagged program remains
to be derived in Lean.
