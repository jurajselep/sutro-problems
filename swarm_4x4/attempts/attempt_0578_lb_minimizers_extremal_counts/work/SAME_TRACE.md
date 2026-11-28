# Parent comparison and cut definitions

The complete recursive source comparisons are in parent-0559-proofs.diff and
parent-0560-proofs.diff. Both parents have 90 Lean proof files. Compared with frozen
snapshot snap_0196_adeae94f_479ce782, parent 0559 adds OppositePanelDeadline and
changes RankLossGates and RankLossResult. Parent 0560 adds UnopenedFlattening.
Both change LowerBound only by adding their import. The other six named tree
comparisons are available alongside these comparisons.

The frozen IR and the two parent IRs are byte-identical to candidate/best_4x4.ir.
The Lean theorem applies to arbitrary valid programs. It takes the pre-pivot
memory, pivot, post-pivot memory and tail from RankLossBoundary.boundary and
uses one separator on that tail. The cut width exclusion uses the address-16
read budget for that same split.

Both parent coordinate maps use 4*i+k for A[i,k] and 16+4*k+j for B[k,j].
The joined unopened mask tests the original input address against the physical
source list. The through-pivot mask uses the same address list with the pivot
appended. RankLossGates and RankLossResult retain the parent's public read-floor
signature.

The product list is FourUse.collectEssMulWedgesExact. Its output-sensitive
quadratic liveness is preserved in the split, including repeated occurrences.
The copied split proof comes from attempt 0540's CutMatching.exact_split.
The new proof uses reads_source and noVar_ops1_trace to show that pre-cut pure
reads have zero coordinates on the unopened mask, so prefix products contribute
zero generators. Both flattening quotas count occurrences from the same run,
with a separate restricted rank for each occurrence at each boundary.

The Z3 projection imports the four physical profiles and models a one-sided
rank-one separator. Feasibility in this projection is only a statement about
its integer and Boolean constraints. The six scored controls are independently
replayed using exact quadratic liveness to compare the two physical cuts.
