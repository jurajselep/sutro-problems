RESULT  The Lean kernel proves L·max(0,2−|H|) ≤ total near failures ≤ Σ[f in U] (2 + selected branching excess) on a single tagging of every valid Sutro program. L counts distinct physical degree-one endpoints with nonzero tags, U has exactly 33 active directions, and H at least 34.

CHANGE  AllLeafFailures.program_double_count joins the actual degree-one saturation theorem in 128, the common inverse functional in 167, and the program-to-graph bound in 170. operational_leaf equates membership with the raw degree-one and nonzero-incidence tests. Each certified pairing failure belongs to U or H.

CHANGE  near_exact identifies every individual leaf's near failures with the exact four-bit functional evaluated outside H. mask_budget sums the exact minimum over all 16 functionals for the actual tag multiplicities. compatible_iff and incompatible_leaf_count connect directly to the native search's T(H).

CHECKS  bash work/check.sh rebuilds the graph and inverse dependencies with the repository's pinned Lean and audits the public statements. python3 work/replay.py checked 130 valid integer matmul programs with the official symbolic scorer, including 101 with positive near misses. The exact mask lower bound beat the coarse lower in 34.

DID NOT WORK  For a checked program with L=2, |H|=3, and |U|=8 the coarse lower was zero. The exact tag table guaranteed two near failures, while explicit inversion counted four. The separate 665 witness has no degree-one endpoints.

RISKS  A total-cost certificate still needs the application to every allowed degree profile and the multi-character visibility inequalities on compatible tags and nonleaves. The launcher's cost-447 projection is experimental.

NEXT LEVER  For the nonzero characters annihilating T(H), prove that their 32-active requirement forces sufficiently many visible incompatible leaves. Charge each such leaf's visibility count to incompatible_leaf_count, then cap it by the near branching bound.
