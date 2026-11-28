# Retaining prefix coordinates at the seventh write

Take the cut immediately before the seventh permanent output write. Let
(W_1,W_2) be the two deduplicated linear arrival allowances, (Q) the number
of suffix quadratic imports, and (e) the number of retained quadratic
corrections. The existing trace accounting gives
[
W_1+W_2le 3N_4+M_4-56,qquad
dim L+ele 4+Q+W_2,
]
where (L) is the suffix linear operand span. The suffix output set has ten
entries, including the seventh. The prefix's input generators are unit
vectors. Their coordinate span (U) supports the first seven outputs,
including the seventh because its last write cannot be a single product
and its quadratic sources are already present at the cut.

The existing Loomis–Whitney bound supplies
(operatorname{minDimLW}(10-e)+ele 4+Q+W_2). Across the ten rows this
forces (20le W_1le21), so (U) contains at most 25 input coordinates.
The seven prefix outputs touch six total rows and columns. Up to transpose
their enclosing rectangle is 2×4 or 3×3. The support of those outputs
contains 24 coordinates, so at most one of the four inner panels can have
one additional prefix coordinate.

Let (E) be the output positions outside that rectangle. Every position
in (E) lies in the suffix. Choose a correction for each such output and
extend the choices linearly. Each correction is a combination of resident
quadratics, supported on (U), and the (Q) external quadratic imports.
The kernel (K) of the map to external coefficients has codimension at
most (Q) inside the coefficient space on (E). A subspace of (K) of
codimension exactly (Q) suffices for a lower bound.

For any coefficient vector in this subspace, the suffix operand span
contains the contractions of its output sum with the associated
prefix-supported correction. For panel (k), let (D_k) be the span of
contractions of the uncorrected sum at missing coordinates, and let
(P_k) project onto that panel's missing coordinates. The exact vectors
in (D_k) lie in (L), since the correction vanishes at those contraction
indices. All projected contractions at indices of panel (k) lie in
(P_k L). Thus each panel contributes at least
[
dim D_k-dim P_k D_k+dimlangle P_k(	ext{all panel contractions})
angle .
]
The first term after subtraction lies inside (U) in that panel, and the
last term lies in the panel's quotient coordinates. The projected contractions are supported in a single panel in the full
quotient by \(U\), and the four panels have disjoint coordinates there
as well as inside \(U\). Therefore these lower bounds add. The probe
enumerates each codimension-(Q) kernel by its RREF annihilator, once for
each canonical rectangle and optional extra coordinate.

The two rank-equality trials both have a 2×4 rectangle, (Q=1), (e=1),
(W_1=20), and (dim Lle24). For every possible kernel in these trials,
exact contractions force all 16 B directions and the quotient contains all
eight missing A directions. It follows that (Lcap U) is precisely the
B subspace. Two distinct output positions inside the prefix rectangle are
in the suffix (the seventh and the one inside position not yet completed).
Their quadratics lie in the prefix support. Every nonzero combination of
the two has an A-direction contraction, so it cannot have its image inside
(Lcap U). They are independent modulo the quadratics with image in
(L), forcing (ege2).

The Lean cut-data theorem exposes the unit prefix, the suffix operand
allowance, and quadratic correction provenance. The finite kernel and
rank enumeration and its equality closure still require a Lean proof.

## Replay

From the attempt directory:

```sh
../../scripts/extremal-scan joint-reserve cases 439 > work/minimum_439.tsv
python3 work/rank_rows.py
python3 work/retained_rank.py
LEAN_PATH="$PWD/work/olean" lean work/CheckRank.lean
```
