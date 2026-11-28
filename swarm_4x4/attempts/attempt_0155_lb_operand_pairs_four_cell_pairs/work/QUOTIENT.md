# Four-cell quotient rank

For a product group starting at a cut, let R be the span of the four resident
linear components. Project by any linear map with kernel R. Nonmultiplication
writes to addresses 1–4 that read above address four contribute at most one
projected direction apiece, since only the resulting linear form enters the
cells. Cheap-only instructions stay inside the current span. Products write zero
linear component. The rank of projected cheap product operands is therefore
bounded by the number of outside-fed four-cell writes. For the rank of all
product operands, add the direct product reads above four.

## Aggregate row relaxation

The snapshot's two-segment accounting gives integer budgets
`W1+W2 <= 3*n4+m4-56`. At the cut just before the kth permanent output write,
the prefix coordinate span U has dimension at most `4+W1` and supports the
first k outputs. The kth output uses a copy, sum, or difference of prefix
values, since its image rank is eight and a product has image rank at most two.
The suffix has `17-k` output constraints, including the kth output. The hybrid
span bounds the number of suffix linear generators by `4+Q+W2-e`, where Q is
bounded by q4 and e is the effective quadratic correction count.

Any external quadratic collected by `collectSeg2Hyb` is read before its address
is written in the suffix. It was already present at the cut, just like resident
quadratics. The prefix image bound therefore puts every correction's image inside
U. By symmetry, contracting at a missing coordinate eliminates every correction
exactly. Contracting at any coordinate and projecting to missing coordinates
also eliminates every correction.

Fix one inner panel. If it has a missing B coordinate, contracting at that
coordinate in each of its four output positions yields all four A unit vectors.
All four positions belong to the suffix, because no prefix output can use that
missing B coordinate. Dually, a missing A coordinate forces the four B units.
Every missing A or B unit also occurs in the projected suffix contraction span,
supported in that panel alone. With a missing A and b missing B coordinates,
these anchored constraints are independent across the four panels.

There is also a common constraint across the panels. Choose a correction for
every suffix output and extend linearly. The kernel of this map has dimension at
least `17-k-e`. Write the output coefficients in that kernel as 4×4 matrices.
Let r be the dimension of the column span of all matrices and c the dimension of
their row span. Then `r*c >= 17-k-e`, since the kernel lies in the tensor product
of these two spans. At each panel, exact contractions of the kernel put these
same r and c dimensions in the suffix operand span.

Combine the bounds by taking, in each panel, at least `4 if b>0 else max(a,r)`
on the A side and `4 if a>0 else max(b,c)` on the B side. To justify summing,
first take the exact contraction spaces, supported in single panels and sides.
Then add the projected coordinate directions modulo U, counting only their
dimension in excess of the projection of the exact contraction spaces.
The resulting sum is bounded by `4+Q+W2-e`.

The scan minimizes this sum over all rectangular prefix supports, possible
missing-coordinate counts per panel, and r,c with the required product.
It allows any layout covered by those counts and ignores the identity of
earlier cheap outputs. Each cutoff is checked independently. The Python
test checks the arithmetic implications of this contraction argument.
The cached Lean modules check the local arrival theorem, provenance of
hybrid reads, and exact and projected contractions of an anchored correction.
The mixed panel bound and its integration into the row certificate remain
outside Lean.

## Reproduce

Run `sh work/replay_rows.sh` and `python3 work/check_trace.py` from the
attempt root. The replay writes per-row margins and the strongest cut into
`work/quotient_*.csv`. Positive margins exclude a row. The cap-444 snapshot
projection starts from the rank-loss rows and applies the combined, Hall,
and strict paired-cover conditions in the frozen LowerBound. The cap-447
visibility variant applies the optional P≤38 condition from the shared
frequent-surplus benchmark.
