# Three-channel basis and the support obstruction

Write (z=(a_0+a_1, a_1+a_2, a_0+a_1+a_2)). Then
(a_0=z_2-z_1), (a_1=z_0+z_1-z_2) and (a_2=z_2-z_0).
Substituting these into the original dot product gives the paired operand
vector (w=(b_1-b_2, b_1-b_0, b_0-b_1+b_2)).
All three new products belong to the same output. It is valid to place them
at any three original product slots and keep the output reduction tree.

For a unit-coefficient unimodular 3×3 matrix with every row mixed, at least
one row has three nonzero entries. Otherwise all rows have even weight
modulo two and the matrix is singular. The seven-entry minimum is thus
row weights 2, 2, 3. The same argument applies to the paired inverse
transpose. The two weight-two supports are distinct by invertibility.
Up to row and coordinate permutation the support of the primal matrix
modulo two is exactly that of the tested basis. Its inverse transpose
modulo two is therefore, up to the same permutations, the support of the
tested dual. Unit coefficients make parity and integer support coincide.

A projection that replaces each linear preparation by a copy of one of its
sources can only choose from that channel's operand support. In the tested
basis, the first two paired supports intersect at the same single original
coordinate, so no three distinct diagonal products can result. The argument
applies to the entire minimal unit-coefficient family with this direct
copy projection.

`classify.py` independently enumerates all 3^9 unit-coefficient matrices,
checks the dual by integer cofactors, and partitions the 576 qualifying
matrices into one orbit under signed row and coordinate permutations. This
equivalence is algebraic. The scorer need not give equal costs to all signed
or permuted implementations.

## Allocation bounds

For each fixed interval trace, the integer replay prices every tier-specific
clique constraint with a nonnegative integer multiplier `p`. A value with
read count `r` placed in tier `t` contributes `10^6 r t` plus the sum of
multipliers for that tier's cliques containing it. Summing each value's
minimum contribution over tiers, subtracting the capacity charges
`sum(capacity * p)`, and dividing by `10^6` gives a lower bound by weak
duality. Round up because actual read costs are integers. Including an
unlimited tier at cost 8 makes this valid even if a physical program uses
addresses beyond the tiers in the witness allocator. A physical witness at
the bound certifies the tested family's minimum.
