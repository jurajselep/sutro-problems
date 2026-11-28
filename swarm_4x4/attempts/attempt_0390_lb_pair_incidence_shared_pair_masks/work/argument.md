# Simultaneous inverse-triple rank charge for physical leaves

Let P count slots, D count distinct directions, B be total physical excess
degree above two, and Z count physical leaves with zero restricted tag.
Count all slots in degrees, including zero tags and parallel edges. The
product list is loopless and covers the D directions. For character f,
let A_f be its parity adjacency, a_f its raw occupied size, r_f its
adjacency rank, j_f=a_f-r_f, and e_f=(r_f-32)/2. Define J=Σj_f, E=Σe_f,
and C_f=Σ_v (selected degree_f(v)-2)_+. Set C=Σ C_f. Every r_f is at least
32 and even because the compressed target is nonsingular and A_f is
alternating.

## Common-image rank charge

On W_f=im A_f the intrinsic alternating inverse form is
B_f(A_f x,y)=xᵀy. It is well-defined because y belongs to W_f. For the
common operand map X, the section S_f=A_f Xᵀ Ω_f⁻¹ satisfies XS_f=I, and
B_f(S_f z,y)=zᵀΩ_f⁻¹ Xy. Thus W_f splits orthogonally into im S_f and
ker(X|W_f), and the restriction of B_f differs from XᵀΩ_f⁻¹X by a form
of rank at most 2e_f. For an inverse-zero triple T the sum of these
intrinsic forms on the common image therefore has rank at most
2Σ_{f∈T} e_f.

For any active physical leaf u attached to v, A_f e_u=e_v. If e_u also
belongs to W_f, then B_f(e_v,e_w)=[u=w] for every e_w∈W_f. For a triple
T, choose one representative leaf per physical edge whose representative
is active and lies in W_f for all three f. The partners are distinct:
if two selected leaves u,w had the same partner, their rows in A_f
would agree and e_u could not be in its image. The partners and chosen
leaves are disjoint, because their only possible overlap is an isolated
edge, for which we chose just one endpoint. On their 2m coordinate
vectors, the sum of the three forms has block matrix [D I; I 0].
Indeed, the leaf–partner block is the same identity in all three forms
and the partner–partner block vanishes in all three. This matrix is
invertible: multiplying a kernel vector first gives zero on the leaf
block from the bottom equation, then zero on the partner block. So
m≤Σ_{f∈T} e_f. The argument simultaneously charges all qualifying leaves
and allows higher adjacency ranks.

## Summing over characters

Choose one leaf per physical edge with nonzero leaf tag, once globally.
The number M chosen is at least (D-N-Z)/2, where N counts nonleaves.
The finite GF(16) table has 35 inverse-zero triples, 30 of which jointly
select at least one tag. Each nonzero tag is jointly selected by four
triples, each character belongs to six of the 30 triples, and each
visible (tag,character) pair appears jointly in at most two of them.
Consequently 4M≤6E+2U, where U counts occurrences of chosen active
leaves whose coordinate is outside the image. An unavailable coordinate
lies in a singular raw selected component. Each such component has at
most two leaves plus its selected branch excess, by the connected edge
lower bound. The number of singular components is at most j_f, since
parity cancellation cannot connect different raw components and every
singular component contributes at least one dimension. Hence U≤2J+C.
These arguments count only true physical leaves in the raw selected
multigraph, for which the selected degree equals one. In particular

    2(D−N−Z) ≤ 4M ≤ 6E+4J+2C.                         (1)

## Eliminating the branch charge

At a degree-d direction let v be its number of active characters,
b=(d−2)_+, and z indicate a degree-one zero tag. Put
s=4+4d−v−2b−8z, which is nonnegative by the star visibility ceilings.
For d≤2 the contribution to C is zero. For d≥3, put p for the count of
characters selecting exactly one of the d slots. The character-to-slot
evaluation map has rank q≤4. Its image contains at most q coordinate
units, and each unit has 2^(4−q) preimages. Thus p≤8 (also for q=0).
Every nonzero slot tag is selected eight times, so the contribution to
C is at most 8d−2v+p ≤ 8+8d−2v = 4b+2s. Summing gives C≤4B+2S, with
S=Σs.

Since Σa_f=480+J+2E and the physical degree sum is 2P, the definition of
S gives the exact identity

    J+2E+2B+8Z+S = 4D+8P−480.

Together with N+B=2P−D, inequality (1) yields

    2(2D−2P+B−Z) + 2E + 32Z ≤ 4(4D+8P−480),
    2B + 2E + 30Z + 1920 ≤ 12D+36P.

## Surviving tuples

At (P,D)=(36,51) the right side is 1908, and at (37,48) it is 1908.
At (36,52) it is 1920, but a frequent direction has degree at least four
and forces B≥2. All three archived cap-448 tuples are impossible for
every realization. For (38,46,0) the right side is 1920, forcing B=E=Z=0.
All aggregate inequalities must be equalities in that case. In particular
2M=D−N−Z, so every nonzero-tag leaf must be paired with another physical
leaf on its own edge. Such an isolated edge has both coordinate vectors
in every image where it is active, hence U=0. But 4M≤6E+2U=0, a
contradiction. This also excludes every realization of (38,46,0).
