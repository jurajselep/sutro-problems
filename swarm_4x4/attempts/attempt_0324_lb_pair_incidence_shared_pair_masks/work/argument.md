# Common operand map at the two remaining 36-product direction counts

The cap-448 frontier from attempt 219 leaves two rows each for (P,D,c)
equal to (36,51,0) and (36,52,1). Here c counts directions occurring in
at least four slots. The exclusion below is mathematical. Lean checks
the cited finite and scalar cuts and parts of the program transfer, while
the universal theorem still certifies 448.

## Active nullity and inverse failures

Use one exact tagged slot list, one distinct endpoint cover and one matrix
X with those directions as columns. The loopless physical graph may
initially have parallel edges and zero tags. For f nonzero let A_f be the
parity adjacency, with parallel edges XORed. Let a_f count all vertices
incident to at least one selected slot, including slots later canceled.
Let r_f be the rank of A_f and j_f=a_f-r_f. The target is the invertible
form Ω_f=X A_f Xᵀ. In particular r_f is even and at least 32. Set H to
the number of ranks at least 34 and J to the sum of j_f on all 15 nonzero
characters. Write B for physical degree excess above two, N for the
number of nonleaves, and Z for the number of leaves with zero tags.
Let F count failed inverse pairings of nonzero-tag physical leaves only
on characters of rank 32.

The endpoint and visibility identities give
```
N+B=72-D,
J+2H+2B+c+8Z ≤ 4D+288-480.
```
This uses the per-vertex inequality
v + 2(d-2)_+ + [d≥4] + 8[the star is a single zero tag] ≤ 4+4d,
where v is the number of nonzero characters making the star active.
Its visibility ceilings are 8,12,14,15 for physical degrees 1,2,3,≥4.
It is tight at a vertex of degree ≥4 only at degree four with visibility
15. This is the local budget in ContractedEndpointBudget. If the scalar
bound is tight, then each local bound is tight, since the only intermediate
inequality is Σr_f ≥480+2H (and possibly use of a lower bound on c).

On a rank-32 character, X is an isomorphism from im A_f onto the target.
Therefore A_f Xᵀ Ω_f⁻¹ X acts as the identity on im A_f. For an active
physical leaf u with partner v the u-th row has exactly its one selected
slot, so if e_u belongs to im A_f then X_vᵀ Ω_f⁻¹ X_u=1. Thus every
failed leaf is in a singular component of the raw selected physical
multigraph: A_f splits along these components, even if edges cancel.
There are at most j_f such components. A connected selected component
has at most two degree-one vertices plus its selected excess degree
above two by the degree sum and the connected edge lower bound. A
physical leaf active on f is degree one in that selected graph. If B_f
is the global selected excess, the number of failures satisfies
```
F_f ≤ (2+B)j_f,   F_f ≤ 2j_f+B_f [j_f>0].
```
All bounds allow singular components caused by cancellation or
multiple defects in the same component.

For each fixed leaf, the common operand columns give one four-bit
functional l, with pairing at f equal to l evaluated at f⁻¹ in GF(16).
Every nonzero tag has at least two failures for any l among its eight
selected characters. At most H can be rank majors. The physical leaf
count is D-N=D-(72-D-B), so
```
(D-N-Z)(2-H)_+ ≤ F ≤ (2+B)J.
```

## Cuts on the rank-major mask

Call a tag eligible if some inverse functional has all its failures
inside the rank-major mask. Every leaf of an ineligible nonzero tag
spends at least one unit of F. The mask tables from attempts 196 and
239 apply to an arbitrary character set, so rank can define this mask.
For an annihilator cut of size m in which any tag is selected at most k
times, each character has at least 32 raw active vertices. Leaf
visibility on that cut comes only from ineligible leaves, giving
32m ≤ mN+kF. This does not require that the annihilator cut be disjoint
from the rank majors. For H=2 use (m,k)=(7,4). For H=3 the available
annihilator cuts have (m,k)=(7,4),(15,8), or use the separate ten-cut
below. For H=4 either use an annihilator point with (m,k)=(1,1) or
use the ten-cut. The finite conditions are checked independently in
probe.py, including all 105, 455 and 1365 masks.

The ten-character cut Q is disjoint from the rank majors. For an
arbitrary tag and functional its leaf visibility on Q is at most four
plus its failures on Q. A bivalent star sees at most nine characters
and any higher-degree star sees at most ten, bounded by 9+d−2.
Summing gives an upper bound 4D+5N+B+Σ_Q F_f. Every cut character has
rank 32, so the lower bound is exactly 320+Σ_Q j_f. Consequently
```
320 ≤ 4D+5N+B+(1+B)J.
```
The subtraction of cut-local nullity is essential. It also allows
rank-32 characters with active size 34 or more, which the previous
size-33 argument could not charge.

## (36,51,0)

The scalar checks in RankMajorLeafCuts.exclude_51_low exclude H≤4 with
the bounds above. The nearest margin is 32≤29 in the H=4 annihilator
case. Attempt 309 proves the H≥5 exclusion by endpoint slack, short
cycle enumeration and GF(16) compression, allowing one branch. Its
assumptions use the same rank-major definition and the very same
tagged graph. Combining those cases excludes every realization.

## (36,52,1)

At H≤4, the scalar checks leave (H,B,J)=(1,2,9),(1,3,7),(2,2,7).
Each saturates J+2H+2B≤15, hence Z=0, c=1 and local visibility is tight.
The frequent vertex has degree four and four independent tags. At
most one character selects all four, so its contribution to B_f is
at most one except on that character, where it is two. All other
vertices together contribute at most B−2. Summing the selected
component bound over rank-32 characters with j_f>0 gives
F ≤ (1+B)J+1. The resulting maxima are 28,29,22, below the demands
34,35,25 respectively.

At H≥5, the rank surplus, branch excess and frequency charge force
H=5, B=2, J≤1 and leave at most one unused unit. There is one branch
of degree four, and its visibility is at least 14 because all other
local charges are nonnegative. Its incident tags therefore have span
three or four. The parity of a_f is the XOR of the star visibility
indicators. All nonbranch stars depend on at most two linear tests,
so on any three-dimensional linear subspace of the character space
their indicator sums are even. If the branch span has rank three,
the global parity sum is even (each star depends on at most three
tests). On a three-dimensional complement of the branch annihilator
the branch lights seven times, so there are at least two nonzero
characters of odd active size. If the branch span has rank four,
the branch lights seven times on every linear hyperplane. A putative
single odd character could be avoided by some linear hyperplane,
and zero odd characters is also impossible. Again at least two
nonzero characters have odd active size. Each gives j_f≥1 by
alternating rank parity, contradicting J≤1.
