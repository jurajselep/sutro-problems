# Excluding the cap-448 physical tuple (40,44,2)

Let the ordered list contain 40 loopless product slots on 44 covered physical
directions, exactly two of physical degree at least four. Parallel slots and
zero tags are allowed. For one common operand map X the parity adjacency A_f
compresses to the invertible matrix Omega_f at every nonzero character f of the
GF(16) pencil. Thus its rank is 32+2e_f. Let a_f be raw active order,
j_f=a_f-32-2e_f, J=sum j_f, E=sum e_f, and C_f the sum of (selected degree-2)_+
over vertices. Write C=sum C_f. A singular component always means a component
of the raw selected multigraph, with singularity tested on its parity matrix.

## Two charges on the common operand map

Let U_f count selected physical leaves whose coordinate vector is outside
im A_f. Only singular raw components contribute. A component with v vertices
and m edges has exactly 2+(sum of degree excess above 2)-2(m-v+1) leaves.
Each singular raw component contributes at least one to j_f. Hence

    U_f <= 2j_f + C_f^sing <= 2j_f + C_f,

where C_f^sing counts excess only in singular raw components. At simultaneous
equality, each singular component has nullity one, is a tree, and every
selected degree-one vertex in it is a physical leaf outside im A_f. Also every
hub of selected degree at least three is in a singular component. These
statements apply to parallel slots since the leaf formula counts raw edges
with multiplicity.

Choose one nonzero-tag leaf representative per physical edge and let M be
their number. An isolated physical single edge counts once. Let I count the
nonzero-tag isolated edges, so M=L-I for L nonzero-tag physical leaves.
Let U=sum U_f. The common-image triple charge from attempt 390 gives

    4(L-I) <= 6E+2U,       4I <= 6E.

For completeness, on W_f=im A_f the intrinsic pairing is
B_f(A_f x,y)=x^T y. The section A_f X^T Omega_f^-1 gives an orthogonal
splitting of W_f with kernel of X of dimension 2e_f. Consequently B_f
differs from the pullback of Omega_f^-1 by a form of rank at most 2e_f.
On a triple where the three inverses sum to zero, choose representatives
active and in the image at all three characters. Partners automatically
lie in the three images. The partners are distinct: two leaves with the
same partner have identical adjacency rows and neither coordinate is in
the image. Representatives and partners are disjoint by the choice of one
leaf per physical edge. On those coordinates the sum of intrinsic forms has
block matrix [D I; I 0], so each qualifying representative consumes one
unit from the sum of e_f over its triple. Each nonzero tag selects four
inverse-zero triples, each character occurs in six relevant triples, and
a visible (tag,character) is jointly in at most two triples. Charge the
remaining triples to unavailable coordinates. Isolated edge coordinates
are always available when selected, giving the second inequality. Furthermore
if only one character has surplus then I=0: at least two of each isolated
tag's four triples avoid that character, since each character hits at most
two of those four triples.

For E=0, every visible failure of the physical inverse pairing at a leaf
requires its coordinate to be outside the image. This follows from the
same section, which then exhausts W_f. The leaf partner coordinate is the
adjacency column of the leaf. The common functional table in
InversePairingCharacter.minimum_failures therefore gives 2L <= U.

## Vertex accounting

Put B=sum (physical degree-2)_+ and Z=number of zero-tag physical leaves.
The degree identity is L=8+B-Z, and B>=4. Write v for a vertex's number
of visible characters and c for the sum of its selected excesses. The
ordinary visibility penalty 4+4d-v is at least 0,0,2,5,9,13 for d=1,2,3,4,5,6,
respectively, growing by at least 4 per degree thereafter. Zero-tag leaves
cost eight units. Thus d<=5, E<=3, and
 
    J+2E = sum a_f -480 <= 16-10-8Z.

For the sharper all-rank-32 bound, charge the combined deficit
delta=8+8d-2v-c. It is nonnegative at d=1,2; it is 16 on zero-tag leaves;
its minimum is 2 at d=3 and 4 for d=4 and d=5.
Summing the deficit gives

    2J+4E+C <= 32-8-16Z.

Here is a direct explanation of the star table. If p is the number of
characters selecting exactly one slot and z the number of zero tags, then
2v+c=8(d-z)+p. For evaluation rank q, the image in the slot coordinates
has p/2^(4-q) unit vectors. There are at most q such units, and if the q
units exhaust the image then all other coordinates are identically zero.
For d=3,4,5 with z=0 this gives p<=6,4,4, respectively. For z>0 use p<=8,
which suffices. At degree four attaining delta=4 requires z=0 and p=4.
With q=2 the star must consist of a triple repeat and one independent
tag; it has eight branching characters. With q=3, it has two independent
unit coordinates and a repeated tag on the other two coordinates, giving
six branching characters. With q=4 the tags are a basis and there are
five branching characters. The pairs (v,c) in these three cases are
(12,12),(14,8),(15,6). At d=2 attaining delta=0 requires distinct nonzero
tags. At d=1 nonzero tags have delta=0.

## Positive adjacency surplus

For E=1, a single character has surplus, so I=0. The triple inequality and
the combined deficit give
4(12-Z) <= 4L <= 6+2U <= 46-32Z, impossible.

For E=2, the ordinary budget leaves J<=2. It forces Z=0 and both hubs to
have degree four, because one degree-five hub and one other hub cost at
least fourteen. If any degree-three vertex occurs, its additional penalty
forces J=0 and U=0. Otherwise, if J<=1, the singular selected components
can see at most four total branch units, so U<=6. If J=2, all ordinary
visibility ceilings must be attained. The two hub stars are bases, so
each contributes at most three units on the at most two characters with
singular components (at most one character selects all four tags). Thus
U<=10. The isolated-edge bound gives I<=3, so
36 <= 4(L-I) <= 12+2U <= 32, impossible.

For E=3 the ordinary budget gives J=0 and Z=0, so U=0. Then I<=4, and
32 <= 4(L-I) <= 18, impossible.

## Zero adjacency surplus

With E=0, 2(8+B-Z) <= 2L <= U <= 2J+C <= 24-16Z. This forces B=4,
Z=0 and equality everywhere. There are two degree-four hubs, and every
other vertex has degree one or two; all bivalent tags are distinct and
nonzero. Each leaf has exactly two genuine inverse failures, and these
are exactly its missing-image occurrences. Both hubs attain delta=4.
If either hub has evaluation rank two, then J<=3 but that hub needs at
least eight singular selectors. If neither has rank two and one has
rank three, then J<=5 but that hub needs at least six singular selectors.
Here J equals v0+v1-24 by the leaf and bivalent counts. Hence both hubs
have independent tag bases and J=6.

Take any slot at a hub and call its tag t. In coordinates given by the
four evaluations at this hub, the four branch selectors taking this
slot are 1111 and the three weight-three vectors with a zero in one of
the other positions. They form a basis of the selector space: their
differences with 1111 give the other three coordinate units. Only t is
visible on all four. For each of these selectors the slot lies in a
singular raw tree and all selected degree-one vertices are missing
physical leaves. Its other endpoint cannot be physical degree one,
for then that leaf would miss four times rather than twice. If it has
degree two, the other slot must also be selected in all four selectors
to prevent a nonphysical selected leaf, so its tag would have to equal
t. This contradicts bivalent distinctness. Thus every slot of a hub
joins the other hub. Under the selector that selects all four hub tags,
the singular raw component contains parallel edges and is not a tree.
This final contradiction excludes all rank-32 realizations.

The graph argument uses neither a fixed incidence histogram nor a fixed
pairing. The Lean certificate accompanying it checks arithmetic
contractions and finite star/selector facts. Its remaining dependency is
the extraction of the all-nullity component equality from the exact slots.
