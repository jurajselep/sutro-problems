# Exact tagged slots at the cap-448 (40,44,2) tuple

The accepted strict incidence inequality 120 < D+2P for P < D already
excludes attempt 103's two pairs. Attempt 219 retains (P,D,frequent) =
(40,44,2) at cap 448 on three projected read rows. This check concerns the
slice with at least three **binary adjacency ranks** above 32. Three
character supports of size 34 do not by themselves assert those ranks.

## Binary slack, repeated slots, and zero tags

Use one exact tagging of the ordered products, as in attempt 103. For each
of the 15 nonzero characters of the companion pencil, retain the raw active
vertices before forming the parity adjacency. Its compression by the shared
direction matrix is the invertible 32-dimensional target. Thus the rank is
at least 32 and is even, and the active direction count is at least the rank.

The sum of active counts has ceiling 4D+8P=496 before vertex penalties.
Relative to 4+4d, degree four costs 5, degree at least five costs at least
9, and degree three costs 2. Since two vertices have degree at least four,
the ceiling is 486. Three rank majors demand 3*34+12*32=486. Equality
forces exactly two degree-four vertices, no degree-three vertices, exactly
three rank majors and full adjacency rank on every raw active vertex list.
All local visibility ceilings are attained. The ordered exact wedges have
distinct nonzero endpoints, so the slot graph is loop-free.

At degree one, the restricted tag is nonzero. At degree two both tags are
nonzero and distinct. At degree four the four restricted tags are a basis:
no nonzero character annihilates them all. If a physical pair repeats, an
endpoint of that pair admits a character selecting exactly two copies of
the pair and no other incident slot, by this local independence. Its raw
active vertex then has a zero parity row, contradicting full rank. Thus the
graph is simple and every restricted tag is nonzero. The proof starts from
physical occurrence counts, including repeated products and zero tags.

The general Lean slot lemma needs neither simplification. It proves that
equal parity columns at two distinct covered directions yield a kernel
vector marking those two coordinates. The column formula XORs all selected
slots in both orientations, so repeated slots cancel in pairs and zero
restricted tags are dark. In particular two different selected physical
leaves at one hub give equal columns. Any two nonzero tags have at least one
simultaneously selecting character, including when the tags agree. Thus a
hub in the tight slice has at most one direct leaf.

## Paths and cycles

Every component avoiding the hubs is a path or cycle. Full binary width
forbids a selected even-edge run, since the alternating vertices beginning
at its endpoint give a kernel vector. A fully selected cycle has the
all-ones kernel vector. Attempt 103's path tag induction (path_tail_even)
then makes every full path odd in edge length. A triangle would be singular
on a character selecting any two adjacent edges.

For a four-cycle the paired equations give at least three nonzero
selectors. The possible patterns on cyclically ordered edges are
0000, 1100, 0011 and 1111. Each nonempty case has two distinct active
vertices with equal parity columns. Thus all paired selectors must be
dark. If the weighted cycle has defect two, each such selector loses two
projection dimensions. Three paired equations for six edges likewise give
at least one nonzero selector. Any proper nonempty paired pattern includes
an even run and the full cycle is singular, so that selector is dark.
With positive binary slack, a paired four-cycle selector can instead spend
at least one binary null direction. Writing N for summed binary nullity on
the raw active vertices of the cycle, the local bound then becomes
30*defect ≤ 36+4*loss+8*N. This relaxation is independent of the tight-slice
application.

Specialize to attempt 103's rank-one spectral projector over GF(16). Its
coefficients in the companion basis are proportional to
(alpha^3+1, alpha^2, alpha, 1) and are binary-independent, so all edge
weights are nonzero. Every odd-edge path is weighted nonsingular by endpoint
pivots. An even principal path bounds cycle defect by two, and by one on
odd cycles. The four- and six-cycle projection losses complete attempt
103's weighted inequality 30*defect ≤ 9*(2e-v)+4*loss for every clean
cycle. The same inequality holds on clean paths because their defect is
zero and 2e-v is nonnegative.

## Two-hub reduction

Follow every degree-two chain from a hub. It either ends at a leaf, returns
to the same hub (a loop chain), or ends at the other hub. Their internal
vertices are disjoint. Write l0,l1 for the loop counts, c for the cross
chain count, and ai=4-2li-c for the number of leaf arms at hub i. Write
oi for the number of odd leaf arms, x for the number of odd cross chains,
and qi for the number of odd loop chains.

Pivoting on two adjacent internal vertices preserves weighted nullity:
their principal two-by-two block is invertible, and the alternating Schur
complement creates a connecting edge of weight equal to the product of the
two outer weights divided by the pivot-edge weight. On a leaf arm, pivot
from the leaf inward. Even arms disappear and odd arms leave one exclusive
satellite with a nonzero entry at its hub. An even cross chain leaves a
shared satellite with nonzero entries at both hubs. An odd cross chain
contributes a nonzero direct edge, and direct contributions can cancel.
An odd loop chain reduces to just its hub, with no diagonal in the
alternating Schur complement. An even loop chain leaves one satellite whose
entry at its hub may cancel. The reduced order is
s = 2+o0+o1+(c-x)+(l0-q0)+(l1-q1).

The reduced rank is at least four if both hubs have exclusive satellites,
or if an exclusive and a shared satellite occur. The indicated two-by-two
hub-to-satellite block is invertible in each case, as is the principal
four-by-four block. Otherwise the rank is at least two if a shared or
exclusive satellite occurs, or if x=1. The last condition gives an
uncancelled direct edge. Use rank zero as the lower bound in the remaining
cases. This lower bound r permits vanishing effective even-loop entries
and does not require the direct cross-edge contributions to be distinct.

The original chains consume at least
emin = Σi(2(ai-oi)+3oi-2[oi>0]) + 2(c-x)+3x-2[x>0]+4(l0+l1)-q0-q1
edges. Only one leaf arm per hub can have length one, and the original
simple graph has at most one direct cross edge. Odd loop chains have length
at least three, and even ones length at least four. Counting each chain's
internal vertices and each terminal leaf gives v=e+2-l0-l1-c. Therefore
30*defect_hubs - 9*(2e-v) ≤ 30*(s-r)+18-9*(emin+l0+l1+c).
The right side has maximum 30 over the 420 finite parity profiles. The
maximal envelope is four length-two paths connecting the two hubs. The
forest-only restriction has maximum 18 across 57 profiles.

## Scalar contradiction

Let U be the common full operand map, G the weighted adjacency, and Jf
the inactive vertices at character f. The binary active columns span the
32-dimensional target and still span it over GF(16). In ker(U)∩im(G),
the subspace supported on the active coordinates therefore has dimension
at most af-32. The projection to Jf has image dimension at most D-af-Lf,
where Lf is the projection codimension of the weighted image on Jf. The
rank loss on the first multiplication by U is at most D-32-Lf. Symmetry and
im(G*U^t)⊆im(G) give the same bound on the second multiplication. The
specialized target has rank eight, so summing over all 15 characters gives
30*defect-4*ΣLf ≥ 30*(56-D)=360.

Defects and projection losses add over the components. Add the clean path
and cycle bounds and the hub bound, dropping the nonnegative hub losses.
The resulting upper bound is 9*(2P-D)+30=354, contradicting 360. The
extension-field rank and graph decomposition steps here are mathematical.
The Lean artifact checks the parity kernel witness and scalar cut.
