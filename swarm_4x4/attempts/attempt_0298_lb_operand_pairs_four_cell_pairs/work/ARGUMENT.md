# Pooled contraction Hall bound

Let P count exact product occurrences, D their distinct binary linear operand
directions, N0 the quadratic-zero nonmultiplication reads, M4 the
quadratic-zero multiplication reads above address four, and d the
quadratic-cancellation read charge of FourUse.cancellationReads.
Let c count initial basis directions absent from the quadratic-zero ADD/SUB
sources (the clean-basis list in CleanBasis.frequency).

## Four-cell accounting

Represent each quadratic-zero linear value by its formal binary vector.
There are 32 initial basis symbols. A COPY preserves the formal vector,
a quadratic-zero ADD/SUB with two quadratic-zero sources XORs the vectors,
and a multiplication has zero linear part. Each ADD/SUB with two
quadratic-nonzero sources and a nonzero, quadratic-zero linear result
introduces a distinct temporary basis symbol. Such an instruction needs
distinct source addresses, so at least one source exceeds address one.
The number of temporary symbols is therefore at most d. Substituting
their actual vectors gives the physical linear parts.

Start each symbol in its own component. For each pure ADD/SUB with nonzero
formal supports in different components, merge those components. If a
new temporary symbol is introduced during the scan, start it in a new
component. In the final partition every formal direction is either zero
or supported in one component. Call components containing temporary
symbols exceptional. With a merges and k temporary symbols there are
32+k−a components, at most k of them exceptional.

Let t count original singleton components that were read at least once
as quadratic-zero ADD/SUB sources, charging each at its first such read.
Before this read, a value containing that original coordinate is a copy
of its basis direction and also has that same formal basis direction.
This follows by induction: products have zero linear part, other inputs
do not have the coordinate, COPY preserves it, and the first ADD/SUB
capable of propagating it must read such a copy. In particular an
earlier temporary symbol cannot decode to a vector containing it. Two
distinct first singleton touches cannot share an instruction: two
quadratic-zero sources with those respective formal basis vectors would
merge their components. No first singleton touch can share a merge for
the same reason.

For the four-cell distinct-operand cover, every direction may be assigned
to one of the at most four initial cheap cells, an actual above-four
multiplication source occurrence, a temporary symbol introduction, or a
COPY/ADD/SUB capable of introducing the direction into the four cells.
Use the first exact operand occurrence of the direction. If that read
is cheap, assign it to the direction’s first cheap appearance at or
before the read. Otherwise assign it to the actual slow read. A COPY
from a cheap cell cannot make a first appearance. A first cheap appearance from pure
arithmetic reads two quadratic-zero sources. Each COPY or pure ADD/SUB
supplies at most one direction. These assignments are injective on
distinct directions because the supply carries only one direction.

A pure merging instruction spends two quadratic-zero reads and provides
at most one assigned supply. A charged singleton first touch in a pure
ADD/SUB spends two reads and supplies at most one; in a mixed ADD/SUB
it spends one such read and supplies none. The two charges are disjoint.
Each other charged COPY or pure ADD/SUB spends at least its assigned
supply. Thus any trace satisfies

    a + t ≤ K := N0 + 4 + M4 + d − D.

## Component demand and existence of a matching

For an input functional w=(X,Y), contracting each target quadratic form
gives the linear map on output character matrices T with components
(TYᵀ, XᵀT), up to transpositions from coordinate conventions. Its kernel
consists of maps vanishing on a rank(Y)-dimensional subspace and landing
in a dimension-(4−rank(X)) subspace. Its rank is
16−(4−rank(X))(4−rank(Y)). A nonzero w requires at least four products
incident to w, since an exact product gives one contraction vector and
the exact product wedges span the outputs. Rank is at most six only
when w is a rank-one matrix on one side and zero on the other.

Each physical product operand occurrence is its own supply slot. Assign
it to its formal component, whether its actual read address is cheap
or expensive. A singleton original component untouched by ADD/SUB
requires four slots: the coordinate never propagates to any other
component, including through temporary symbols. There are at most c
such singleton components. Waive the demand on the t touched
singletons. All other ordinary components contain at least two
original coordinates.

With d=0, fix two such coordinates u,v in an ordinary component.
Each of the three cuts u,v,u+v requires four incident product events,
hence at least four incident operand occurrences. A slot contributes
to at most two of the three cuts, so the component requires six slots.
All those slots belong to this component. Consequently every valid
trace has a matching: give each component its own four or six left
nodes, connect them to the slots for that component, and take distinct
slots locally. The components give disjoint neighborhoods. Forgetting
the labels on all 2P slots only adds edges. In this row relaxation:

    2P ≥ 6(32−a)−6t−2c ≥ 6(32−K)−2c.

## One temporary symbol

With d≤1, a functional supported in ordinary components and annihilating
the actual temporary vector vanishes on all exceptional slots. A
component of at least two coordinates has a nonzero functional in
this kernel and therefore at least four local slots. Call such a
component light if it has four or five slots. In its s≥2 coordinates
there exists a nonzero local functional whose slot weight is at most
three, since the average weight of nonzero functionals is at most
5·2^(s−1)/(2^s−1) ≤ 10/3. Its evaluation on the temporary vector must
be one, or it would require four local slots. For light components
pick one such functional each. They are independent by disjoint
support. Any sum of two annihilates the temporary vector and has at
most six incident slots, so is a one-sided rank-one matrix.

At most five independent functionals can have that property. Fix one
and add it to each of the others. The differences are independent
one-sided rank-one matrices, with rank-one pairwise sums. They all
lie on the same side if there are at least two differences (opposite
sides would make rank seven). Two distinct rank-one matrices whose
sum has rank one share a left or right factor. In a family with this
pairwise property the factor is common to the entire family: if some
pair shares a left factor and has different right factors, any third
outside that left factor would need to share both right factors.
A fixed-factor space has dimension four.

The five light components need at most a reduction of two slots each
to the preceding Hall demands. For a row relaxation, grant ten extra
wildcard slots to cover those reductions, and keep the ordinary six
(or four) left nodes. Match at least four to real local slots in each
light component, then match their remaining left nodes to the distinct
wildcards. This proves

    2P + 10 ≥ 6(32−K)−2c

for d≤1, without assuming a saved schedule or input labeling. For d=0
the ten wildcards are unnecessary. The cancellation and merge scan
argument is mathematical; the Lean module checks the zero-cancellation
local contraction and slot bounds.

Only the dimension of the span of the physical temporary vectors enters
the wildcard argument. It remains valid with multiple temporary symbols
whose physical vectors span at most one dimension: annihilating one
nonzero spanning vector kills every exceptional contribution. The bound
on the number of ordinary components still uses at most one exceptional
component per temporary symbol. Thus each of the remaining rows 91, 95,
and 173 requires at least two independent cancellation vectors.
Row 173 has cancellation charge exactly two, so both nonzero
cancellations must read one quadratic-nonzero source at address one
and one above it, each spending exactly one unit of that charge.
