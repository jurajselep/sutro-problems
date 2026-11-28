# Quadratic refinement at tight polar rank

Use binary coordinates y indexed by physical operand directions. For a selector s, write
q_s(y) = Σ_(u,v,t) (s·t)y_u y_v, counting all contributing product slots with multiplicity, including square slots.
Assigning each input bit vector x to the evaluations E(x) of the operand directions
gives q_s(E(x)) equal to the selected matrix-product polynomial evaluated mod 2.
The equality follows by selecting the exact integer linear combination of product
polynomials for the outputs, or by extracting their homogeneous quadratic parts first.
Equal endpoint pairs give diagonal terms if present, which the probe supports.
The archived controls use the essential wedge list only.
FourUse.collectEssMulWedgesExact filters on qOfPoly prod ≠ qZero, and qOfPoly
is the alternating projection, so it omits squares with equal nonzero binary
operand directions. Those slots can change the signed sum while preserving
the polar rank. The mathematical rejection applies directly to a complete
tagged quadratic graph or to an essential graph whose omitted slots contribute
zero to this selector as a quadratic function. For example, changing the
diagonal at one bridge endpoint of the bridged-triangle witness changes the
reduced form a+b+ab to b+ab and makes the signed sum positive.
The bipartite target q_s on 32 input coordinates is hyperbolic for each of the 15
nonzero spread selectors because its 16-by-16 pairing matrix is invertible.
In paired coordinates, its signed sum Σ_x (-1)^q_s(E(x)) is 2^16.

If the graph polar rank is 32, the image of E is a 32-dimensional
nondegenerate subspace and the full graph space is its direct sum with the polar
radical R. The quadratic form adds across the direct sum by orthogonality.
Its signed sum is 2^16 times the signed sum on R. The latter is |R| if the
quadratic form vanishes there, or zero if it restricts to a nonzero linear form.
A negative signed sum therefore excludes the graph at rank 32. A negative sum
at higher rank does not give this exclusion, since the extra nondegenerate
summand can itself have negative signed sum.

# Branch excess two

This classification concerns simple effective graphs with distinct endpoints
and no diagonal terms before reductions. Let the branch excess be
Σ_v max(0, degree(v)-2). Removing a leaf x with neighbor y splits off a
hyperbolic two-plane, since xy + yL = (x+L)y. Remove isolated vertices and
continue to minimum degree two. These deletions do not increase branch excess.
Hyperbolic planes and isolated vertices multiply the signed sum by a positive factor.

For every length-three path segment a-u-v-b whose two interior vertices have degree
two, the identity au+uv+vb = (u+b)(v+a)+ab shortens the path by two and splits
off a hyperbolic plane. The endpoints may coincide, in which case ab is a square.
After shortening subdivided kernel edges, odd paths become a direct edge and even
paths become one interior vertex of degree two. Repeated edges cancel in GF(2).

A component of minimum degree two has even branch excess. At excess zero
it is a cycle, reducing to a square on one vertex for odd length or zero on two
vertices for even length. Thus excess zero or one before peeling cannot give a negative sum.
At excess two the sole branching component has one degree-four vertex or two
degree-three vertices. Suppressing maximal degree-two paths leaves a figure eight,
theta or dumbbell kernel. work/cores.py evaluates all twenty parity assignments.
Only the dumbbell with two odd cycles and an odd connecting path has a negative
sum. Its reduced two-variable polynomial is a+b+ab, with sum -2. Extra odd
cycle components make the whole sum zero. Two triangles joined by one bridge,
plus thirteen disjoint edges, give rank 32 and sum -2^16 with branch excess two.

The mechanism consequently cannot reject path/cycle-only controls. A branch
budget yielding two units can admit this obstruction, but forcing the precise
odd dumbbell in a frontier family is a separate program-level problem.
