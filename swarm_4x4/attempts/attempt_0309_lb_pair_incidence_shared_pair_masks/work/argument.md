# Five rank-major characters at (36,51)

The frozen attempt-219 count frontier has two cost-448 scalar rows admitting
(P,D)=(36,51). StrictIncidence.strict_cover excludes the old (35,50) and (36,48)
pairs. This check applies when at least five of the fifteen character adjacencies
have rank at least 34. The rank threshold is on the adjacency after cancellation,
rather than on the number of occupied operand directions.

Use one exact tagging rs and a repetition-free endpoint cover ks enumerating the
actual operand directions. TaggedAdjacency.program_active_factorization compresses
the adjacency on the raw active list to the invertible rank-32 target.
TaggedAdjacency.physical_entry computes the parity of the selected slot occurrences
of each unordered pair. ExactProducts collects only nonzero wedges, hence the
physical multigraph is loopless. Count every slot, even a zero-tag slot or a
repeated unordered pair. Write a_f for raw active size, r_f for parity adjacency
rank, B for physical degree excess above two, and S for total loss below the
8,12,14,15 visibility ceilings for physical degrees 1,2,3,≥4, respectively.
The degree sum and these ceilings give

    sum_f (a_f - r_f) + sum_f (r_f - 32) + 2B + S ≤ 12.

For d≥4 the ceiling 15 is at most 8+2d, which suffices for this inequality.
Five rank majors consume at least ten; thus B≤1. A zero restricted tag loses
at least four at any incident degree-one or degree-two vertex. A loopless slot
has two distinct endpoints and there is at most one vertex of degree >2, so no
slot can have a zero tag. Equal adjacent tags at a bivalent vertex similarly
lose four. All degree facts here use the original physical slot list.

## One branching direction

If B=1, there is exactly one degree-three vertex. Every active size is even:
the total (a_f-r_f) is zero and alternating ranks are even. The cubic parity
test contradicts this. The three restricted tags at the branch must be
independent, because S=0 and they light 14 characters. Choose a three-dimensional
space H of binary characters on which evaluations on these three tags give a
bijection to the eight triples of bits. On H the branch is lit seven times.
Every other vertex's visibility depends on at most two linear bits, so every
nonempty fiber of its evaluation has even cardinality and its visibility count
on H is even. Therefore the sum of a_f on H is odd. This counts raw activity
from the actual slots and applies even if a pair repeats and cancels.

## No branching

Now total active nullity is at most two. A repeated pair is an isolated
two-vertex component, since both endpoints have degree two. Its two tags are
distinct and nonzero by the visibility slack bound. Four characters select
both, canceling the pair and contributing two active-nullity units each.
Thus the physical graph is simple, with 15 path components and possibly cycles.

Fix a path component. Its active-nullity sum is at most two, since the
restricted adjacency splits by physical components and all summands are
nonnegative. The parity of its active size is the XOR of its vertex-visibility
functions, each depending on at most two linear bits. Its parity sum over
any affine three-dimensional hyperplane of characters is zero, since every
evaluation fiber of one or two linear bits there has even size. A nonempty
set of at most two characters of odd active size contradicts this: choose a
hyperplane containing exactly one of the members (or any containing the sole
member). Thus its active sizes are all even. Its alternating adjacency has
even rank, so any positive nullity is at least two, and happens at most once.

In a path, each maximal selected run gives the adjacency of a simple smaller
path, singular exactly when the run has even edge length. This is true on the
actual list by physical_entry and uniqueness of its slots on each pair.
Outside the possible single exceptional character, every run has odd length.
The strengthened version of attempt 103's path_tail_even tolerates that
exception. For distinct nonzero first two tags, four characters select both.
If a third tag differs from both, at least two characters select the first
two while missing the third. At least one such witness is outside the
exceptional singleton. Therefore the third must equal the first, and deleting
the first two tags preserves the odd-run condition on characters selecting the
first tag. The two-edge terminal case is impossible. It follows that all 15
physical paths have odd edge length and at least two vertices.

## Cycle and extension rank bounds

Use the short-cycle argument and enumerations from attempt 275 on the same
tagging. Each isolated simple short cycle has total local active nullity at
most two. The size-three and size-five scans leave no possibilities. For
sizes four and six, their inverse-zero triple restrictions require more
rank surplus than is available from the graph. Thus all surviving cycles have
at least seven vertices. These enumerations use all nonzero four-bit tags
including repeated tags, and the inverse triple test applies on the local
common image embedded by that component's vertex coordinates.

Take the rank-one GF(16) projector in the fixed pencil from attempt 103.
The coefficients are binary-independent, so all remaining slot weights are
nonzero on the very same physical list. The weighted adjacency compresses
to rank eight. The direction matrix has 32 rows, rank 32 since one binary
character compresses to rank 32, also rank 32 over the extension. Left and
right compression each lose at most 51−32=19 rank. Thus the 51-vertex
weighted adjacency must have nullity at least five.

Each odd-edge path has an even number of vertices and weighted determinant
the square of the product along its unique perfect matching, so it has
nullity zero. A weighted cycle contains a consecutive even principal path
of length in vertices one below its size if odd, two below if even. The
same matching calculation gives nullity at most one when odd and at most two
when even. At most 21 vertices remain for cycles, since the paths consume
at least 30. With o one-defect cycles and t two-defect cycles the weighted
nullity equals o+2t and 7o+8t≤21, forcing nullity at most four. This
contradicts the compression lower bound even before charging projection
loss. In particular the cases of zero projection loss on eight- and ten-cycles
do not help.

This eliminates the five-or-more **rank-major** subcase of (36,51) in the
mathematical argument. It does not assert that five support-major characters
give five rank-major characters. The component argument uses attempt 275's
finite short-cycle checks and its mathematical rank-surplus transfer.
