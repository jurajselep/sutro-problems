# The actual tagged adjacency at (37,48)

The strict incidence bound in the accepted snapshot is (120<D+2P) when
(D>P). It excludes (35,50) and (36,48). Attempt 219's archived cap-448
frontier retains nine scalar rows at (37,48). Attempt 252 already gave a
mathematical exclusion of this tuple. This attempt checks its missing
singular-component dimension count on the actual ordered slots, together
with the rank-32 inverse leaf test and the scalar path and cycle replay.

## Slots and the component count

Fix the one restriction to the GF(16) pencil of an exact tagging as in
attempt 103. For character (f), keep the raw active vertices touched by
selected slots. The adjacency (G_f) on them sums the alternating two-endpoint
matrices of all selected slots. In particular parallel selected slots cancel
in pairs, in either orientation. A zero restricted tag selects no slot in
any character. An isolated raw active vertex created by cancellation is
retained and contributes one null direction. The factorization
(U_fG_fU_f^t=Omega_f) uses those same coordinates.

Suppose the rank of (G_f) is (r_f). A section of its image, together with
a readout of the section, gives an encoding of (r_f) bits. Each singular
connected component of the effective graph supplies a nonzero vector
supported on that component and in the kernel. Pick a pivot where each
vector is one. The pivots read an identity submatrix because the components
are disjoint. XOR a section lift of the first bits with the sum of marked
null vectors selected by the remaining bits. Applying the adjacency and
reading the section identifies the first bits. Subtracting that lift and
reading the pivots identifies the remaining bits. The resulting injection
gives (r_f+k_fle a_f), where (k_f) is the number of singular components
and (a_f) is the number of raw active vertices. Lean checks this via
`component_rank_charge` and checks the physical specialization at width 32
via `active_component_charge`.
The program wrapper `program_component_charge` constructs the shared tagging
from the ordered list of exact wedges of a valid trace.

When (r_f=32), (U_f) is a bijection from the image of (G_f) to
the target. The inverse in that image is (G_fU_f^tOmega_f^{-1}).
If (e_x) lies in the image and row (x) is the unit row at (y),
reading coordinate (x) of the inverse-image identity gives the inverse
pairing of (y) with (Omega_f^{-1}x) equal to one. Lean verifies the
identity on the actual slot leaf via `missed_slot_leaf_outside_image`,
using an injective 32-bit image code as its upper-rank certificate.
A nonsingular block would supply (e_x), so every failure lies in a
singular block. A connected block has at most two leaves plus its degree
excess above two. Its parity edges are backed by actual slots, so this
excess is at most the whole physical graph's branch allowance (B).
The bound also covers isolated raw active vertices, which contain no
degree-one leaves in the effective adjacency. Summing
(F_fle(2+B)k_f) gives (Fle(2+B)sum_f(a_f-r_f)). The
Lean aggregate takes the graph component certificates and local leaf
capacities as hypotheses.

## Rank slack at the selected tuple

A repeated operand pair could be merged into one slot with XOR of the
restricted tags. A zero restricted tag could be deleted. Either operation
preserves all fifteen pencil expansions, even when a merged tag becomes
zero. The strict tagged incidence proof of attempt 252 then applies to
36 slots covered by the same 48 directions and gives a contradiction.
Thus the full slot graph at this tuple is simple, and every edge has
a nonzero restricted tag. Exact wedges exclude loops.

The physical degrees give (26-B) nonleaves and (22+B) leaves.
Their total visibility ceiling is (488-2B), by the ceilings
8, 12, 14, 15 on degrees 1, 2, 3, and at least 4. The fifteen
adjacency ranks are even and at least 32. If (H) ranks are above 32,
then (sum_f(a_f-r_f)+2H+2Ble8).
The inverse pairing catalogue requires at least ((22+B)(2-H)_+) failures
on the rank-32 characters. The seven-character cut at (H=2) gives
(224le 6(26-B)+B+4F). The single-character cut at (H=3) gives
(32le26-B+F). These use the rank demand of 32 on each cut, and
visibility charges only for leaves with at least one failure outside the
major set. See attempt 252's argument for the finite cuts. The checked
`rank_slack_37_48` theorem uses the actual component charge and these
scalar inputs to give (H=4), (B=0), and full image width on every
character. All degree-one and degree-two visibility ceilings are saturated,
so adjacent restricted tags differ.

## Paths, cycles and the weighted bound

Degree at most two decomposes the simple physical graph into paths and
cycles. Two adjacent nonzero distinct tags admit a character selecting both.
Every even active path run would give a binary kernel vector marking its
alternating vertices beginning at an endpoint. Every fully active cycle
would give an all-ones kernel vector on the cycle. In either case each
adjacency row sees zero or two marked neighbors. The checked
`kernel_of_paired_neighbors` lemma verifies this parity implication,
and `no_nonzero_kernel_at_full_width` forbids the resulting marker.
Attempt 103's `path_tail_even` then forces odd full paths, and selecting a
pair of adjacent triangle edges forbids triangles. The checked path lemma
takes extraction of the even-run marker from the actual path as input.

Over GF(16) use the rank-one spectral projector in the pencil. In the
basis (1,C,C^2,C^3) the coefficients are proportional to
((alpha^3+1,alpha^2,alpha,1)), from the quotient of
(x^4+x+1) by (x+alpha). They are binary-independent, so nonzero
restricted tags give nonzero field weights. Every odd-edge weighted
path has full rank by repeated endpoint expansion. An even principal path
minor bounds cycle defect by two, and by one on odd cycles.

For a four-cycle, impose equality of selection bits on consecutive pairs
of edges. At least three nonzero characters solve the two homogeneous
equations. In each of them any nonempty selection either contains an even
run or is the full cycle, so all four vertices are inactive. At defect two
the cycle loses two dimensions on projection to each such inactive set.
For a six-cycle the three equations yield at least one such character,
giving loss at least two at defect two. Thus attempt 103's local bound
(30delta_Cle9|C|+4sum_f L_{f,C}) applies to each cycle.

For the common full direction matrix (U), let (J_f) be the inactive
vertices and (L_f) the codimension of the projection of the weighted
image to (J_f). The kernel of this projection on
(ker Ucapoperatorname{im}G) has dimension at most (a_f-32),
since the active directions already span the rank-32 binary target and
still do over GF(16). The projected image of the intersection has
dimension at most (D-a_f-L_f). Therefore multiplication by (U)
on the left loses at most (D-32-L_f) dimensions. Symmetry and
(operatorname{im}(GU^t)subseteqoperatorname{im}G) give the same
bound on the right. The specialized target has rank 8, so
(8ge D-delta-2(D-32-L_f)), where (delta) is weighted nullity.
Summing the fifteen inequalities at (D=48) gives
(30delta-4sum_f L_fge240).

The (D-P=11) paths consume at least 22 of the 48 vertices. The
remaining at most 26 cycle vertices give
(30delta-4sum_f L_fle9cdot26=234) by component additivity.
`weighted_path_cycle_37_48` checks this final sum, with distinct budget
records for cycles of the same length. The component extraction and the
extension-field transfer here remain mathematical.
