## Event projection

For fixed instructions, a cell's word has one bit per multiplication.
Lean uses consecutive multiplication indices. The Python replay uses instruction
indices, which only inserts permanently zero coordinates. A source read samples
the pre-write cell, including either or both ports when they alias the destination.
The destination is replaced after both reads. Final flags mark the last write
to each output address, and locked addresses remain readable. The final-set
bitmask indexes the actual exit list, so it retains identities through the replay.

In Lean, the ghost bank assigns a wedge to each multiplication. Decoding a
word XORs the wedges selected by its bits. Initially all words are zero.
Copy preserves the decoded alternating form, add/sub XOR it, and multiplication
has the output wedge as proved by the cached polynomial homomorphism.
The stable label lets every untouched cell retain both its word and its decode.
A weight-w word decodes to a form of rank at most 2w. Every expected output has
rank eight. Lean proves the weight-four guard at the permanent write itself
by propagating readiness back through the locked suffix. The static read charge
is preserved because the instruction and both source addresses remain in the
transition label. Exit reads use the same locked cells and addresses.

## Tier envelope

For an ordered skeleton, replacing each read by the maximum capped weight
among cells in its prescribed tier bounds any choice of operand. The scalar
rules use weight 1 for a product, the source bound for copy, and the sum of
the port bounds for add/sub, saturated at 4. These follow from
weight_singleton and weight_toggle_le. With fixed destinations the prior
bound for the overwritten cell is replaced. When a destination may move
within a tier, any cell there was either left unchanged or newly written.
The maximum of the old tier bound and new result bound therefore dominates
both possibilities. At tier one the old value is necessarily evicted.

Every ready final cell in tier k requires its own eligible write in tier k.
Their number is bounded by the count of eligible writes and the tier's
2k-1 distinct addresses. Exit tier vectors are enumerated under both this
ceiling and the original exact exit cost and cumulative counts above 4, 9,
16 and 25. With operand tiers fixed, those are necessary to preserve the
row's read-cost and cumulative read counters. Other row constraints can
only remove layouts from this envelope. Retaining a vector says nothing
about whether its writes can be assigned jointly.
