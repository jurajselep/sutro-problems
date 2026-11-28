# Conditional test of the first suffix product

The checked cut accounts for a permanent output above a threshold twice when it is read by an instruction after the boundary. Its exit read is distinct from that instruction read. Write R_S for instruction and exit reads above S, D_S for pending outputs above S, I_S for permanent output addresses above S read by a suffix instruction, B_S for cheaply placed initial addresses already read, and L_S for cheap live addresses. Then

    R_S ≥ 52 − 2S + D_S + I_S + (S − B_S) + (S − L_S).

At cap 438, R_16 = 20, so there are exactly 20 non-unread live cells. This follows directly by retaining the unrounded live cardinality in the cut sum. At S=9, there are at least seven exit addresses above nine. At least 41−R_9 of those locations are permanent and never read in the suffix, since D_9+I_9 ≤ R_9−34. The 14 rows give at least four such locations.

The following extension has not been linked to the program-level Lean proof.

1. In CutwidthM1's two clean panels, let q be the codimension of the span of the suffix multiplication operand masks on the H=20 non-unread cut cells. A permanently finalized address never read in the suffix is zero in every operand mask. This should give q>0 by tracking the coordinate in the forward trace. The existing proof uses a general invariant for operand provenance and does not state that zero-coordinate refinement.
2. The internal rank estimates give 16 ≤ q+a*b and q+2*a+2*b ≤16. The kernel-checked arithmetic in RankEquality.lean forces q=16 once q>0. The existing four-neighbor bound then leaves zero dimensions in the clean linear span. Every suffix multiplication projects to zero on the two clean panels. The 16 independent clean output forms must come from the projected quadratic parts of live cut cells.
3. Under Q4=0, any nonpermanent live quadratic cell must be at address at most four because it needs an instruction read. Some unread input affects four outputs, so there are at most 12 permanent outputs at the cut. Consequently exactly 12 permanent outputs above four and all four cheap cells are required to carry the 16 independent clean forms. Exactly four outputs are pending and each depends on that unread input.
4. Take the first suffix multiplication in the output dependency graph that generates a mixed term with that input, using read-before-write versions. None of the four pending outputs can be complete before this multiplication. The same 16 independent clean forms must still be carried immediately before it. Its clean projection is zero, so a cheap destination would overwrite a required independent carry. An expensive destination requires a subsequent quadratic read, since a single multiplication cannot be an entire output of alternating rank eight. This charge contradicts Q4=0.

The finite conditional test imposes Q4≥1 and removes two rows. The other 12 still admit occupancy witnesses, so checking these extra program-level steps would not raise the bound by itself.
