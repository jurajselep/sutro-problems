RESULT  Any valid locked 4×4 program admits a single tagging of the exact physical products, with Ω_f = X A_f Xᵀ for every character. At 33 active directions, failing physical leaves number at most two plus the selected raw branch excess.

CHANGE  TaggedAdjacency constructs X from actual directions and binary A_f by summing selected products modulo two. The same X works across all characters on a common cover. Projection to the incumbent activeKeys gives the same identity. A surviving entry has an originating selected row in either orientation. A degree-one physical endpoint contributes the advertised unit row.

CHANGE  PhysicalCharacterBudget.program_near_budget derives the 33-active bound from the actual valid program. It supplies the matrix premises of attempt 172, including exact raw degrees, edge support, the actual pairing, and the unique-neighbor row. The raw edge list preserves parallels and counts a self-loop twice.

CHECKS  The pinned Lean kernel rebuilt this package and the graph modules against the existing base library in three seconds. Fifteen axiom audits use only propext, Classical.choice, and Quot.sound. Run bash work/check.sh from this attempt. An independent replay reconstructed the 64 products and the tags of the frozen cost-665 IR, matched 49,152 matrix entries on full, active, and reordered duplicate covers, and checked raw degree, cancellation, and edge support. Run python3 work/replay.py.

DID NOT WORK  The 665 incumbent has exactly 32 active directions in every nonzero character, so it exercises the factorization and does not provide a numerical near-character example. A separate control covers loops, oppositely oriented parallel edges and a duplicate operand slot.

RISKS  A new total-cost bound still needs the multi-character and degree-profile arithmetic of attempt 165, including the treatment of 34 or more active directions.

NEXT LEVER  Sum program_near_budget over the characters with 33 active directions using the exact failure count of attempt 167. Relate the selected degrees to the tag-rank and branching budget of each degree profile in attempt 165.
