# Classical projection of the tested encodings

For a row encoding, a form writes (A_{r,k}+A_{d,k}) to a temporary address.
At each selected receiver product, the extra term is (A_{d,k}B_{k,j}).
Only the receiver tree propagates that extra term. Its decoder subtracts the
donor tree's sum over precisely the selected set of contraction coordinates.
The column case uses the same identity with the row and column roles exchanged.

Keep any physical allocation of the encoded trace. Change each form add to
a copy from the receiver-side source, and change the decoder sub to a copy
from its left source. Keep both destinations and all other instructions and
outputs. The new receiver products and reductions are classical by
distributivity. Donor outputs still evaluate to their original sums because
the only modifications are to the receiver path. Each replaced instruction
removes one positive-cost donor read, with no change in write cost or exits.
Even an in-place copy is valid and can be eliminated for another saving.
Thus every encoded trace in this family has a strictly cheaper classical
implementation for the same address layout. This compares schedules
pointwise and applies to arbitrary positive addresses and to retimings that
preserve the encoding/decoding dependencies.

The projection can still matter as a way to generate classical schedules
with different routes. work/project.py also measures projections that fuse
copies into their consumers and allow exact re-coloring.
