# Residual rank classes and operand images

Fix a physical execution and a finalization cut. Split each quadratic wedge
over GF(2) into a cut component and one component per subsequent finalization
epoch. Multiplication places its wedge in the current epoch. Addition and
subtraction XOR the corresponding components, and a copy preserves them.
At each unfinished output's permanent write, the cut component is its
residual. Group the nonzero residuals by alternating rank. For each group,
retain the coordinates appearing in any residual in the group.

For a resident version, project the columns onto the coordinates of a group
and concatenate the projected rows across all epoch components, using the
same row index in every component. An image is the span of these stacked
rows. The equation A + B = C implies that each of the three images is
contained in the sum of the other two. A copy requires equality of images.
These tests distinguish operands with equal scalar rank and equal output-block
ranks. The cheaper per-epoch variant checks the projected image of each
component separately.

At each instruction, retain all charged operand tuples that pass the
epoch/block baseline and the new image tests. A physically zero wedge is
uncharged even if its tags are individually nonzero. The relaxation
coalesces choices by their charged operands, so a zero-wedge completion
can differ across tests. This can only admit extra tuples. The exact physical
tuple passes each test because its forms satisfy the original equation.
The deadline constraints and the minimum number of merges are inherited
from attempt 325. CP-SAT minimizes cheap reads, expensive reads, and two
weighted combinations separately.

A physical operand tuple at a given instruction is independent of whichever
earlier cut was used to compute its tags. Intersecting the candidate sets
from several cuts at that instruction therefore preserves the physical
tuple. Count the read only once over the suffix of the first cut. The later
cuts supply feasibility constraints, so overlapping suffixes do not contribute
separate read charges.

The measurements fix the resident versions, their epoch forms, and the
output deadlines. They prove floors on those traces and provide conditional
read charges in Lean. An increase of the unconditional bound would require
a structural argument applying the charge to the feasible programs in the
cost-448 projection.
