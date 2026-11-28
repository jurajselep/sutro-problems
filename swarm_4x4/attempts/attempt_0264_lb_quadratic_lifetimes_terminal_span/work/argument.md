# Residual ranks and quadratic reads

At a permanent-write cut, split each unfinished output into the contribution of
cut versions and the contribution of the actual suffix multiplications. Group
outputs by alternating rank of the cut contribution. A root is a nonzero cut
version or a fresh nonzero product. A root is mandatory for an output if all
other roots available before the output's deadline fail to span that output.

In the ancestry of each output, drop zero quadratic nodes and treat unary nodes
as edges. Reversing the graph from a target reaches its mandatory roots, since
the reached roots span that target. Every binary node can join at most two
components. Thus a connected group of (r) mandatory roots costs (r-1) binary
nodes. If the execution merges several disjoint mandatory groups into one
component, the sum of their separate (r-1) bounds only weakens the resulting
connected-component bound. Distinct output forms unequal to any eligible root
also require distinct binary nodes. Take the maximum of those two counts.
Impose this count on each prefix ending at an output deadline.

For the tier relaxation, the resident versions and write ranks are fixed. A
nonzero add or subtract uses one or two quadratic operands. One operand must
match the result's rank signature. Two operands occupy different addresses and
satisfy all three rank triangle inequalities for the global form and each of the
sixteen masked forms. These masks are linear projections onto the monomial
supports of the sixteen outputs. They can increase rank, so the solver evaluates
their ranks separately. Every mandatory root must be selected by its deadline.
Minimizing the cheap count, the expensive count, and weighted combinations gives
valid floors because the physical operand selections satisfy all constraints.

For a one-cell bound after the third cheap permanent write, restrict both form
indices to the four A variables and four B variables of the selected unfinished
output. This principal restriction kills the three settled outputs and preserves
the rank-two bound for a fresh product. The selected output still has rank eight.
Thus each projected binary node needs an expensive operand. If at most one such
read occurs, the backward ancestry reaches at most two roots. This is impossible
when the two largest eligible projected root ranks sum to less than eight.
The Lean lemmas check the rank inequalities, the physical charge at such merges
and the backward demand length inequality. The trace probes compute the graph
and verify the corresponding ancestry and tier counts.
