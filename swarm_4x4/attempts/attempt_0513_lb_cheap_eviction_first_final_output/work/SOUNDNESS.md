The observed address set is the union of all operand and exit addresses.
Each observed cell has a presence bit, a rank in 0–4, and a permanent-write
bit. The rank is the alternating quadratic image rank in units of two,
rounded up and saturated at four. Every source is sampled before the old
destination is evicted. An initialized rank-zero cell remains readable.
A write outside the observed set leaves the observed state unchanged.

In Lean, `lift_step` uses the inversions of all four concrete instructions.
Copy preserves the rank. Add and sub obey subadditivity and their quadratic
part vanishes on aliased operands over F₂. A nonzero quadratic multiplication
has rank at most two and both source quadratic parts are zero.
`lift_run` marks precisely the last concrete write to each exit. Its guard
follows from the rank-eight expected output and the suffix leaving that
destination untouched. `finite_of_step` transports the instruction to the
finite slots. `finite_program` lifts the entire run and certifies that every
exit is initialized, marked, and rank four. `finite_read_price` retains each
port and its original cost, including repeated ports.

For CP-SAT, the current rank variable for each address is carried unchanged
unless that address is chosen as destination. Presence is equivalent to
being an input slot or having an earlier write. For each exit the Boolean
seal indicators sum to one at termination and forbid a later overwrite.
The Python replay checks the resulting transitions independently. The
zero-rank test is exact on successful reads by `finite_zero_iff`. The
typed constraints fix n0, n1, n4, m4, q4, q1 and d and use the essential
product count as a lower bound on nonzero-quadratic multiplications.
Read addresses and exits already fix t0, e4, r9, r16, r25 and the price.
The model leaves the frequent-direction count c and operand directions
unconstrained.

In the same-tier probe the sink can receive any unobserved write. In the
cross-tier budget probe such moves carry zero relocation charge. Thus a
budgeted witness counts changed tiers of observed destinations only.
Solver status is empirical. The Lean negative certificates apply to
the fully fixed histories and the proof of the event map applies to all
valid programs with an observation set covering their reads and exits.
