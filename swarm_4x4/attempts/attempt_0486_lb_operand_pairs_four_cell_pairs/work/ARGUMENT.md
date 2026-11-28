# Four-cell Hall graph with mixed-source cancellation supplies

Use the linear and off-diagonal quadratic projections over GF(2) from
`FourUse`. A pure value has zero quadratic projection. Fix any valid trace
and choose one actual exact MUL operand occurrence for each distinct nonzero
operand direction. The collected exact wedges have two pure nonzero operands,
so the representative exists. Also place one left vertex for each ADD/SUB
having at least one pure source.

Write S = 4 + M + N, where M counts pure MUL reads above address four and N
counts all pure non-MUL reads. Let d count above-address-one quadratic reads
at cancelling ADD/SUBs. Let B count ADD/SUBs with one pure source and one
quadratic source. The right vertices are four initial cells, the M and N
individual read slots, and at most min(d, 2^B-1) cancellation tokens. The
relaxed graph lets direction vertices use any right vertex. Reservations
use only the N pure non-MUL read slots. The fixed trace has a subgraph with
the following matching.

* A slow representative takes its own read. A cheap representative takes
  the first time its pure nonzero direction appeared in the four cells.
  Initially each cell can supply one direction. Later, a COPY can supply a
  first arrival only when its source is slow. A two-pure-source ADD/SUB
  can supply one first arrival with one of its two read slots. A cancelling
  two-quadratic-source ADD/SUB can supply one first arrival using a cancellation
  token. A mixed write has a nonzero quadratic projection. A MUL has zero
  linear projection.
* Reserve the only pure slot of each mixed ADD/SUB, and one of the two slots
  at each two-pure ADD/SUB. The latter leaves a separate slot for its possible
  first-arrival demand. Two different directions cannot claim the same
  first-arrival event. Distinct initial cells and physical read slots
  remain distinct even with the same instruction or address.
* For the raw cancellation bound, a nonzero linear result from two quadratic
  values requires distinct source addresses, so at least one is above one.
  Assign one such cancellation-read token from that instruction.
* For the mask bound, list the linear directions injected by the B mixed
  ADD/SUBs. At each step, every quadratic value has linear projection in
  the span of these injections. Initially there are no quadratic values.
  COPY propagates the property, MUL writes linear zero, a mixed ADD/SUB
  adds the current injection and a two-quadratic-source ADD/SUB adds two
  span elements. A two-pure ADD/SUB cannot create a quadratic value.
  A useful cancellation therefore belongs to the same span. Assign its
  direction the smallest nonzero mask representing it. Distinct directions
  have distinct masks. This argument accommodates arbitrary recomputation,
  coincident destinations, duplicate injections and repeated cancellations.

For the min bound select the cheaper of the two token systems and pad unused
vertices. Let A be the number of pure ADD/SUB read slots, so the number of
reservation vertices is (A+B)/2. CleanBasis supplies a count C with
A ≥ 32-C. Drop reservations to ceil((32-C+B)/2), then forget individual
direction and reservation origins. This yields the graph in the probe.
The raw and mask cover inequalities and the clean-basis frequency conditions
are proved together in MixedSupply.program_budget. The finite Lean table
checks the contradiction for each listed counter combination without a
cost assumption.

The component continuation uses the earlier proposal in attempt 427. Each
nonzero operand belongs to a coordinate component. A two-pure ADD/SUB can
merge two coordinate components. A mixed ADD/SUB can join a component to
the common auxiliary quadratic vertex, with the first attachment costing
zero coordinate merges. A touched final singleton uses one reservation at
its first touch, which cannot also merge input coordinates. If there are
a coordinate merges and t touched final singletons then a+t ≤ (A+B)/2.
The retained components each require six slots if nonsingleton and four if
singleton, by the three rank-four contractions for two coordinates and
their sum, or by the singleton contraction. At most C retained components
are singletons, since a surviving singleton can only be touched as its
original basis direction. Distinct retained components match disjoint
exact slots, giving 6(32-a-t)-2C ≤ 2P. This continuation is a replay of the
earlier component argument. The current Lean modules certify the supply
graph and its archive exclusions. The cap-448 classification and program
construction of the component ledger are still outside the kernel score
theorem.
