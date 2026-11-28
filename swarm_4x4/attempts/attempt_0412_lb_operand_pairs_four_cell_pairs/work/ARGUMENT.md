# Re-entry and slow use

A direction starts cold unless it is resident in the cheap prefix. A resident
direction becomes lost when the last cheap alias disappears. The first exact
demand while lost consumes a slow-source token. A restoring write before demand
instead saves one credit, which the next demand consumes provided the direction
remains resident. A new loss discards any earlier restoration credit. Demands
read the pre-instruction state, and writes update the post-instruction state.

Without a slow debit, the non-cold states are exactly the directions that have
had a cheap appearance. Induct on the event list. The one transition that could
go from a non-cold state to cold consumes a slow debit. Consequently lack of a
slow debit is equivalent to every demanded direction with a prior cheap
appearance having some cheap alias at the demand cut. A direction can still
disappear at an intervening cut and re-enter before demand. Lean checks the
equivalence, the split of charges, the restoration-credit budget, and the
physical source and write lemmas.

## Fixed arithmetic and COPY order

The interval formulation colors each tier independently with capacities
1, 3, 5, ... . An SSA interval covers birth through its last actual read
inclusive. A cheap alias can extend to another demand cut if it is retained as
stale data. These optional ends suffice because an actual allocation can be
trimmed back to the greater of its last read and its last demand cut at which
the alias remains present. The resulting intervals are contained in the actual
occupancy intervals. Conversely, interval coloring gives a physical trace, with
possible extra stale aliases that remain beyond the modeled end until some
write overwrites them. Any such extra aliases can only help: every demand
after the birth of any cheap alias is already constrained to have a modeled
resident alias.

At a demand cut, each chosen cheap interval that has ended forces some cheap
interval for that direction to be present. If none has ended, a direction with
a previous cheap birth already has a present interval. Thus this encodes the
Lean zero test without requiring continuity between products.

In the equivalent-source variant, a routed COPY/MUL port chooses an earlier
SSA alias for the same input direction, a tier, and a covering interval.
All writes, including redundant copies, remain in their original order.
The output-source identities and the exact arithmetic products are pinned.

## Row 173 probe

For a fixed sampled linear history, enumerate pairs of distinct nonzero
directions present together before each write. Test a filter keeping all
events, one forbidding absent demands after any cheap appearance at tier
four, and one forbidding every demand preceded by last-copy loss at tiers
four and nine. Ignore quadratic writes, allow arbitrary sampled cancellation
masks, and omit product output routing, giving more product options.

For s=0,1, quotient the space of exterior coefficients by all candidate
events with at most s expensive ports. The dimension of the target output
subspace in this quotient is a lower bound on the number of actual product
events with more than s slow ports. Summing the two dimensions lower bounds
the slow ports. The 16 target vectors are the exact binary exterior
coefficients of the required outputs. In this sample every unrestricted
history already misses a tier budget, so the test cannot separate the
post-loss condition from ordinary product pairing.
