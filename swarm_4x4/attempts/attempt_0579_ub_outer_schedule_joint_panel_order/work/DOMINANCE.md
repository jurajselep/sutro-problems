# Same-address projection for the single-corner rectangle

In the tested gadget the two aggregate operands feed only the replacement
multiplication. The replacement product then feeds only the original target
output, with the three corrections on that output's path. The three pivot
products also feed their ordinary outputs.

Take any concrete allocation of a tested trace. Replace each aggregate
preparation ADD by a COPY of its target-side operand, to the same destination.
The replacement MUL now computes the original target product. Replace every
correction SUB by a COPY of its left operand, to the same destination. These
copies now forward the original target product or a correct partial sum of
its output, depending on the repair site. The original pivot paths and
all output addresses are preserved. All instructions continue to write the
same addresses, while the five deleted operand reads cost at least one
each. This is a classical schedule with at least five fewer cost units,
even if the original trace uses higher tiers, advances the preparations or
spreads the corrections out.

The projection needs the aggregate definitions to serve a single replacement
multiplication and its extra terms to be corrected on only one output path.
If an aggregate or the replacement product is used in different output roles,
substituting a pure source could invalidate an additional path.
