# Copy replacement for alternating shifts

Let the two classical products be (ab) and (cd). With (s=1) or (-1), replace them by
((a+sd)b) and ((c-sb)d). Their contributions after both have entered the output
sum are (ab+cd+s(db-bd)=ab+cd). Interchanging the A and B sides gives the
other orientation used by the probe.

For any physical schedule of this transformation, replace the instruction
forming (a+sd) by a copy of its first source, which already holds (a).
Replace the instruction forming (c-sb) by a copy of its first source, which
already holds (c). Keep destination addresses, issue points and all
remaining instructions. Every write still occurs exactly where it did before,
including writes that overwrite one of the sources. The unchanged
multiplication instructions now compute (ab) and (cd). This remains valid
if the two forms were issued earlier or used input replicas different from
those in the control. Removed copies from the control need no restoration
because the two replacement instructions read the same first sources.

The cost drops by the sum of the tier costs of the discarded second operands.
Consequently a transformed cost of 664 would already imply a classical
schedule of cost at most 662. On the best emitted layout the two costs are
3 and 2, yielding a valid classical schedule at 669 from the 674 witness.

The replacement relies on each mixed value serving a single original
operand role. A form shared by uses that require different original
inputs would need a different argument.
