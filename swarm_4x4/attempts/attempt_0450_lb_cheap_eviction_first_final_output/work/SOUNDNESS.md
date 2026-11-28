# Ordered tier residency

The Lean module proves that every successful concrete instruction projects to
a rank transition, and that every valid program gives a complete such trace.
The alternating quadratic form is represented by zero for the zero form,
otherwise by the least image-rank bound in units of two, saturated at four.
This preserves the classification of each read as quadratic or quadratic-free.
Linear inputs start at zero. Copy preserves rank, multiplication contributes
at most one unit, and addition or subtraction is subadditive. Both ports read
the old state. A permanent write marks the address after replacing its old
contents, and the suffix cannot overwrite it. The four-unit guard follows
from the final output at that same address. Reading the same address twice
preserves two paid ports. The abstract trace retains the ordered operands and
destination, so changing physical addresses only within their original tiers
preserves fixed port prices.

## Interval encoding of a fixed tier skeleton

For a matching concrete run choose the cap-four rank of the actual result
at every version birth. The write at instruction i is born at time i+1.
It survives up to the next write to its address, or through the exit
boundary if no later write occurs. Use this physical lifetime as the
half-open model interval. Even an unused definition is present at birth.
A rank-positive read at time i selects the actual preceding write version.
Its tier matches the read's tier and its interval contains i. A rank-zero read
can choose the anonymous option, since every final resident has rank four
and the concrete read therefore has a nonfinal address. Initial versions
have rank zero and can also be represented by this option.

At an integer time the concrete active write versions in each tier have
distinct addresses. Tier k has precisely 2k-1 addresses. The model omits
initial zero-version intervals, which only frees capacity. The interval
choices above thus satisfy every cumulative constraint. The last write
to each exit is permanent, and outputs have distinct addresses. Mark exactly
these versions. Their intervals cover the exit time and their birth times
give the entire chronology of occupied final subsets. Exit counts and
cost are those of the matching tier skeleton. The optional counters count
each read separately using the exact zero flag of the operand/result.

## Tier-one kernel check

The separate computable scan retains the maximum rank envelope ever written
in each tier except tier one, where it replaces that envelope at every
write. Lean proves the invariant for all traces and requires the endpoint
envelope to be at least four for every used output tier. The scan depends
on instruction kinds and source and destination tiers only.

The 21 supplied skeletons each have four exits at addresses at most 4.
A concrete run with that exit count and distinct outputs must use address 1.
The tested skeletons all end at two rank units there. This excludes those
skeletons even under the untyped read model. It supplies no exhaustive
enumeration of chronologies compatible with the 21 aggregate rows.
