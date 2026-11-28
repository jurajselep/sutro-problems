# Trace and counters

The common state is `List.zip p.inputs (symbolicInputs 4)`. Hall uses the
ordered `collectEssMulWedgesExact` run on `p.ops` and `p.outputs`.
The parity proof's tagged rows project to that exact list in the same order.
`List.length_map` and `SaturatedLeafRows.distinct_map_pairs` identify its
product and distinct-direction counts with those in the Hall row.

The archive's frequent counter `c` counts the directions from
`UntouchedRank.missed_directions_exact` used in the read-tier projection.
The Hall witness `clean` comes from `CleanBasis.frequency` and counts
basis directions missed by pure ADD/SUB sources. They are independent
variables in the join. The parity condition uses the certified lower bound
on degree-at-least-four directions in the exact tagged list.

Both Hall instances use the same `traceNonMulQZero 0`, `cancellationReads`,
and `HallInjection.mixed`. The two threshold-specific MUL read counts
are `traceMulQZero 4` and `traceMulQZero 9`. The latter is bounded by the
former and by `r9 + c - 31`, where `r9` includes exits. The Hall supply
and footprint budget share the threshold-four linear MUL count. The
footprint linear-read total also includes `traceNonMulQZero 4`, while
its quadratic-read total is `traceCount isQNonZero 4` over the operations,
excluding exits. The exit count above four is `e4`.

Footprint splits are lists `pre ++ mid ++ tail = p.ops`. Their entrance
states are obtained by running `pre` and `mid` from the same initial
memory. For the free-cut probe each interval uses its own read increments
from cumulative counters, at most four cheap entrance slots, and at most
one external quadratic slot per high quadratic read. The probe omits
linear entrance losses, so successful integer splits are only witnesses
to the resulting relaxation.

The paired-producer lemma charges all reads outside the selected prefix
at its threshold. Those paid source versions can overlap reads already
charged by the footprint budget, so no additive charge was imposed.
It would independently contradict the archived count `r25 = 10` if its
certificate supplied the Lean lower bound of 11 for the same trace. The
peer proof requires the span and independence witnesses as premises.
