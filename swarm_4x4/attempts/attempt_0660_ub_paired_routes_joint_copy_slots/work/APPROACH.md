# Winograd block and allocation bound

Replace eight monomials from an arbitrary two-row, two-contraction-index,
two-column restriction with the seven products of the 15-addition
Strassen–Winograd circuit. The remaining operations retain their dependencies.
A four-bit mask chooses which removed monomial's position receives each new
two-term output contribution. The cycle variants follow from the trace identity
tr(ABC) = tr(BCA) = tr(CAB), transposing the linear circuits with signed
reverse accumulation. Retiming can move block producers without changing
the exterior order. The alias experiments reuse already produced aliases of
the same scalar, then drop dead producers.

For a fixed SSA trace and replica graph, let w(v) count all reads of value v,
including exit reads, and let I(v) run from its birth to its final read.
A write occurs after all reads of its instruction. Therefore the new value's
birth is the next cut, which allows overwrite on the last read.
For a prefix of k physical addresses, any allocation's values in the prefix
have overlap at most k. The max-weight subset with this overlap equals the
max-weight union of k interval chains. On time vertices, consecutive arcs
have weight zero and interval arcs run from birth to one past final read
with weight w(v) and unit capacity. Integral k-unit flow and the overlap
constraint are equivalent by decomposition or interval coloring.

Writing W for the total read count and P(k) for this prefix maximum gives
W + sum_t (W - P(t^2)) as a lower bound. Prefix choices are independent,
so they need not form the nested sets required by a physical allocation.
Once t^2 reaches the peak interval overlap, all further deficits are zero.
This makes the screen valid without an address cap. Diagnostic exact
allocation enforces each of eight tiers separately and colors intervals
within each tier. The independent scorer checks the emitted address trace.
