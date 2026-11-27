# Equality at the four-cell boundary

All 17 rows that survive the exploratory nine-cell Hall cut have c=0, N4=28, R16=20 and R25=8. Eight have P=35 and nine have P=36. The certified attempt-90 four-cell Hall projection by itself has 41 rows at cost 440.

The proof of UntouchedRank.missed_directions_for constructs the list of missed directions from initial addresses with zero traceNonMulQZHits. When that constructed list has length zero, every input address has a qualifying source occurrence. The 32 distinct positive input addresses require at least 28 above address four. Equality in N4 then requires exactly 28 initial addresses above four, exactly one qualifying source occurrence at each of them, and zero further qualifying occurrences at other expensive addresses. These address-level equality implications still need to be exported as Lean lemmas to use in a cost proof.

FourUse.traceNonMulQZHits charges a physical address whenever COPY, ADD or SUB reads a value whose quadratic component vanishes. An address can have been overwritten before the charged read. The predicate permits a zero linear component. Recovering the original direction at the time of that read requires a separate provenance argument. Missed directions are chosen witnesses; c=0 alone does not assert that no direction appears frequently as a product operand.

Probe the case of an overwritten input address first. Identify whether its single qualifying occurrence can pay for a derived operand arrival and the missing original basis contribution. If every surviving row forces an additional qualifying occurrence, the inequality N4>=29 would eliminate these 17 rows. Preserve any trace that realizes an overwrite without the extra charge.
