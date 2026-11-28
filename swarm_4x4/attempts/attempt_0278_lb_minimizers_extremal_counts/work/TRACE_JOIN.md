# Shared trace and counters

The complete recursive source diffs for peers 0261–0264 are in
`parent-0261.diff` through `parent-0264.diff`. Each is against
snap_0196_adeae94f_479ce782. The witness IR is byte-identical across
all five trees. The four endpoint proof changes add imports.

The join instantiates the peer graph and the peer spill scan with the
same valid program, symbolic input memory, operation order and output
addresses. It uses the exact backward quadratic liveness in
`collectEssMulWedgesExact` and in `spilledProducts`. The graph lemma
preserves the ordered pair list, and each distinct endpoint in the Hall
argument belongs to that list. The rank argument and the spill ledger
count instruction source occurrences. The exit count is a separate
constraint on the number of final addresses inside the tier.

After a cheap product write there are at most S−1 other arbitrary
quadratic forms, plus the new wedge of rank at most two. Each further
slow quadratic read of rank at most two contributes at most two
generators. When all S cheap output slots are filled, the output-span
inequality requires at least eight generators modulo the arbitrary
forms. Two slow low-rank reads and the wedge contribute at most six.

The exact simple graph with 38 edges and 46 directions requires at least
31 quadratic-zero ADD/SUB source occurrences by the frozen clean-basis
theorem. At address four the resulting Hall slack permits zero returns,
and at most one of the two slow quadratic reads can pay for a spilled
product. At address nine, 37 total reads, at least 23 nonmultiplication
linear reads, and the same Hall bound force six slow linear multiply
reads and eight quadratic-or-exit reads. If there is a quadratic read,
it is the sole one and the nine output slots are full. This leaves no
spilled essential products above nine.

`join_counts.py` applies the ranked budget to the nine archived count
lifts. It allows zero pressure unless a separate constraint forces it.
`retime_probe.py` applies the new four-cell rank reserve to the stored
linear skeletons. `retime_nested.py` adds the nine-cell charge for anchor
175. Its solver status is UNKNOWN. None of these runs decides whether a
complete cap-448 program exists.
