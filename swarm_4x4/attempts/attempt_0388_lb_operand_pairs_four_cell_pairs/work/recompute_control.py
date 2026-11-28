"""Realize a two-cut test by recomputing the two broken directions."""
from pathlib import Path

from interval_probe import probe, read_trace
from matmul import score_4x4

rows = [set(s) for s in ("ab", "cw", "xy", "ad", "bc", "ef", "uv", "de", "fr")]
kept = {"b": (0, 4), "c": (1, 4), "e": (5, 7), "f": (5, 8)}

base = Path("candidate/best_4x4.ir").read_text().splitlines()
inputs = [int(a) for a in base[0].split(",")]
assert max(inputs) < 100
def old_addr(i):
    return inputs[i] if inputs[i] > 4 else 100 + inputs[i]

sources = {"a": [old_addr(0), old_addr(1)], "d": [old_addr(2), old_addr(3)]}
sources.update({v: [old_addr(i)] for i, v in enumerate("bcefrwxyuv", 4)})
prefix = [f"copy {100+a},{a}" for a in range(1, 5)]
cells = {a: None for a in range(1, 5)}
seen = set()
returns = []
product_boundaries = []
for t, demanded in enumerate(rows):
    wanted = demanded | {v for v, (lo, hi) in kept.items() if lo < t < hi}
    assert len(wanted) <= 4
    for v in sorted(wanted - set(cells.values())):
        cell = next(a for a in cells if cells[a] not in wanted)
        operands = sources[v]
        op = "add" if len(operands) == 2 else "copy"
        if v in seen:
            returns.append((len(prefix), op, v))
        prefix.append(f"{op} {cell}," + ",".join(map(str, operands)))
        cells[cell] = v
        seen.add(v)
    addresses = [next(a for a in cells if cells[a] == v) for v in sorted(demanded)]
    product_boundaries.append(len(prefix))
    prefix.append(f"mul 110,{addresses[0]},{addresses[1]}")

assert [(op, v) for _, op, v in returns] == [("add", "a"), ("add", "d")], returns
restore = [f"copy {a},{100+a}" for a in range(1, 5)]
program = "\n".join([base[0], *prefix, *restore, *base[1:]]) + "\n"
Path("work/recompute_control.ir").write_text(program)
physical_products = list(read_trace(Path("work/recompute_control.ir")))[:len(rows)]
initial_masks = {old_addr(i): 1 << i for i in range(len(inputs))}
masks = {v: sum(initial_masks[a] for a in src) for v, src in sources.items()}
for expected, reads in zip(rows, physical_products, strict=True):
    assert {value for value, _ in reads} == {masks[v] for v in expected}
    assert all(1 <= address <= 4 for _, address in reads)

certified_cuts = [
    (2, [("a", 0, 3), ("b", 0, 4), ("c", 1, 4)]),
    (6, [("d", 3, 7), ("e", 5, 7), ("f", 5, 8)]),
]
for cut, crossing in certified_cuts:
    assert len(rows[cut] | {v for v, _, _ in crossing}) == 5
    for v, start, end in crossing:
        assert start < cut < end and v in rows[start] and v in rows[end]
assert max(end for _, _, end in certified_cuts[0][1]) > min(
    start for _, start, _ in certified_cuts[1][1]
)
score = score_4x4(program)
print("verified score", score, "synthetic product boundaries", product_boundaries)
print("returning recomputations", returns)
print("interval bounds", probe(rows))
