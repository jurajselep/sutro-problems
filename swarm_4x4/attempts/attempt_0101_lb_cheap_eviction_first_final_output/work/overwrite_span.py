"""Measure the linear-span predicate at each threshold's first input overwrite."""
from pathlib import Path
import sys
from reverse_overwrite import load


def reduce_mask(mask, pivots):
    while mask:
        pivot = mask.bit_length() - 1
        if pivot not in pivots:
            break
        mask ^= pivots[pivot]
    return mask


def probe(path, threshold):
    inputs, ops, _ = load(path)
    memory = {address: 1 << i for i, address in enumerate(inputs)}
    written = set()
    cut = None
    pivots = {}
    missing = []
    for step, (op, dst, *sources) in enumerate(ops):
        if cut is not None and op == "mul":
            missing.extend(
                (step, a) for a in sources if a <= threshold and reduce_mask(memory[a], pivots)
            )
        start_cut = cut is None and dst <= threshold and dst in inputs and dst not in written
        old_mask = memory.get(dst, 0)
        lhs = memory[sources[0]]
        memory[dst] = (lhs if op == "copy" else
                       0 if op == "mul" else lhs ^ memory[sources[1]])
        written.add(dst)
        if start_cut:
            cut = step
            for address, mask in memory.items():
                if address <= threshold or address not in written:
                    reduced = reduce_mask(mask, pivots)
                    if reduced:
                        pivots[reduced.bit_length() - 1] = reduced
            print(f"cap={threshold}, step={cut}, dst={dst}, rank={len(pivots)}, "
                  f"old_outside_span={bool(reduce_mask(old_mask, pivots))}", end="")
    if cut is not None:
        print(f", outside-span cheap mul reads={len(missing)}, first={missing[:1]}")


for cap in [1, 4, 9, 16, 25]:
    probe(Path(sys.argv[1]), cap)
