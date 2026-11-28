"""Project the incumbent's exact symbolic operations into the residency model."""
import sys
from pathlib import Path

from resident_witness import BASE, HIGH_FREE, replay

sys.path.insert(0, str(BASE.parents[3]))
from matmul import matmul as mm


def quad(poly):
    return int(any(len(term) == 2 and term[0] != term[1] and coeff % 2
                   for term, coeff in poly.items()))


ir = (BASE.parent / "candidate" / "best_4x4.ir").read_text()
inputs, ops, outputs = mm._parse(ir)
last_write = {args[0]: index for index, (_, args) in enumerate(ops)}
memory = {a: {(index,): 1} for index, a in enumerate(inputs)}
path = []
for index, (kind, (dst, *sources)) in enumerate(ops):
    if len(sources) == 1 and kind != "copy":
        sources.insert(0, dst)
    operands = [memory[a] for a in sources]
    result = (operands[0] if kind == "copy"
              else mm._POLYNOMIAL_BINARY[kind](*operands))
    q = quad(result)
    final = dst in outputs and index == last_write[dst]
    reads = tuple(a if a <= 4 else HIGH_FREE + quad(value)
                  for a, value in zip(sources, operands))
    path.append(("add" if kind == "sub" else kind, reads, dst if dst <= 4 else 0,
                 q, final, kind == "mul" and bool(q)))
    memory[dst] = result
counts, masks = replay(path)
assert masks[-1] == sum(1 << (a - 1) for a in outputs if a <= 4)
assert all(quad(memory[a]) for a in outputs)
print(f"cost={mm.score_4x4(ir)} instructions={len(path)} exits={len(outputs)} counters={counts}")
print("Final mask changes:", [m for i, m in enumerate(masks) if i == 0 or m != masks[i - 1]])
