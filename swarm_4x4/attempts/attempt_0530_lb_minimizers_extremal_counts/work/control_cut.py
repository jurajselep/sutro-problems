"""Compute the locked off-diagonal projection on the valid frozen witness."""
from pathlib import Path

from join_probe import cut_metrics, last_full_cut, peer


def wedge(a, b):
    result = 0
    for i in range(32):
        for j in range(i + 1, 32):
            if ((a >> i & b >> j) ^ (b >> i & a >> j)) & 1:
                result ^= 1 << (32*i + j)
    return result


program = peer.ir(Path(__file__).resolve().parents[1] / "candidate/best_4x4.ir")
memory = {a: (1 << i, 0) for i, a in enumerate(program["inputs"])}
writes, ranks = [], []
for op, dest, ports in program["events"]:
    reads = [memory[a] for a in ports]
    if op == "mul":
        linear, quad = 0, wedge(reads[0][0], reads[1][0])
    elif op == "copy":
        linear, quad = reads[0]
    else:
        linear, quad = (reads[0][0] ^ reads[1][0], reads[0][1] ^ reads[1][1])
    memory[dest] = linear, quad
    writes.append(dest)
    ranks.append(int(bool(quad)))
for i, dest in enumerate(program["exits"]):
    row, col = divmod(i, 4)
    target = sum(1 << (32*(4*row+k) + 16 + 4*k+col) for k in range(4))
    assert memory[dest] == (0, target)
witness = dict(writes=writes, ranks=ranks)
cut = last_full_cut(program, witness)
assert cut is not None
width, prefix = cut_metrics(program, witness, cut)
assert width >= 35
print(f"frozen control: last full cut {cut}, incoming width {width}, earlier >25 reads {prefix}")
