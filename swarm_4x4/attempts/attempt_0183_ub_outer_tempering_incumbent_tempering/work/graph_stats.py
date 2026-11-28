"""Summarize weak components and admission paths in the native graph."""
from collections import Counter
from pathlib import Path
import sys

prefix = Path(sys.argv[1])
orders = prefix.with_suffix(".orders").read_bytes()
stride = 224
assert len(orders) % stride == 0
keys = {orders[i:i+stride] for i in range(0, len(orders), stride)}
n = len(orders)//stride
assert len(keys) == n
parent = list(range(n))
depth = {}
roots = []
moves = Counter()
alternate_moves = Counter()


def find(v):
    while parent[v] != v:
        parent[v] = parent[parent[v]]
        v = parent[v]
    return v


for row in prefix.with_suffix(".edges").read_text().splitlines():
    if row.startswith("exit"):
        print(row)
        continue
    a, slot_a, b, slot_b, move = row.split()
    a, b = int(a), int(b)
    if move == "R":
        roots.append(b)
        depth[b,0] = 0
        continue
    parent[find(b)] = find(a)
    if move == "C":
        moves[move] += 1
        continue
    assert (b,int(slot_b)) not in depth
    depth[b,int(slot_b)] = depth[a,int(slot_a)] + 1
    moves[move] += 1
    if slot_a == "1":
        alternate_moves[move] += 1
    assert (b,int(slot_b)) in depth
components = Counter(find(v) for v in range(n))
print("orders", n, "admission edges", dict(moves), "from alternate", dict(alternate_moves))
print("seed vertices", roots, "weak component sizes", [components[find(r)] for r in roots],
      "components", len(components), "maximum admission depth", max(depth.values()))
