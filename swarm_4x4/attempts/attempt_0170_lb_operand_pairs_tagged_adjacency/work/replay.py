"""Compare the incumbent IR's selected adjacency contractions with GF(16) matmul forms."""
import hashlib
import json
import random
from functools import reduce
from operator import xor
from pathlib import Path

ATTEMPT = Path(__file__).resolve().parents[1]
source = (ATTEMPT / 'candidate' / 'best_4x4.ir').read_bytes()
lines = source.decode().splitlines()

def fields(row):
    return list(map(int, row.split(',')))

mem = {addr: (1 << i, 0) for i, addr in enumerate(fields(lines[0]))}
products = []
for line in lines[1:-1]:
    op, args = line.split()
    dst, *operands = fields(args)
    x, sparse_x = mem[operands[0]]
    if op == 'copy':
        mem[dst] = (x, sparse_x)
        continue
    y, sparse_y = mem[operands[1]]
    if op == 'mul':
        assert sparse_x == sparse_y == 0
        mem[dst] = (0, 1 << len(products))
        products.append((x, y))
    else:
        assert op in ('add', 'sub')
        mem[dst] = (x ^ y, sparse_x ^ sparse_y)
outputs = [mem[addr] for addr in fields(lines[-1])]
assert all(linear == 0 for linear, _ in outputs)

def gf_mul(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a & 16:
            a ^= 19
    return result

def coefficient(f, i, j):
    return (gf_mul(f, 1 << j) >> i) & 1

forms = [reduce(xor, (outs for ij, (_, outs) in enumerate(outputs)
              if coefficient(1 << bit, *divmod(ij, 4))), 0) for bit in range(4)]
rows = [(u, v, sum(((w >> n) & 1) << b for b, w in enumerate(forms)))
        for n, (u, v) in enumerate(products)]

def build_adjacency(ks, selected):
    result = [0] * len(ks)
    for u, v in selected:
        i, j = ks.index(u), ks.index(v)
        result[i] ^= 1 << j
        result[j] ^= 1 << i
    return result

def dot(a, b):
    return (a & b).bit_count() & 1

def contraction(ks, adjacency):
    x = [sum(((v >> i) & 1) << k for k, v in enumerate(ks)) for i in range(32)]
    xa = [reduce(xor, (row for k, row in enumerate(adjacency) if bits >> k & 1), 0)
          for bits in x]
    return [[dot(a, b) for b in x] for a in xa]

def omega(f, i, j):
    if i > j:
        i, j = j, i
    if i >= 16 or j < 16 or i % 4 != (j - 16) // 4:
        return 0
    return coefficient(f, i // 4, (j - 16) % 4)

all_keys = list(dict.fromkeys(key for u, v, _ in rows for key in (u, v)))
rng = random.Random(170)
counts = []
for f in range(16):
    selected = [(u, v) for u, v, tag in rows if dot(f, tag)]
    active = list(dict.fromkeys(x for r in selected for x in r))
    counts.append(len(active))
    reordered = all_keys + all_keys[:3]
    rng.shuffle(reordered)
    for ks in (all_keys, active, reordered):
        adjacency = build_adjacency(ks, selected)
        raw = [(ks.index(u), ks.index(v)) for u, v in selected]
        raw_support = set(raw) | {(v,u) for u,v in raw}
        assert all((i,j) in raw_support for i,a in enumerate(adjacency)
                   for j in range(len(ks)) if a >> j & 1)
        raw_degree = [sum((i==u)+(i==v) for u,v in raw) for i in range(len(ks))]
        assert raw_degree == [sum((ks.index(u)==i)+(ks.index(v)==i) for u,v in selected)
                              for i in range(len(ks))]
        assert all(a.bit_count() <= d for a,d in zip(adjacency,raw_degree))
        compressed = contraction(ks, adjacency)
        assert all(compressed[i][j] == omega(f, i, j) for i in range(32) for j in range(32))
        assert all(not (a >> i & 1) for i, a in enumerate(adjacency))
        assert all((a >> j & 1) == (b >> i & 1)
                   for i, a in enumerate(adjacency) for j, b in enumerate(adjacency))

controls = [(27, 134), (134, 27), (27, 27), (134, 201)]
adj = build_adjacency([27, 134, 201, 134], controls)
assert adj == [0, 4, 2, 0]
assert [sum((x==u)+(x==v) for u,v in controls) for x in (27,134,201)] == [4,3,1]
assert build_adjacency([27, 134, 201, 134], controls[1:]) != adj
print(json.dumps({'ir_sha256': hashlib.sha256(source).hexdigest(), 'products': len(rows),
                  'physical_directions': len(all_keys), 'active_directions_by_f': counts,
                  'characters': 16, 'cover_variants': 3, 'compared_binary_entries': 16*3*32*32,
                  'parallel_loop_duplicates_control': adj}, indent=2))
