"""Replay a full-rank physical degree-four star excluded by twin leaves."""
from collections import defaultdict
import json
from pathlib import Path
import sys

work = Path(__file__).resolve().parent
sys.path.insert(0, str(work.parents[2].parent))
from matmul import matmul

def gf_mul(a, b):
    result = 0
    for _ in range(4):
        if b & 1:
            result ^= a
        a <<= 1
        if a & 16:
            a ^= 19
        b >>= 1
    return result

def dot(x, y):
    return (x & y).bit_count() & 1

output_tags = [
    sum(((gf_mul(1 << bit, 1 << j) >> i) & 1) << bit for bit in range(4))
    for i in range(4) for j in range(4)
]
outputs = list(range(33,49))
# At character 13, B02 has one selected use, and A00 has three.
# Replace A00*B02 with A00*(B02+D)-A00*D, for D=A01+A02.
# Move the invisible A00*B03 to a decomposition through E=A00+A03.
# Reuse the first split product in a zero expression tagged by output (0,3).
# That changes its tag from 4 to 6 while keeping E invisible at character 13.
ops = [('add', 52, 2, 3), ('add', 53, 19, 52), ('add', 56, 1, 4)]
for i in range(4):
    for j in range(4):
        out = outputs[4*i+j]
        for k in range(4):
            a,b = 1+4*i+k,17+4*k+j
            if (i,j,k)==(0,2,0):
                ops.extend([('mul', 54, a, 53), ('mul', 55, a, 52), ('sub', out, 54, 55)])
                continue
            if (i,j,k)==(0,3,0):
                ops.extend([
                    ('mul', 57, 56, b), ('mul', 58, 4, b), ('sub', out, 57, 58),
                    ('add', out, out, 54),
                    ('mul', 57, 56, 53), ('sub', out, out, 57),
                    ('mul', 58, 4, 53), ('add', out, out, 58),
                ])
                continue
            dst = out if k == 0 else 50
            ops.append(('mul', dst, a, b))
            if k:
                ops.append(('add', out, out, dst))

def csv(seq):
    return ','.join(map(str,seq))

ir = '\n'.join([csv(range(1,33)), *(f'{op} {csv(args)}' for op,*args in ops), csv(outputs)])+'\n'
score = matmul.score_4x4(ir)
(work/'cherry_witness.ir').write_text(ir)

# Versioned nodes carry a binary linear form and binary alternating polynomial.
memory = {k:k-1 for k in range(1,33)}
nodes = [(1 << i, frozenset(), (), None) for i in range(32)]
for op,d,a,b in ops:
    x,y = memory[a],memory[b]
    la,qa,_,_ = nodes[x]
    lb,qb,_,_ = nodes[y]
    if op == 'mul':
        assert not qa and not qb
        terms = frozenset((i,j) for i in range(32) for j in range(i+1,32)
                          if (((la >> i) & (lb >> j)) ^ ((la >> j) & (lb >> i))) & 1)
        node = (0,terms,(),(la,lb))
    else:
        node = (la ^ lb,qa ^ qb,(x,y),None)
    memory[d] = len(nodes)
    nodes.append(node)

live = set(memory[out] for out in outputs)
tags = defaultdict(int)
for out,tag in zip(outputs,output_tags):
    tags[memory[out]] ^= tag
rows = []
for i in range(len(nodes)-1,31,-1):
    _,q,args,edge = nodes[i]
    if i not in live or not q:
        continue
    if edge:
        rows.append((*edge,tags[i],q))
    else:
        for arg in args:
            if nodes[arg][1]:
                live.add(arg)
                tags[arg] ^= tags[i]

def rank(vectors):
    pivots = {}
    for v in vectors:
        while v:
            p = v.bit_length()
            if p not in pivots:
                pivots[p] = v
                break
            v ^= pivots[p]
    return len(pivots)

def inverse_apply(matrix, rhs):
    equations = [row | (((rhs >> i) & 1) << 32) for i, row in enumerate(matrix)]
    for col in range(32):
        pivot = next(i for i in range(col, 32) if equations[i] & (1 << col))
        equations[col], equations[pivot] = equations[pivot], equations[col]
        for i in range(32):
            if i != col and equations[i] & (1 << col):
                equations[i] ^= equations[col]
    return sum((row >> 32) << i for i, row in enumerate(equations))

root = 1
twins = [6, 6 ^ (1 << 18)]
star_tags = [t for a,b,t,_ in rows if root in (a,b)]
assert len(star_tags) == rank(star_tags) == 4
results = {}
for f in range(1, 16):
    parity = set()
    adjacency = defaultdict(set)
    counts = defaultdict(int)
    for a,b,t,q in rows:
        if not dot(f,t):
            continue
        counts[a] += 1
        counts[b] += 1
        parity.symmetric_difference_update(q)
        adjacency[a].symmetric_difference_update({b})
        adjacency[b].symmetric_difference_update({a})
    target = {(4*i+k,16+4*k+j) for i in range(4) for j in range(4) for k in range(4)
              if dot(f,output_tags[4*i+j])}
    assert parity == target
    if len(counts) != 33:
        continue
    ordered = sorted(counts)
    index = {v: i for i,v in enumerate(ordered)}
    adj_rows = [sum(1 << index[b] for b in adjacency[a]) for a in ordered]
    assert rank(adj_rows) == 32
    target_matrix = [0] * 32
    for a,b in target:
        target_matrix[a] |= 1 << b
        target_matrix[b] |= 1 << a
    failed = [v for v in ordered if counts[v] == 1 and
              not dot(next(iter(adjacency[v])), inverse_apply(target_matrix, v))]
    result = dict(active=len(counts), root_degree=counts.get(root, 0),
                  root_parity_degree=len(adjacency[root]), rank=rank(adj_rows), failed=failed)
    if f == 13:
        assert counts[root] == len(adjacency[root]) == 4
        assert all(counts[v] == 1 and adjacency[v] == {root} for v in twins)
        pair = sum(1 << index[v] for v in twins)
        assert all(not dot(pair,r) for r in adj_rows)
        assert len(failed) == 1 and failed[0] in twins
        component = {root}
        while (expanded := component.union(*(adjacency[v] for v in component))) != component:
            component = expanded
        component_mask = sum(1 << index[v] for v in component)
        component_rank = rank(adj_rows[index[v]] & component_mask for v in component)
        assert component_rank == len(component)-1
        result.update(kernel_support=twins, component_size=len(component),
                      component_rank=component_rank)
    results[f] = result
assert 13 in results
assert [f for f in range(1, 16) if all(dot(f,t) for t in star_tags)] == [13]
result = dict(score=score, products=len(rows), star_tags=star_tags, characters=results)
(work/'cherry_witness.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))

lean_ops = ',\n    '.join(f'.{op} {d} {a} {b}' for op,d,a,b in ops)
(work/'CherryWitness.lean').write_text(f'''import Matmul4x4.Locked.Spec
open Matmul4x4.Spec

def cherryProgram : Program := {{
  inputs := {list(range(1,33))}
  ops := [
    {lean_ops}]
  outputs := {outputs}
}}

set_option maxRecDepth 200000 in
theorem cherryScore : scoreMatmul 4 cherryProgram = some {score} := rfl

set_option maxRecDepth 200000 in
theorem cherryCost : cherryProgram.cost = {score} := rfl

theorem cherryValid : ValidMatmul4x4 cherryProgram := by
  unfold ValidMatmul4x4
  rw [cherryScore, cherryCost]

#print axioms cherryValid
''')
