"""Build and replay a valid program attaining the XOR-line branch cap."""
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
star_tags = output_tags[:4]
center = next(f for f in range(1,16) if all(dot(f,t) for t in star_tags))
triple = next(f for f in range(1,16) if [dot(f,t) for t in star_tags] == [0,1,1,1])
line = {center,triple,center ^ triple}
outside = [t for t in range(1,16) if not dot(center,t) and not dot(triple,t)]
outputs = list(range(33,49))
ops = []

def emit(op, dst, left, right):
    ops.append((op,dst,left,right))

def cancel(a,b,tag):
    emit('mul',50,a,b)
    emit('mul',51,a,b)
    j = star_tags.index(tag) if tag in star_tags else None
    for i, out in enumerate(outputs[:4]):
        if i == j or j is None and dot(dual[i],tag):
            emit('add',out,out,50)
            emit('sub',out,out,51)

dual = [next(f for f in range(1,16) if [dot(f,t) for t in star_tags] ==
             [int(i == j) for j in range(4)]) for i in range(4)]
emit('add',49,1,2)  # X = A00 + A01
for i in range(4):
    for j in range(4):
        out = outputs[4*i+j]
        for k in range(4):
            a,b = 1+4*i+k,17+4*k+j
            dst = out if k == 0 else 50
            if (i,k) == (0,0) and j < 3:
                emit('mul',51,49,b)
                emit('mul',50,2,b)
                emit('sub',out,51,50)
            else:
                emit('mul',dst,a,b)
            if k:
                emit('add',out,out,dst)

# The fourth distinct X tag comes from (X - A00 - A01) times a B operand.
emit('mul',50,49,21)
emit('add',outputs[3],outputs[3],50)
emit('mul',50,1,21)
emit('sub',outputs[3],outputs[3],50)
emit('mul',50,2,21)
emit('sub',outputs[3],outputs[3],50)

# Restore visibility of A00 in the common cover without more X incidences.
for tag in star_tags[:3]:
    cancel(1,18,tag)
# A new direction is active precisely off the XOR line (among nonzero f).
emit('add',52,3,4)
for tag in outside[:2]:
    cancel(52,18,tag)

def csv(seq):
    return ','.join(map(str,seq))

ir = '\n'.join([csv(range(1,33)), *(f'{op} {csv(args)}' for op,*args in ops), csv(outputs)])+'\n'
score = matmul.score_4x4(ir)
(work/'line_witness.ir').write_text(ir)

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

results = {}
for f in range(1,16):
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
    results[f] = {'active':len(counts), 'x_degree':counts[3]}
    if f in line:
        component = {3}
        while (expanded := component.union(*(adjacency[a] for a in component))) != component:
            component = expanded
        pos = {a:i for i,a in enumerate(sorted(component))}
        n = len(component)
        r = rank(sum(1 << pos[b] for b in adjacency[a]) for a in component)
        results[f].update(component=n, component_rank=r)
        if counts[3] >= 3:
            assert r == n-1 and counts[3] == len(adjacency[3])

actual_tags = [t for a,b,t,_ in rows if 3 in (a,b)]
assert sorted(actual_tags) == sorted(star_tags) and rank(actual_tags) == 4
assert {f for f,r in results.items() if r['active'] == 33} == line
assert sum(max(0,results[f]['x_degree']-2) for f in line) == 3
result = dict(score=score, products=len(rows), tags=actual_tags, near=sorted(line), characters=results)
(work/'line_witness.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))

lean_ops = ',\n    '.join(f'.{op} {d} {a} {b}' for op,d,a,b in ops)
(work/'LineWitness.lean').write_text(f'''import Matmul4x4.Locked.Spec
open Matmul4x4.Spec

def lineProgram : Program := {{
  inputs := {list(range(1,33))}
  ops := [
    {lean_ops}]
  outputs := {outputs}
}}

set_option maxRecDepth 200000 in
theorem lineScore : scoreMatmul 4 lineProgram = some {score} := rfl

set_option maxRecDepth 200000 in
theorem lineCost : lineProgram.cost = {score} := rfl

theorem lineValid : ValidMatmul4x4 lineProgram := by
  unfold ValidMatmul4x4
  rw [lineScore, lineCost]

#print axioms lineValid
''')
