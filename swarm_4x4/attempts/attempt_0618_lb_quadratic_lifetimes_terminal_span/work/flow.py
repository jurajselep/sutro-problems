"""Exact GF(2) cut counts on coordinate and occurrence-labelled SSA values."""
import json
import sys
from pathlib import Path

from matmul import score_4x4

I, J = zip(*[(i,j) for i in range(32) for j in range(i+1,32)])

def rank(rows):
    basis = {}
    for row in rows:
        while row:
            pivot = row.bit_length()
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]
    return len(basis)

def wedge(a, b):
    return sum(((((a >> i) & (b >> j)) ^ ((a >> j) & (b >> i))) & 1) << k
               for k, (i, j) in enumerate(zip(I, J)))

def probe(path):
    ir = path.read_text()
    score = score_4x4(ir)
    inputs, *body, outputs = ir.strip().splitlines()
    mem = {int(a): i for i,a in enumerate(inputs.split(","))}
    addrs = list(mem)
    lin = [1 << j for j in range(32)]
    quad = [0]*32
    refs, ops = [], []
    for line in body:
        op, args = line.split()
        dst, *sources = map(int, args.split(","))
        vs = [mem[s] for s in sources]
        refs.append(vs)
        ops.append(op)
        mem[dst] = len(lin)
        addrs.append(dst)
        if op == "mul":
            lin.append(0)
            quad.append(wedge(*(lin[v] for v in vs)))
        else:
            a, *tail = vs
            b = tail[0] if tail else None
            lin.append(lin[a] ^ (lin[b] if b is not None else 0))
            quad.append(quad[a] ^ (quad[b] if b is not None else 0))
    outs = [mem[int(a)] for a in outputs.split(",")]
    marks = {}
    for j,v in enumerate(outs):
        marks[v] = marks.get(v, 0) ^ (1 << j)
    all_marks = marks.copy()
    sink = 16
    live = set(outs)
    future_prod, future_ops = [], []
    rows = []
    producer_tags = {}
    for t in range(len(ops),-1,-1):
        v = 32+t
        tags = [marks.get(w, 0) for w in live]
        cheap = [marks.get(w, 0) for w in live if addrs[w] <= 25]
        linear = rank(future_ops)
        pure = rank(lin[w] for w in live if not quad[w])
        algebraic = rank([quad[w] for w in outs] + future_prod) - rank(future_prod)
        formal = rank(tags)
        base = rank([lin[w] for w in live if addrs[w]<=25])
        transfer = rank(all_marks.get(w, 0) for w in live)
        transfer_cheap = rank(all_marks.get(w, 0) for w in live if addrs[w] <= 25)
        rows.append(dict(t=t, linear=linear, pure=pure, algebraic=algebraic, formal=formal,
                         width=len(live), joint=linear+formal,
                         cheap_joint=base+rank(cheap), transfer=transfer,
                         transfer_high=transfer-transfer_cheap, high=sum(addrs[w]>25 for w in live)))
        assert linear+algebraic <= linear+formal <= transfer <= len(live), (path, rows[-1])
        if not t:
            break
        dest = v-1
        tag = marks.pop(dest, 0)
        all_tag = all_marks.pop(dest, 0)
        live.discard(dest)
        for w in refs[t-1]:
            live.add(w)
        if ops[t-1] == "mul":
            producer_tags[t] = tag
            for w in refs[t-1]:
                all_marks[w] = all_marks.get(w, 0) ^ (1 << sink)
                sink += 1
            future_prod.append(quad[dest])
            future_ops.extend(lin[w] for w in refs[t-1])
        else:
            for w in refs[t-1]:
                marks[w] = marks.get(w, 0) ^ tag
                all_marks[w] = all_marks.get(w, 0) ^ all_tag
    previous = []
    for row in reversed(rows):
        t = row["t"]
        if t in producer_tags:
            previous.append(producer_tags[t])
        row["producer_output"] = rank(previous)
        assert row["algebraic"] <= row["producer_output"] <= row["formal"]
    return dict(path=str(path), score=score, rows=rows[::-1])

if __name__ == "__main__":
    result = [probe(Path(arg)) for arg in sys.argv[1:]]
    print(json.dumps(result))
