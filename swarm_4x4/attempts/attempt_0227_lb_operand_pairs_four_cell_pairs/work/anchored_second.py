"""Projected endpoints with actual ADD/COPY instructions and cheap residency.
Product outputs have fresh scratch destinations. Matrix equation is omitted.
"""
from collections import Counter, defaultdict
import json
from pathlib import Path
from random import Random
import sys
from ortools.sat.python import cp_model

WORK = Path(__file__).resolve().parent
RNG = Random(227)

def draft(c, n0, n1, n4, d, mode):
    clean = list(range(5-c, 5))
    scratch = [i for i in range(1, 5) if i not in clean]
    cheap = [a for a in range(1, 5) if a not in clean]
    mid = list(range(5, 10))
    high = list(range(10, 33))
    RNG.shuffle(mid)
    RNG.shuffle(high)
    pairs = []
    while cheap:
        a = cheap.pop(0)
        if cheap and RNG.random() < 0.4:
            b = cheap.pop(0)
        else:
            b = (mid if mid and RNG.random() < 0.7 else high).pop()
        pairs.append((a,b))
    prelude = len(pairs)
    todo = mid + high
    RNG.shuffle(todo)
    while len(todo) >= 2:
        pairs.append(tuple(todo[:2]))
        todo = todo[2:]
    if todo:
        pairs.append((1, todo[0]))
    staged = [i for i in range(1,len(pairs)) if pairs[i][0] != 1 and pairs[i][1] > 4]
    RNG.shuffle(staged)
    copy_budget = n0 - 2*len(pairs)
    staged = set(staged[:copy_budget])
    doubled = [i for i in staged if i >= prelude]
    RNG.shuffle(doubled)
    doubled = set(doubled[:min(n1-(31-c), max(0,copy_budget-len(staged)))])
    ops = []
    for i, (a,b) in enumerate(pairs):
        # Preserve streaming inputs in their home until their own first add.
        dst = a if i < prelude else RNG.choice(scratch[1:])
        if i in doubled:
            temp = RNG.choice(scratch[1:])
            ops.append(('copy', temp, a))
            a = temp
        if i in staged:
            ops.append(('copy', 1, b))
            b = 1
        ops.append(('add', dst, a, b))
    if mode:
        # Permit a new independent direction from each budgeted cancellation.
        # These writes abstract mixed-polynomial sources and cost accounting.
        for n in range(d):
            ops.insert(RNG.randrange(prelude, len(ops)+1), ('cancel', scratch[1], n))
    return clean, ops

def prepare(clean, ops, n0, n1, n4, b4, b9):
    mem = {a: 1 << (a-1) for a in range(1, 33)}
    states = [mem.copy()]
    adds = set()
    costs = Counter()
    raw = {t: list(mem[a] for a in range(1,t+1)) for t in (4,9)}
    for kind, dst, *srcs in ops:
        if kind == 'cancel':
            new = 1 << (32 + srcs[0])
        else:
            args = [mem[a] for a in srcs]
            for t in (0, 1, 4):
                costs[t] += sum(a > t for a in srcs)
            new = args[0] if kind == 'copy' else args[0] ^ args[1]
            if kind == 'add':
                adds.update(args)
            if not new:
                return
        for t in raw:
            if dst <= t and (kind != 'copy' or srcs[0] > t):
                raw[t].append(new)
        mem[dst] = new
        states.append(mem.copy())
    if not all(costs[t] <= bound for t,bound in [(0,n0),(1,n1),(4,n4)]):
        return
    unclean = {1 << (a-1) for a in range(1,33) if a not in clean}
    if not unclean <= adds or any(len(set(tok)) < len(tok) for tok in raw.values()):
        return
    if len(raw[4]) + b4 < 1 or len(raw[9]) + b9 < 1:
        return
    # Every exact source is either during the sole residency interval or uses a
    # direction which never entered this tier. Limit a slow direction to one
    # demand to use zero repeated Hall entries as well.
    ever = {t: set(v for m in states for a,v in m.items() if a <= t) for t in (4,9)}
    positions = [{v:a for a,v in sorted(m.items(), reverse=True)} for m in states]
    edges = {}
    for time, pos in enumerate(positions):
        allowed = sorted(v for v,a in pos.items() if all(v not in ever[t] or a <= t for t in (4,9)))
        for j,u in enumerate(allowed):
            for v in allowed[j+1:]:
                edges.setdefault((u,v), (time, pos[u], pos[v]))
    return raw, ever, edges, costs

def graph(ops, draft_data, clean, row, distinct):
    c,n0,n1,n4,m4,q4,t0,p,q1,e4,r9,r16,r25,d = row
    m9 = r9+c-31
    raw, ever, edges, costs = draft_data
    if any(len(raw[t])+b < distinct for t,b in [(4,m4), (9,m9)]):
        return
    model = cp_model.CpModel()
    variables = {edge: model.new_bool_var(f'e{i}') for i,edge in enumerate(edges)}
    endpoints = defaultdict(list)
    for edge, v in variables.items():
        for u in edge:
            endpoints[u].append(v)
    uses = []
    for u, es in endpoints.items():
        occupied = model.new_bool_var(f'used{u}')
        degree = sum(es)
        maxd = 1 if u not in ever[4] else 3
        frequent = u in {1 << (a-1) for a in clean}
        if frequent:
            model.add(degree >= 4)
            maxd = 8
        model.add(degree <= maxd * occupied)
        model.add(degree >= occupied)
        uses.append(occupied)
    model.add(sum(uses) == distinct)
    model.add(sum(variables.values()) == p)
    for t,b in [(4,m4),(9,m9)]:
        charge = sum(((a>t)+(s>t))*variables[e] for e,(_,a,s) in edges.items())
        (model.add(charge == b) if t == 4 else model.add(charge <= b))
    solver = cp_model.CpSolver()
    solver.parameters.random_seed = 227
    solver.parameters.num_workers = 1
    solver.parameters.max_time_in_seconds = 0.12
    status = solver.solve(model)
    if status in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return [edges[e] for e,v in variables.items() if solver.value(v)]

def verify(row, distinct, clean, ops, products):
    m = {a: 1 << (a-1) for a in range(1,33)}
    degree = Counter()
    readings = Counter()
    touched = set()
    n = Counter()
    seen = {t: set(m[a] for a in range(1,t+1)) for t in (4,9)}
    tokens = {t: list(seen[t]) for t in (4,9)}
    for i in range(len(ops)+1):
        for at,a,b in products:
            if i != at: continue
            assert m[a] != m[b]
            degree.update((m[a], m[b]))
            for t in (4,9):
                live = {m[s] for s in range(1,t+1)}
                for s in (a,b):
                    if s > t:
                        assert m[s] not in seen[t] and m[s] not in live
                        tokens[t].append(m[s])
                        readings[t] += 1
        if i==len(ops): break
        kind, dst, *srcs = ops[i]
        new = (1 << (32+srcs[0])) if kind=='cancel' else m[srcs[0]]
        if kind=='add':
            touched.update(m[s] for s in srcs)
            new ^= m[srcs[1]]
        if kind != 'cancel':
            for t in (0,1,4):
                n[t] += sum(s > t for s in srcs)
        m[dst] = new
        for t in (4,9):
            if dst<=t:
                seen[t].add(new)
                if kind!='copy' or srcs[0]>t: tokens[t].append(new)
    c, n0, n1, n4, m4, _, _, p, _, _, r9, _, _, _ = row
    assert all(n[t] <= b for t,b in [(0,n0),(1,n1),(4,n4)])
    assert all(1 << (a-1) in touched for a in range(1,33) if a not in clean)
    assert len(degree) == distinct and sum(degree.values()) == 2*p
    assert sum(q >= 4 for q in degree.values()) == c
    assert all(len(xs)==len(set(xs)) for xs in tokens.values())
    assert readings[4] == m4 and readings[9] <= r9+c-31

def main(limit):
    for line in (WORK/'frontier448.txt').read_text().splitlines():
        info,data = line.split('|')
        idx, distinct, *_ = map(int, info.split())
        row=tuple(map(int, data.split()))
        c,n0,n1,n4,m4,*_ = row
        if n4 < 28 or (WORK/f"anchor-{idx}.json").exists():
            continue
        m9 = row[10] + c - 31
        counts=Counter()
        for it in range(limit):
            clean,ops=draft(c,n0,n1,n4,row[-1],it>=limit//4)
            data=prepare(clean,ops,n0,n1,n4,m4,m9)
            if data is None: continue
            counts['linear']+=1
            prods=graph(ops,data,clean,row,distinct)
            if prods is not None:
                verify(row,distinct,clean,ops,prods)
                (WORK/f'anchor-{idx}.json').write_text(json.dumps(dict(row=row, distinct=distinct, clean=clean,
                                        ops=ops, products=prods),indent=2)+'\n')
                counts['witness']+=1
                counts['abstract']+=sum(op[0]=='cancel' for op in ops)
                break
        print(idx,counts,flush=True)

if __name__ == '__main__':
    main(int(sys.argv[1]))
