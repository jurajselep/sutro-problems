"""Permute final-contraction multiply/reduction packets from the new relay seed."""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
import json
import random
from time import monotonic
from types import SimpleNamespace

from coupled import W, ea, key, solve

BASE, PHYS=ea.parse_ir_to_ssa((W/"neutral-best.ir").read_text())
SEM=ea.decompile_semantics(BASE)
ROOT=dict(enumerate(range(32)))
PACKETS=defaultdict(list)
for i,op in enumerate(BASE.ops):
    if op.code=="copy":
        ROOT[op.dest]=ROOT[op.srcs[0]]
        continue
    _,c,mask=SEM[op.dest]
    if mask & 8:
        PACKETS[c].append((i,op))


def permute(selection):
    ops=list(BASE.ops)
    for c,order in selection:
        packets=[PACKETS[row*4+c] for row in range(4)]
        for slot,(_,op) in zip(sorted(i for packet in packets for i,_ in packet),
                               (entry for row in order for entry in packets[row])):
            ops[slot]=op
    latest=dict(enumerate(range(32)))
    seen=set(latest)
    for i,op in enumerate(ops):
        if op.code=="mul":
            sources=tuple(v if v in seen else latest[ROOT[v]] for v in op.srcs)
            ops[i]=ea.SSAOp("mul",op.dest,sources)
        elif op.code=="copy":
            latest[ROOT[op.dest]]=op.dest
        assert all(v in seen for v in ops[i].srcs)
        seen.add(op.dest)
    pg=ea.canonicalize_ssa(ea.SSAProgram(ops,BASE.outputs))
    needed=set(BASE.outputs)
    kept=[]
    for op in reversed(ops):
        if op.dest in needed:
            kept.append(op.dest)
            needed.update(op.srcs)
    phys={i:PHYS[v] for i,v in enumerate(list(range(32))+kept[::-1])}
    return pg,phys


def run(seconds):
    rng=random.Random(661)
    start=monotonic()
    args=SimpleNamespace(slots="all",quadratic=True,seconds=3,mip=.85,tag="packets",quiet=True)
    orders=list(permutations(range(4)))
    one=[((c,order),) for c,order in product(range(4),orders)]
    two=[tuple(zip(cols,orderset)) for cols in combinations(range(4),2)
         for orderset in product(orders,repeat=2)]
    rng.shuffle(one)
    rng.shuffle(two)
    counts=Counter()
    unique={key(BASE.ops)}
    run_stats=Counter()
    min_bound=10000
    for sel in one+two:
        if monotonic()-start>seconds:
            break
        pg,phys=permute(sel)
        signature=key(pg.ops)
        if signature in unique:
            counts["repeated"]+=1
            continue
        unique.add(signature)
        counts["distinct"]+=1
        assign,cost,exact=ea.solve_tier_exact(pg,max_tier=8,cutoff=664,time_limit=.5)
        if assign:
            ir=ea.emit_ir_from_ssa(pg,assign)
            assert ea.verify_and_score_ir(ir)==cost
            (W/"packets-best.ir").write_text(ir)
            print(json.dumps(dict(witness=cost,selection=sel,exact=exact)),flush=True)
            counts["canonical_checks"]+=1
            break
        st={}
        solve(args,pg,phys,stats=st)
        if "cost" in st:
            counts["canonical_checks"]+=1
            print(json.dumps(dict(witness=st["cost"],selection=sel,stats=st)),flush=True)
            if st["cost"]<664:
                break
        lb=st.get("bound",0)
        min_bound=min(min_bound,lb)
        counts["excluded" if lb>663 else "unresolved"]+=1
        run_stats["distinct_generated_columns"]+=st.get("distinct_columns",0)-st.get("setup_columns",0)
        if lb<=663:
            print(json.dumps(dict(unresolved=sel,stats=st)),flush=True)
        if counts["distinct"]%30==0:
            print(json.dumps(dict(seconds=monotonic()-start,counts=counts,minimum=min_bound,
                                  columns=run_stats)),flush=True)
    print(json.dumps(dict(final=True,seconds=monotonic()-start,counts=counts,minimum=min_bound,
                          columns=run_stats)),flush=True)


if __name__=="__main__":
    import sys
    run(float(sys.argv[1]))
