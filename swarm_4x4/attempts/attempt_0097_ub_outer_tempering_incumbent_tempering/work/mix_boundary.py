"""Interleave fixed-route exits across seeds, move types, and read-cost partitions."""
from collections import Counter, defaultdict, deque
from pathlib import Path
from random import Random
from sys import argv

from exact_alloc import (
    addr_cost, decompile_semantics, parse_ir_to_ssa, verify_and_score_ir,
)
from price_boundary import price

groups=defaultdict(list)
seen=set()
for pool in map(Path,argv[1:]):
    for row in pool.read_text().splitlines():
        name,cost,parent,kind=row.split()
        if int(parent)==0 or int(cost)>668:
            continue
        text=Path(name).read_text()
        prog,addr=parse_ir_to_ssa(text)
        tags=decompile_semantics(prog)
        order=tuple(tags[op.dest] for op in prog.ops if op.code!="copy")
        if order in seen:
            continue
        seen.add(order)
        part=Counter()
        for op in prog.ops:
            part[op.code]+=sum(addr_cost(addr[v]) for v in op.srcs)
        groups[(pool.stem, int(kind), int(cost), part["mul"], part["add"], part["copy"])].append((name,int(cost),prog))
rng=Random(97)
queues=[]
for key,bucket in groups.items():
    rng.shuffle(bucket)
    queues.append((key,deque(bucket)))
queues.sort(key=lambda kv: (kv[0][2], -kv[0][1], -len(kv[1]), kv[0]))
counts=Counter()
minimum=1000
for _ in range(8):
    for key,bucket in queues:
        if not bucket:
            continue
        path,cost,prog=bucket.popleft()
        assert verify_and_score_ir(Path(path).read_text())==cost
        status,bound,ir=price(prog)
        minimum=min(minimum,bound)
        counts[status]+=1
        if ir:
            print(path,status,bound,flush=True)
            Path("work/mixed_exit.ir").write_text(ir)
            break
        if sum(counts.values()) % 100==0 or status!="dual":
            print(path,status,bound,minimum,dict(counts),flush=True)
    else:
        continue
    break
print("finished",dict(counts),"minimum",minimum,"partitions",len(groups),flush=True)
