"""Exchange adjoint product edges at a panel seam, then jointly price their captures."""
from collections import defaultdict
import heapq
from itertools import combinations
from pathlib import Path
import random
import sys
import time

from joint_tail import CONTROL, TailTrace, Trace, optimize
from packet import routes, signature
from exact_alloc import SSAOp, SSAProgram, canonicalize_ssa, parse_ir_to_ssa, verify_and_score_ir

def exchange(trace, left, right):
    math = [op for _,op in trace.math]
    a,b = math[left],math[right]
    math[left],math[right] = b,a
    owners = {trace.origins[s] for op in (a,b) for s in op.srcs}
    outputs = {trace.owners[op.dest][1] for op in (a,b)}
    priorities = {op.dest:i for i,op in enumerate(trace.program.ops)}
    priorities[a.dest],priorities[b.dest] = priorities[b.dest],priorities[a.dest]
    source = {}
    edges = defaultdict(list)
    indegree = {}
    for operation in trace.program.ops:
        # Rebuild the two moved leaves from their adjoint input directions.
        if operation.dest in (a.dest,b.dest):
            operation = SSAOp("mul",operation.dest,
                              tuple(trace.origins[s] for s in operation.srcs))
        source[operation.dest] = operation
        needs = [s for s in operation.srcs if s>=32]
        indegree[operation.dest] = len(needs)
        for s in needs:
            edges[s].append(operation.dest)
    for prev,cur in zip(math,math[1:]):
        edges[prev.dest].append(cur.dest)
        indegree[cur.dest] += 1
    ready = [(priorities[v],v) for v,d in indegree.items() if not d]
    heapq.heapify(ready)
    ordered = []
    while ready:
        _,v = heapq.heappop(ready)
        ordered.append(source[v])
        for w in edges[v]:
            indegree[w] -= 1
            if not indegree[w]:
                heapq.heappush(ready,(priorities[w],w))
    assert len(ordered)==len(source)
    adjusted = canonicalize_ssa(SSAProgram(ordered,trace.program.outputs))
    return adjusted, owners, {32+o for o in outputs}

def synthetic_ir(pg):
    # Each SSA value has its own address solely to interchange with Trace.
    def addrs(values):
        return ",".join(str(v+1) for v in values)
    return "\n".join((addrs(range(32)),*(f"{o.code} "+addrs((o.dest,*o.srcs))
                       for o in pg.ops),addrs(pg.outputs)))+"\n"

def main(path,seconds,output):
    text = path.read_text()
    best = verify_and_score_ir(text)
    control = Trace(CONTROL)
    original = Trace(text)
    old_math,old_routes = signature(control.program),routes(control.program)
    end = time.monotonic()+seconds
    moves = [(a,b) for seam in (16,32,48,52,56,60)
             for a,b in combinations(range(seam-4,min(seam+4,64)),2)
             if a<seam<=b and b-a<=6]
    moves = list(dict.fromkeys(moves))
    rng = random.Random(353)
    rng.shuffle(moves)
    stats = defaultdict(int)
    exchange_cases = [(a,b) for a,b in moves]
    cases = [(None,i) for i in (16,32,48,52,56,60)] + exchange_cases
    for a,b in cases:
        if time.monotonic()>=end:
            break
        if a is None:
            nearby = original.math[b-1:b+1]
            left, right = (op for _,op in nearby)
            owners = {original.origins[s] for op in (left,right) for s in op.srcs}
            results = {32+original.owners[op.dest][1] for op in (left,right)}
            trace = TailTrace(text,control,set())
        else:
            pg,owners,results = exchange(original,a,b)
            trace = TailTrace(synthetic_ir(pg),control,set())
        for extra in (set(),{30,34,38,42,46} if b>=48 else {30}):
            status,bound,ir = optimize(trace,owners | results | extra,best-1,2.7,True,prune=True)
            stats[status] += 1
            print("pair",a,b,status,bound,flush=True)
            if ir:
                pg,_ = parse_ir_to_ssa(ir)
                if signature(pg)==old_math or routes(pg)==old_routes:
                    print("filtered",verify_and_score_ir(ir),flush=True)
                    continue
                best=verify_and_score_ir(ir)
                output.write_text(ir)
                print("best",best,flush=True)
    print("DONE",best,dict(stats),flush=True)

if __name__ == "__main__":
    main(Path(sys.argv[1]),float(sys.argv[2]),Path(sys.argv[3]))
