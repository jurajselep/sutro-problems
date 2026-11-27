"""Single-cut allocation with weighted interval flow for each fixed program."""
from collections import Counter
from itertools import permutations, product
from pathlib import Path
import hashlib, heapq, random, sys, time
import numpy as np
from ortools.graph.python import min_cost_flow
w=Path(__file__).resolve().parent
sys.path.insert(0,str(next(w.parents[1].glob("attempt_0009_*"))/"work"))
import exact_alloc as ea
from matmul import matmul as mm

seen=set(); best=1000000; counts=Counter(); rng=random.Random(112)
def assign(pr):
    n=len(pr.ops)+1
    birth=[0]*(n+31); end=[1]*32+[0]*(n-1); uses=[0]*(n+31)
    for v,op in enumerate(pr.ops,32):
        i=v-31;birth[v]=i;end[v]=i
        for x in op.srcs:
            end[x]=i; uses[x]+=1
    for x in pr.outputs: end[x]=n;uses[x]+=1
    flow=min_cost_flow.SimpleMinCostFlow()
    ids=[v for v in range(n+31) if birth[v]<end[v]]
    sel=flow.add_arcs_with_capacity_and_unit_cost(np.array([birth[v] for v in ids],np.int32),np.array([end[v] for v in ids],np.int32),np.ones(len(ids),np.int64),-np.array([uses[v] for v in ids],np.int64))
    flow.add_arcs_with_capacity_and_unit_cost(np.arange(n,dtype=np.int32),np.arange(1,n+1,dtype=np.int32),np.full(n,25,dtype=np.int64),np.zeros(n,dtype=np.int64))
    flow.set_node_supply(0,25);flow.set_node_supply(n,-25)
    assert flow.solve()==flow.OPTIMAL
    selected=set(v for v,z in zip(ids,flow.flows(sel)) if z)
    score=sum(uses)+flow.optimal_cost()
    return score,selected,birth,end

def run(pr,kind,description):
    global best
    key=tuple((op.code,op.srcs) for op in pr.ops),pr.outputs
    if key in seen:return
    seen.add(key)
    weight,chosen,birth,end=assign(pr)
    counts[kind]+=1
    if weight>=best:return
    free=list(range(1,26));live=[]; mapping={}
    for v in sorted(chosen,key=lambda v: (birth[v],end[v],v)):
        while live and live[0][0]<=birth[v]: heapq.heappush(free,heapq.heappop(live)[1])
        addr=heapq.heappop(free);mapping[v]=addr;heapq.heappush(live,(end[v],addr))
    for v in range(len(birth)):mapping.setdefault(v,26+v)
    ir=ea.emit_ir_from_ssa(pr,mapping)
    canonical=ea.verify_and_score_ir(ir)
    ins,ops,outs=mm._parse(ir)
    high_ops=sum(s>25 for _,xs in ops for s in xs[1:]); high_exits=sum(s>25 for s in outs)
    assert high_ops+high_exits==weight
    (w/"best_r25.ir").write_text(ir);best=weight
    print("verified",best,"instruction",high_ops,"exit",high_exits,"cost",canonical,"family",kind,repr(description),flush=True)

def classical(order,copied=()):
    ops=[]; where=list(range(32));acc=[None]*16
    def put(opcode,src):
        i=32+len(ops);ops.append(ea.SSAOp(opcode,i,tuple(src)));return i
    for i,j,k in order:
        args=[4*i+k,16+4*k+j]
        for v in args:
            if v in copied and where[v]==v:where[v]=put("copy",[v])
        value=put("mul",[where[v] for v in args]);o=4*i+j
        acc[o]=value if acc[o] is None else put("add",[acc[o],value])
    return ea.SSAProgram(ops,tuple(acc))

if __name__=='__main__':
    start=time.monotonic()
    for p in [w.parents[2]/'BEST/best_4x4.ir',*sorted(w.parents[1].glob("attempt_*/candidate/best_4x4.ir"))]:
        try:run(ea.parse_ir_to_ssa(p.read_text())[0],"existing",p.parent.parent.name)
        except Exception as e:print("skip",p,e,flush=True)
    cells=list(product(range(4),repeat=3))
    for perm in permutations(range(3)):
        for size in product((1,2,3,4),repeat=3):
            order=sorted(cells,key=lambda cell:tuple(cell[d]//size[d] for d in perm)+tuple(cell[d]%size[d] for d in perm))
            for copies in ((),tuple(range(32))):
                run(classical(order,copies),"blocked",(perm,size,bool(copies)))
    print("preliminary",best,dict(counts),"elapsed",time.monotonic()-start,flush=True)
