"""Low-residency intervals between consecutive accesses; replay explicit copies."""
from probe import *
import probe
def dynamic(pr):
    n=len(pr.ops)+1;nv=32+n-1
    # Input placement and *every* later relocation participate. Selected
    # consecutive-access intervals may meet at the same machine instruction.
    uses=[[] for _ in range(nv)]; births=[0]*32+list(range(1,n))
    for t,op in enumerate(pr.ops,1):
        for v in op.srcs: uses[v].append(t)
    for v in pr.outputs: uses[v].append(n)
    ivs=[]
    for v,us in enumerate(uses):
        prev=births[v]
        for t in sorted(set(us)):
            ivs.append((prev,t,v,us.count(t)));prev=t
    f=min_cost_flow.SimpleMinCostFlow()
    k=f.add_arcs_with_capacity_and_unit_cost(np.array([s for s,e,v,d in ivs],np.int32),np.array([e for s,e,v,d in ivs],np.int32),np.ones(len(ivs),np.int64),-np.array([d for s,e,v,d in ivs],np.int64))
    f.add_arcs_with_capacity_and_unit_cost(np.arange(n,dtype=np.int32),np.arange(1,n+1,dtype=np.int32),np.full(n,25,dtype=np.int64),np.zeros(n,np.int64))
    f.set_node_supply(0,25);f.set_node_supply(n,-25);assert f.solve()==f.OPTIMAL
    lb=sum(d for s,e,v,d in ivs)+f.optimal_cost()
    start=[set() for _ in range(n+1)];end=[set() for _ in range(n+1)]
    for (s,t,v,_),x in zip(ivs,f.flows(k)):
        if x:start[s].add(v);end[t].add(v)
    return lb,start,end
def emit(pr,starts,ends):
    n=len(pr.ops)+1; highs=lambda v:26+v
    low={v:a for a,v in enumerate(sorted(starts[0]),1)}
    free=set(range(1,26))-set(low.values())
    instr=[]; initial=[low.get(v,highs(v)) for v in range(32)]
    # Back up initially low values. These COPY instructions have low sources.
    for v,a in low.items():instr.append(f"copy {highs(v)},{a}")
    backed=set(range(32))
    for t,op in enumerate(pr.ops,1):
        still=starts[t]&ends[t]
        arriving=starts[t]-still-{op.dest}
        # Preload a high input in a free register so it is read just once.
        for v in sorted(arriving):
            if free:
                a=free.pop();instr.append(f"copy {a},{highs(v)}");low[v]=a
        sources=[low.get(v,highs(v)) for v in op.srcs]
        for v in ends[t]-still:
            free.add(low.pop(v))
        if op.dest in starts[t]:
            a=free.pop();low[op.dest]=a
        else:a=highs(op.dest)
        instr.append(op.code+' '+','.join(map(str,[a,*sources])))
        if op.dest in starts[t]:instr.append(f"copy {highs(op.dest)},{a}")
        for v in arriving-low.keys():
            a=free.pop();instr.append(f"copy {a},{highs(v)}");low[v]=a
    return ','.join(map(str,initial))+'\n'+'\n'.join(instr)+'\n'+','.join(str(low.get(v,highs(v))) for v in pr.outputs)+'\n'
if __name__=='__main__':
    p=w/"best_r25.ir";seed,_=ea.parse_ir_to_ssa(p.read_text())
    cells=list(product(range(4),repeat=3))
    plans=[("current",seed)]
    for perm in permutations(range(3)):
        for size in product((1,2,3,4),repeat=3):
            o=sorted(cells,key=lambda x:tuple(x[d]//size[d] for d in perm)+tuple(x[d]%size[d] for d in perm))
            plans.append((str((perm,size)),classical(o)))
    seen=set();best=13;bestrel=99
    for name,pr in plans:
        key=tuple((op.code,op.srcs) for op in pr.ops)
        if key in seen:continue
        seen.add(key)
        lb,starts,ends=dynamic(pr); bestrel=min(lb,bestrel)
        if lb>=best:continue
        ir=emit(pr,starts,ends)
        score=ea.verify_and_score_ir(ir);ins,ops,ex=mm._parse(ir)
        q=sum(a>25 for _,args in ops for a in args[1:])+sum(a>25 for a in ex)
        if q<best:
            best=q;(w/"dynamic_best.ir").write_text(ir);print("verified",q,score,lb,name,flush=True)
    print("schedules",len(seen),"relaxed minimum",bestrel,"best verified across methods",best)
