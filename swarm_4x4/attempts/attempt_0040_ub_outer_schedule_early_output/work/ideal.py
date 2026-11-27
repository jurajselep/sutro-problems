"""Fit final-window schedules and tier colors over the prefix-closed DAG states."""
import argparse
from collections import defaultdict
import json
from early import W, ea
from window_mip import Problem

def solve(ir, first,last,goal,limit):
    pg,_=ea.parse_ir_to_ssa(ir)
    n,birth,end,reads,cliques,_=ea.extract_liveness_and_cliques(pg)
    ops=pg.ops[first-1:last]
    size=len(ops)
    full=(1<<size)-1
    offset=ops[0].dest
    finals=set(pg.outputs)
    readers=defaultdict(list)
    for op in pg.ops:
        for s in op.srcs:
            readers[s].append(op.dest)
    for v in finals:
        readers[v].append(n)
    needs=[sum(1<<(s-offset) for s in set(op.srcs) if offset<=s<offset+size) for op in ops]
    p=Problem()
    tier=[[p.var(reads[v]*t) for t in range(1,8)] for v in range(n)]
    for ts in tier:
        p.row([(x,1) for x in ts],1,1)
    p.row([(i,c) for i,c in enumerate(p.cost)],hi=goal)
    arcs_in=defaultdict(list)
    arcs_out=defaultdict(list)
    live_masks={}
    first_use={}
    early=[]
    def live(mask):
        def executed(v):
            return v<offset or (v<offset+size and mask&(1<<(v-offset)))
        return tuple(v for v in range(n) if executed(v) and any(not executed(s) for s in readers[v]))
    for mask in range(full+1):
        if mask and not arcs_in[mask]:
            continue
        step=mask.bit_count()
        for i,need in enumerate(needs):
            if mask&(1<<i) or need&~mask:
                continue
            nxt=mask|(1<<i)
            arc=p.var()
            arcs_out[mask].append((arc,i,nxt))
            arcs_in[nxt].append(arc)
            if ops[i].dest in finals and step<i:
                early.append((arc,1))
        lv=live(mask)
        live_masks[mask]=lv
        if mask in (0,full):
            continue
        # Binary occupancy indicator of a visited DAG state.
        y=p.var()
        first_use[mask]=y
        p.row([(y,1)]+[(a,-1) for a in arcs_in[mask]],0,0)
        p.row([(y,1)]+[(a,-1) for a,_,_ in arcs_out[mask]],0,0)
    p.row([(a,1) for a,_,_ in arcs_out[0]],1,1)
    p.row([(a,1) for a in arcs_in[full]],1,1)
    p.row(early,lo=1)
    fixed = {tuple(v for v in range(n) if birth[v]<g<=end[v])
             for g in list(range(1,first+1))+list(range(last+1,len(pg.ops)+2))}
    maximal = [lv for lv in fixed if not any(set(lv)<set(other) for other in fixed)]
    for lv in maximal:
        for t in range(7):
            if len(lv)>2*t+1:
                p.row([(tier[v][t],1) for v in lv],hi=2*t+1)
    for mask,y in first_use.items():
        lv=live_masks[mask]
        if any(set(lv)<=set(f) for f in maximal):
            continue
        for t in range(7):
            cap=2*t+1
            if len(lv)<=cap:
                continue
            # Capped by a static superset's occupancy wherever possible.
            big=min(len(lv)-cap,min((len(set(lv)-set(f)) for f in maximal),default=len(lv)))
            p.row([(tier[v][t],1) for v in lv]+[(y,big)],hi=cap+big)
    print(json.dumps(dict(first=first,last=last,goal=goal,states=len(live_masks),vars=len(p.cost),rows=len(p.rows))),flush=True)
    m=p.solve(limit)
    print(json.dumps(dict(message=m.message,cost=m.fun,bound=getattr(m,'mip_dual_bound',None))),flush=True)
    if m.x is None:
        return
    mask=0
    moved=[]
    while mask<full:
        arc,i,mask=next(item for item in arcs_out[mask] if m.x[item[0]]>.5)
        moved.append(ops[i])
    reordered=pg.ops[:first-1]+moved+pg.ops[last:]
    new=ea.canonicalize_ssa(ea.SSAProgram(reordered,pg.outputs))
    n,b,e,r,_,_=ea.extract_liveness_and_cliques(new)
    ts=[next(t for t,x in enumerate(tier[v],1) if m.x[x]>.5) for v in list(range(32))+[o.dest for o in reordered]]
    final=ea.emit_ir_from_ssa(new,ea.color_tiers_fast(n,b,e,r,ts))
    cost=ea.verify_and_score_ir(final)
    assert cost==round(m.fun)
    (W/f'ideal_{cost}.ir').write_text(final)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--seed',default='cross_668.ir')
    p.add_argument('--limit',type=float,default=35)
    p.add_argument('--goal',type=int,default=667)
    p.add_argument('windows',nargs='+')
    a=p.parse_args()
    ir=(W/a.seed).read_text()
    for label in a.windows:
        solve(ir,*map(int,label.split(':')),a.goal,a.limit)
