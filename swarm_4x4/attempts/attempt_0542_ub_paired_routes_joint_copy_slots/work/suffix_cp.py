"""Solve retiming of the last two A[3,3] reads with the released slot pinned."""
import argparse
import ast
from ortools.sat.python import cp_model
from probe import *

def run(a):
    recipe=ast.literal_eval((WORK/'tie.recipe').read_text())
    seed,old=ea.parse_ir_to_ssa(Path(recipe['seed']).read_text())
    q,loc=ea.parse_ir_to_ssa((WORK/'tie.ir').read_text())
    old_raw=[ea.SSAOp(k,v,s) for v,k,s in recipe['schedule']]
    ids={o.dest:i for i,o in enumerate(old_raw,32)}
    donor=ids[recipe['pair'][0]]
    comp=ids[recipe['hits'][0][0]]
    b0,e0=lives(seed.ops,seed.outputs)
    span=max(e0[v]-b0[v] for v in recipe['pair'])
    b,e=lives(q.ops,q.outputs)
    _,users=graph(q)
    n=len(q.ops)+32
    m=cp_model.CpModel()
    movable={v for v in range(32,n) if a.start<=b[v]<=a.end}
    times={v:m.new_int_var(a.start,a.end,f'step_{v}') if v in movable else b[v] for v in b}
    m.add_all_different([times[v] for v in sorted(movable)])
    for op in q.ops:
        for s in op.srcs:
            if s in movable or op.dest in movable:
                m.add(times[s]<times[op.dest])
    intervals=[[] for _ in range(8)]
    flags={}
    costs=[]
    for v in range(n):
        if v in q.outputs:
            end=e[v]
        elif any(u in movable for u,_ in users[v]):
            end=m.new_int_var(min(a.start,e[v]),max(a.end,e[v]),f'end_{v}')
            m.add_max_equality(end,[times[u] for u,_ in users[v]])
            m.add_hint(end,e[v])
        else:
            end=e[v]
        if v==donor:
            m.add(end-times[v]<span)
        if v==comp:
            assert b[v]<=98<e[v]
            m.add(times[v]<=98)
            m.add(end>=99)
        old_tier=ea.addr_cost(loc[v])
        rows={}
        if v==comp:
            tiers=(1,)
        elif a.free or v in movable or any(u in movable for u,_ in users[v]):
            tiers=range(1,9)
        else:
            tiers=(old_tier,)
        for t in tiers:
            bit=m.new_bool_var(f'v{v}_tier{t}')
            iv=m.new_optional_interval_var(times[v],end-times[v] if isinstance(end-times[v],int) else
                m.new_int_var(0,len(q.ops)+1,f'dur_{v}_{t}'),end,bit,f'interval_{v}_{t}')
            intervals[t-1].append(iv)
            m.add_hint(bit,int(t==old_tier))
            rows[t]=bit
            costs.append(t*len(users[v])*bit)
        m.add_exactly_one(rows.values())
        flags[v]=rows
        if v in movable:
            m.add_hint(times[v],b[v])
    for t,ivs in enumerate(intervals,1):
        m.add_cumulative(ivs,[1]*len(ivs),2*t-1)
    m.add(sum(costs)<=a.cap)
    s=cp_model.CpSolver()
    s.parameters.num_workers=2
    s.parameters.random_seed=542
    s.parameters.max_time_in_seconds=a.seconds
    print('window',a.start,a.end,'free',a.free,'cap',a.cap,flush=True)
    status=s.solve(m)
    print('status',s.status_name(status),'branches',s.num_branches,'conflicts',s.num_conflicts,flush=True)
    if status not in (cp_model.FEASIBLE,cp_model.OPTIMAL):
        return
    order=sorted(range(32,n),key=lambda v:s.value(times[v]))
    new=valid([q.ops[v-32] for v in order],q.outputs)
    tiers=[next(t for t,bit in flags[v].items() if s.value(bit)) for v in (*range(32),*order)]
    count,birth,end,reads,*_=ea.extract_liveness_and_cliques(new)
    layout=ea.color_tiers_fast(count,birth,end,reads,tiers)
    ir=ea.emit_ir_from_ssa(new,layout)
    score=ea.verify_and_score_ir(ir)
    assert score<=a.cap
    raw=[old_raw[v-32] for v in order]
    birth,end=lives(raw,seed.outputs)
    x=recipe['pair'][0]
    data={**recipe,'shrink':span-(end[x]-birth[x]),'score':score,'exact':False,
          'schedule':[(o.dest,o.code,o.srcs) for o in raw]}
    (WORK/(a.label+'.ir')).write_text(ir)
    (WORK/(a.label+'.recipe')).write_text(repr(data)+'\n')
    print('witness',score,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('label')
    p.add_argument('--start',type=int,default=127)
    p.add_argument('--end',type=int,default=141)
    p.add_argument('--cap',type=int,default=664)
    p.add_argument('--seconds',type=int,default=65)
    p.add_argument('--free',action='store_true')
    run(p.parse_args())
