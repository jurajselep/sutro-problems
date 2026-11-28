from base import *
import collections
from ortools.sat.python import cp_model

path=Path(sys.argv[1])
mode=int(sys.argv[2])
p,addr=ea.parse_ir_to_ssa(path.read_text())
n=len(p.ops)+32
m=len(p.ops)
focus={7,11,28}
root=list(range(n))
for o in p.ops:
    if o.code=='copy':
        root[o.dest]=root[o.srcs[0]]
copies={o.dest for o in p.ops if o.code=='copy' and root[o.dest] in focus}
copy_positions={v-31 for v in copies}
active={i for i in range(1,m+1) if any(abs(i-j)<= (3 if mode==0 else 5) for j in copy_positions)}
active |= set(range(m-17,m+1))
cp=cp_model.CpModel()
pos=[0]*32
for i in range(1,m+1):
    if i in active:
        domain=[j for j in active if abs(j-i)<= (5 if mode==0 else 9)]
        v=cp.new_int_var_from_domain(cp_model.Domain.from_values(domain),f'pos{i}')
        cp.add_hint(v,i)
        pos.append(v)
    else:
        pos.append(i)
cp.add_all_different([pos[i+31] for i in sorted(active)])

hints={v:ea.addr_cost(a) for v,a in addr.items()}
tiers=[]
choices=[]
for v in range(n):
    tier_options=list(range(1,8))
    if mode==0 and v not in copies and v not in focus:
        if v>=32 and v-31 not in active:
            t=hints[v]
            tier_options=[t]
    ts=cp.new_int_var_from_domain(cp_model.Domain.from_values(tier_options),f'tier{v}')
    cp.add_hint(ts,hints[v])
    tiers.append(ts)
    pres={}
    for t in tier_options:
        lit=cp.new_bool_var(f'v{v}t{t}')
        cp.add(ts==t).only_enforce_if(lit)
        cp.add(ts!=t).only_enforce_if(lit.Not())
        cp.add_hint(lit,t==hints[v])
        pres[t]=lit
    choices.append(pres)

uses=collections.defaultdict(list)
costs=[]
routing=[]
changed_late=[]
for o in p.ops:
    dest=o.dest
    row=[]
    for j,src in enumerate(o.srcs):
        fol=[src]
        if root[src] in focus and (o.code!='copy' or src>=32):
            fol.extend(v for v in range(dest) if root[v]==root[src] and v!=src and
                       (v<32 or (v in copies and v!=dest)))
        if len(fol)==1:
            cp.add(pos[src]<pos[dest])
            costs.append(tiers[src])
            uses[src].append(pos[dest])
            row.append(src)
            continue
        flags=[]
        charge=cp.new_int_var(1,7,f'charge{dest}_{j}')
        cp.add_hint(charge,hints[src])
        for v in fol:
            enabled=cp.new_bool_var(f'edge{v}_{dest}_{j}')
            cp.add_hint(enabled,v==src)
            cp.add(pos[v]<pos[dest]).only_enforce_if(enabled)
            cp.add(charge==tiers[v]).only_enforce_if(enabled)
            end=cp.new_int_var(0,m,f'use{v}_{dest}_{j}')
            cp.add(end==pos[dest]).only_enforce_if(enabled)
            cp.add(end==0).only_enforce_if(enabled.Not())
            cp.add_hint(end,dest-31 if v==src else 0)
            uses[v].append(end)
            if v!=src and dest-31>m-15 and o.code=='mul':
                changed_late.append(enabled)
            flags.append((v,enabled))
        cp.add_exactly_one([lit for _,lit in flags])
        row.append(flags)
        costs.append(charge)
    routing.append(row)
for v in p.outputs:
    costs.append(tiers[v])
    uses[v].append(m+1)

buckets=collections.defaultdict(list)
end_vars=[]
_,orig_b,orig_end,*_=ea.extract_liveness_and_cliques(p)
for v in range(n):
    end=cp.new_int_var(0,m+1,f'end{v}')
    span=cp.new_int_var(1,m+1,f'span{v}')
    cp.add_max_equality(end,uses[v])
    cp.add(end==pos[v]+span)
    cp.add_hint(end,orig_end[v])
    cp.add_hint(span,orig_end[v]-orig_b[v])
    end_vars.append(end)
    for t,lit in choices[v].items():
        if t<7:
            buckets[t].append(cp.new_optional_interval_var(pos[v],span,end,lit,f'interval{v}_{t}'))
for t,b in buckets.items():
    cp.add_cumulative(b,[1]*len(b),2*t-1)
# Require overlapping A captures and a changed final consumer route.
for v in copies:
    sr=p.ops[v-32].srcs[0]
    if sr in copies and root[v] in {7,11}:
        cp.add(pos[v]<end_vars[sr])
cp.add_bool_or(changed_late)
cp.add(sum(costs)<=664)
solver=cp_model.CpSolver()
solver.parameters.num_search_workers=1
solver.parameters.max_time_in_seconds=float(sys.argv[3])
solver.parameters.random_seed=76
solver.parameters.log_search_progress=False
status=solver.solve(cp)
print('status',solver.status_name(status),'branches',solver.num_branches,'seconds',solver.wall_time,flush=True)
if status in (cp_model.FEASIBLE, cp_model.OPTIMAL):
    entries=[]
    for o,rr in zip(p.ops,routing):
        src=tuple(r if isinstance(r,int) else next(v for v,lit in r if solver.value(lit)) for r in rr)
        entries.append((solver.value(pos[o.dest]),ea.SSAOp(o.code,o.dest,src)))
    q=ea.canonicalize_ssa(ea.SSAProgram([o for _,o in sorted(entries)],p.outputs))
    sol,cost,opt=ea.solve_tier_exact(q,max_tier=8,time_limit=10)
    print('complete allocation',cost,opt,bool(sol),flush=True)
    if sol:
        ir=ea.emit_ir_from_ssa(q,sol)
        assert cost==ea.verify_and_score_ir(ir)
        (W/f'joint_{mode}_{cost}.ir').write_text(ir)
