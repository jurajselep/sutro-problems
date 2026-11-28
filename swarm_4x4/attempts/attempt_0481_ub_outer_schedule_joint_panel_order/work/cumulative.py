"""Exact cumulative interval model for connected-region strand retiming."""
import argparse
import json
import sys

from seam import ROOT, W, allocate, base, connected, deps, ea, identity, ops, separator
from fan import build, output_suffix

sys.path.insert(0, str(next(ROOT.glob('attempts/attempt_0316*/work'))))
from mandatory_graph import windows_graph, cliques
from pricing import indexed_bits, price
from ortools.sat.python import cp_model

n, birth, end, reads, _, peak = ea.extract_liveness_and_cliques(base)
trace = argparse.Namespace(n=n,m=len(ops),pg=base,birth=birth,end=end,reads=reads)
_, addresses = ea.parse_ir_to_ssa((W/'control.ir').read_text())
use = [set() for _ in reads]
for i,o in enumerate(ops):
    for v in o.srcs:
        use[v].add(i)

def search(name, a, b, region, limits, seconds, cap, branch=None, compact=None):
    print('CASE',name,sorted(region),(a,b),limits,branch,compact,flush=True)
    assert connected(region)
    left = max(0,min(min(region),min(p for p,_ in limits.values()))-1)
    right = min(len(ops),max(max(region)+1,max(q+1 for _,q in limits.values()))+1)
    fixed = [i for i in range(left,right) if i not in region]
    extra = list(zip(fixed,fixed[1:]))
    if branch:
        extra.append(branch)
    # The highest tier in this relaxation has no capacity constraint. Mapping
    # all higher tiers into it lowers cost, so its infeasibility is conclusive.
    tiers = 8
    caps = [2*t-1 for t in range(1,tiers)] + [n]
    graph = windows_graph(trace,left,right,extra)
    if graph is None:
        print('EMPTY',flush=True)
        return
    rows = set(cliques(graph))
    floor, excess, priced = price(reads,{row:caps for row in rows})
    slack = cap*1024-floor
    print('FLOOR',floor/1024,'ROWS',len(rows),'WINDOW',left,right,flush=True)
    if slack < 0:
        print('PRICE INFEASIBLE',flush=True)
        return

    model = cp_model.CpModel()
    pos = []
    for i in identity:
        if not left <= i < right:
            pos.append(model.new_constant(i))
        else:
            p,q = limits.get(i,(left,right-1))
            pos.append(model.new_int_var(max(left,p),min(right-1,q),f'pos{i}'))
    model.add_all_different(pos[left:right])
    for i in range(left,right):
        for j in deps[i]:
            model.add(pos[j] < pos[i])
    for i,j in extra:
        model.add(pos[i] < pos[j])
    model.add(pos[b]-pos[a] <= b-a-1)
    if compact:
        s,t = compact
        model.add(pos[t]-pos[s] == 2)

    choices = [{t:model.new_bool_var(f'v{v}_{t}') for t in range(tiers)
                if excess[v][t] <= slack} for v in range(n)]
    model.add(sum(reads[v]*(t+1)*x for v,ch in enumerate(choices)
                  for t,x in ch.items()) <= cap)
    penalty = [excess[v][t]*x for v,ch in enumerate(choices) for t,x in ch.items() if excess[v][t]]
    for row,t,capacity,weight in priced:
        used = sum(choices[v][t-1] for v in indexed_bits(row) if t-1 in choices[v])
        penalty.append(weight*(capacity-used))
        model.add(used >= capacity-slack//weight)
    model.add(sum(penalty) <= slack)

    intervals = [[] for _ in range(tiers-1)]
    for v,ch in enumerate(choices):
        model.add_exactly_one(ch.values())
        if not any(t < tiers-1 for t in ch):
            continue
        start = 0 if v < 32 else pos[v-32]+1
        if v in base.outputs:
            stop = len(ops)+1
        elif len(use[v])==1:
            stop = pos[next(iter(use[v]))]+1
        else:
            stop = model.new_int_var(1,len(ops),f'end{v}')
            model.add_max_equality(stop,[pos[i]+1 for i in use[v]])
        duration = model.new_int_var(1,len(ops)+1,f'length{v}')
        model.add(duration==stop-start)
        for t,x in ch.items():
            if t < tiers-1:
                intervals[t].append(model.new_optional_interval_var(start,duration,stop,x,f'i{v}_{t}'))
    for t,iv in enumerate(intervals):
        model.add_cumulative(iv,[1]*len(iv),caps[t])

    for i in range(left,right):
        if i not in limits or limits[i][0]<=i<=limits[i][1]:
            model.add_hint(pos[i],i)
    for v,ch in enumerate(choices):
        preferred = ea.addr_cost(addresses[v])-1
        for t,x in ch.items():
            model.add_hint(x,int(t==preferred))

    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 1
    solver.parameters.random_seed = 481
    solver.parameters.max_time_in_seconds = seconds
    result = solver.solve(model)
    print(solver.status_name(result),solver.wall_time,'branches',solver.num_branches,flush=True)
    if result not in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return
    order = tuple(sorted(identity,key=lambda i:solver.value(pos[i])))
    cost, exact, ir = allocate(order,8)
    if not exact or not ir or cost > cap:
        print('RELAXED ONLY',cost,exact,flush=True)
        return
    improvement = b-a-(order.index(b)-order.index(a))
    assert improvement>0
    record = dict(order=order,region=sorted(region),target=[a,b],
                  separator=separator(region),score=cost,improvement=improvement,
                  limits=limits,branch=branch,compact=compact)
    (W/f'{name}.json').write_text(json.dumps(record)+'\n')
    (W/f'{name}.ir').write_text(ir)
    print('WITNESS',cost,improvement,[order.index(i) for i in sorted(region)],flush=True)

def main():
    p = argparse.ArgumentParser()
    p.add_argument('kind',choices=('cal','fan','fork','cross','coupled','straddle'))
    p.add_argument('--cap',type=int,default=664)
    p.add_argument('--seconds',type=float,default=3)
    p.add_argument('--only',nargs='*',type=int)
    args = p.parse_args()
    if args.kind=='cal':
        search('cumulative-cal',74,107,{106,107},{107:(92,106)},args.seconds,665)
    elif args.kind=='straddle':
        for a,b in [(74,107),(68,126),(58,136),(55,130),(62,134),(36,74),(42,68),(30,81)]:
            if args.only and b not in args.only:
                continue
            peer, = deps[b]-{a}
            s,t = sorted(deps[peer])
            for first,last in ((s,t),(t,s)):
                for pivot in sorted({s+1,t-1,t}):
                    if pivot+3 >= b:
                        continue
                    # Exact positions put the two staged operands on opposite
                    # sides of the middle instruction of the seam.
                    limits = {first:(pivot-1,pivot-1),last:(pivot+1,pivot+1),
                              b:(pivot+3,b-1)}
                    region = {s,t} | output_suffix(peer)
                    suffix = f'{a}-{b}-{first}-{pivot}'
                    search(f'straddle-{suffix}',a,b,region,limits,args.seconds,args.cap)
    else:
        for a,b,s,region,label,branch in build(args.kind):
            if args.only and b not in args.only:
                continue
            key = f'cum-{args.kind}-{a}-{b}-{s}-{label}'
            if branch:
                key += f'-{branch[0]}'
            search(key,a,b,region,{b:(max(a+1,min(region)-8),b-1)},args.seconds,args.cap,branch)

if __name__=='__main__':
    main()
