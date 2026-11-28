"""Enumerate retimed copy gaps with exact per-tier coloring for each order."""
import argparse
from collections import defaultdict
from itertools import product
from math import isqrt
from pathlib import Path

from ortools.sat.python import cp_model

from retime import helper, TARGET
from replay import replay

def solve(gaps, mode, cap, seconds, threshold, highs=False, cert_file=None, verify=None):
    data, old, outputs, _ = helper['parse']()
    targets = [v for v, value in enumerate(data) if value.direction == TARGET]
    fixed = [ins for ins in old if ins[1] not in targets]
    sequence = fixed[:]
    for j,(g,v) in reversed(list(enumerate(zip(gaps,targets[1:],strict=True)))):
        sequence.insert(g, ('copy',v,[targets[j]]))
    remap = {old:new for new,old in enumerate([*range(32), *(v for _,v,_ in sequence)])}
    ops = [(op,remap[v],[remap[s] for s in sources]) for op,v,sources in sequence]
    outputs = [remap[v] for v in outputs]
    targets = [remap[v] for v in targets]
    cls = helper['Value']
    vals = [cls(max(0,new-31), data[old].original_address, data[old].direction)
            for old,new in remap.items()]
    demands = []
    req = []
    for cut,(op,v,src) in enumerate(ops):
        for p,s in enumerate(src):
            if s not in targets:
                vals[s].reads.append(cut)
                continue
            aliases = [i for i in targets if vals[i].birth <= cut]
            req.append((cut,p,aliases))
            if op == 'mul':
                demands.append(cut)
            else:
                assert op == 'copy' and v in targets
    for v in outputs:
        vals[v].reads.append(len(ops))
    model = cp_model.CpModel()
    costs = []
    active = defaultdict(list)
    slots = []
    cheap = defaultdict(list)
    routes = {}
    # A trace with N values can rename occupied slow addresses above N+S into
    # unused cells within [S+1,N+S], preserving the threshold and lowering cost.
    tiers = range(1, 2+isqrt(len(vals)+threshold-1))
    # A slow-free trace needs an alias at each previously-seen demand.
    # To make the whole interval gap-free, an otherwise-dead alias only
    # needs to survive to the next alias birth (or through the last demand).
    horizon = max(demands)
    for i,v in enumerate(vals):
        options = []
        flexible = i in targets
        end_choices = {v.end}
        if flexible:
            end_choices.update(cut+1 for cut,_,aliases in req if i in aliases)
            if mode == 'no-loss':
                end_choices.update(vals[j].birth for j in targets if v.birth < vals[j].birth <= horizon)
        for t in tiers:
            for end in sorted(end_choices):
                chosen = model.new_bool_var(f'v{i}t{t}e{end}')
                options.append((t,end,chosen))
                for cut in range(v.birth,end):
                    active[t,cut].append(chosen)
                if flexible and t*t<=threshold:
                    cheap[i].append((end,chosen))
                if not flexible:
                    costs.append(t*len(v.reads)*chosen)
        model.add_exactly_one(x for _,_,x in options)
        slots.append(options)
        if not flexible:
            for t,_,x in options:
                model.add_hint(x, int(t==1+isqrt(v.original_address-1)))
    for (t,_),xs in active.items():
        model.add(sum(xs)<=2*t-1)
    for cut,p,aliases in req:
        choices = []
        for i in aliases:
            per_tier = defaultdict(list)
            for t,end,x in slots[i]:
                if cut<end:
                    per_tier[t].append(x)
            for t,xs in per_tier.items():
                r = model.new_bool_var(f'r{cut}_{p}_{i}_{t}')
                model.add(r<=sum(xs))
                choices.append((i,r))
                costs.append(t*r)
        model.add_exactly_one(r for _,r in choices)
        routes[cut,p] = choices
    if mode != 'any':
        inspect = set(demands)
        if mode=='no-loss':
            inspect |= {end for opts in cheap.values() for end,_ in opts if end<=horizon}
        for cut in sorted(inspect):
            present = [x for i,opts in cheap.items() if vals[i].birth<=cut for e,x in opts if cut<e]
            for i,opts in cheap.items():
                if vals[i].birth<=cut:
                    model.add(sum(x for e,x in opts if e<=cut)<=sum(present))
    cost = sum(costs)
    if cap is not None:
        model.add(cost <= cap)
    model.minimize(cost)
    if highs=='dual':
        import json
        from highs_solver import dual_bound
        supplied = None if verify is None else verify.get(tuple(gaps))
        if verify is not None and supplied is None:
            print(gaps,mode,'missing certificate',flush=True)
            return
        bound, cert = dual_bound(model,seconds,supplied)
        if cert is not None and cert_file is not None:
            with open(cert_file,'a') as stream:
                print(json.dumps([gaps, bound, cert],separators=(',',':')),file=stream)
        print(gaps,mode,'integer-certified',bound,flush=True)
        return
    if highs:
        from highs_solver import optimize
        result = optimize(model,seconds,relaxed=highs=='lp')
        if highs=='lp':
            print(gaps,mode,cap,result.status,result.fun,flush=True)
            return
        print(gaps,mode,threshold,cap,result.status,result.fun,
              getattr(result,'mip_dual_bound',None),result.message,flush=True)
        if result.x is None:
            return
        from types import SimpleNamespace
        solver = SimpleNamespace(value=lambda x: round(result.x[x.index]),
                                 objective_value=round(result.fun))
        status = cp_model.OPTIMAL if result.status==0 else cp_model.FEASIBLE
    else:
        solver = cp_model.CpSolver()
        solver.parameters.num_workers = 1
        solver.parameters.linearization_level = 2
        solver.parameters.max_time_in_seconds = seconds
        solver.parameters.random_seed = 474
        status = solver.solve(model)
        print(gaps,mode,threshold,cap,solver.status_name(status),solver.objective_value,solver.best_objective_bound,flush=True)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return
    assigned, ends = zip(*(next((t,e) for t,e,x in opts if solver.value(x)) for opts in slots))
    for (cut,p),choices in routes.items():
        ops[cut][2][p] = next(i for i,r in choices if solver.value(r))
    ir = helper['realize'](vals,ops,outputs,assigned,ends)
    from matmul import score_4x4
    assert score_4x4(ir) == solver.objective_value
    path = Path(__file__).parent / f'fixed-{gaps[0]}-{gaps[1]}-{mode}-{threshold}-{cap}.ir'
    path.write_text(ir)
    charges = replay(path,threshold)
    print('verified witness', path.name, charges, flush=True)
    if mode=='no-loss':
        assert not charges.get(TARGET)
    if mode=='no-slow' and status==cp_model.OPTIMAL:
        assert all(entry is not None for _,entry,_,_ in charges.get(TARGET,[]))

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('mode',choices=['any','no-slow','no-loss'])
    p.add_argument('--radius',type=int,default=0)
    p.add_argument('--pair',type=int,nargs=2)
    p.add_argument('--ranges',type=int,nargs=4)
    p.add_argument('--shard',type=int,nargs=2,default=[0,1])
    p.add_argument('--cap',type=int)
    p.add_argument('--seconds',type=float,default=4)
    p.add_argument('--threshold',type=int,default=4)
    p.add_argument('--highs',action='store_const',const='mip')
    p.add_argument('--lp',dest='highs',action='store_const',const='lp')
    p.add_argument('--dual',dest='highs',action='store_const',const='dual')
    p.add_argument('--cert-file')
    p.add_argument('--verify')
    a=p.parse_args()
    max_gap = len(helper['parse']()[1])-2
    slots=range(max(0,85-a.radius),min(max_gap,85+a.radius)+1)
    first,second = [slots]*2
    if a.ranges:
        i,j,k,l=a.ranges
        if not (0<=i<=j<=max_gap and 0<=k<=l<=max_gap):
            p.error('ranges must lie in stationary gaps')
        first,second=range(i,j+1),range(k,l+1)
    pairs = [a.pair] if a.pair else sorted(
        ((i,j) for i,j in product(first,second) if i<=j),
        key=lambda ij:(sum(abs(i-85) for i in ij),ij))
    verify = None
    if a.verify:
        import json
        verify = {tuple(g):c for g,_,c in map(json.loads,Path(a.verify).read_text().splitlines())}
    index,count = a.shard
    for pair in pairs[index::count]:
        solve(pair,a.mode,a.cap,a.seconds,a.threshold,a.highs,a.cert_file,verify)
