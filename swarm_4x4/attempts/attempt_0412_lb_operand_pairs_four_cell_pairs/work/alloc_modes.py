"""Exact tier coloring with demand-cut residency, allowing discontinuous cheap runs."""
import argparse
from collections import defaultdict
import importlib.util
from math import isqrt
from pathlib import Path
import json
from ortools.sat.python import cp_model

HERE = Path(__file__).resolve().parent
prior = next(HERE.parents[1].glob('attempt_0350_*/work/allocate.py'))
spec = importlib.util.spec_from_file_location('prior_allocate', prior)
alloc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(alloc)
alloc.IR = HERE.parent / 'candidate/best_4x4.ir'

def build(mode, cap, direction_filter=None, cut_filter=None, reroute=None):
    data, ops, outputs, demand = alloc.parse()
    model = cp_model.CpModel()
    copies = defaultdict(list)
    occupants = defaultdict(list)
    assignments = []
    costs = []
    flexible_dirs = (set(demand) if reroute == -1 else
                     set() if reroute is None else {reroute})
    requests = [(cut, port, data[i].direction) for cut, (_, _, sources) in enumerate(ops)
                for port, i in enumerate(sources) if data[i].direction in flexible_dirs]
    routed_cuts = defaultdict(set)
    for cut, _, u in requests:
        routed_cuts[u].add(cut)
    routes = {}
    for i, v in enumerate(data):
        if v.direction is not None:
            copies[v.direction].append(i)
        options = []
        for tier in range(1, 2+isqrt(len(data)+8)):
            flexible = v.direction in flexible_dirs
            ends = {v.birth+1} if flexible else {v.end}
            if flexible:
                ends.update(cut+1 for cut in routed_cuts[v.direction] if cut >= v.birth)
            elif tier <= 2:
                ends.update(d+1 for d in demand[v.direction] if d+1 > v.end)
            for end in sorted(ends):
                chosen = model.new_bool_var(f'v{i}t{tier}e{end}')
                options.append((tier,end,chosen))
                if not flexible:
                    costs.append(tier*len(v.reads)*chosen)
                for cut in range(v.birth,end):
                    occupants[tier,cut].append(chosen)
                model.add_hint(chosen, int(tier == 1+isqrt(v.original_address-1) and end==v.end))
        model.add_exactly_one(c for _,_,c in options)
        assignments.append(options)
    for cut, port, u in requests:
        route = []
        for i in copies[u]:
            if data[i].birth > cut:
                continue
            for tier in range(1, 2+isqrt(len(data)+8)):
                compatible = [c for t,e,c in assignments[i] if t == tier and e > cut]
                if compatible:
                    read = model.new_bool_var(f'route{cut}p{port}v{i}t{tier}')
                    model.add(read <= sum(compatible))
                    route.append((i,read))
                    costs.append(tier*read)
        model.add_exactly_one(r for _,r in route)
        routes[cut,port] = route
    for (tier,_), choices in occupants.items():
        model.add(sum(choices) <= 2*tier-1)

    for direction, cuts in demand.items():
        if mode != 'no-slow' or (direction_filter is not None and direction != direction_filter):
            continue
        cheap = [(data[i].birth,e,c) for i in copies[direction]
                 for t,e,c in assignments[i] if t<=2]
        for cut in cuts:
            if cut_filter is not None and cut != cut_filter:
                continue
            present = [c for b,e,c in cheap if b <= cut < e]
            ended = [c for b,e,c in cheap if e <= cut]
            if not ended:
                continue
            # In this mode every MUL demand after a previous cheap occurrence
            # must have a cheap alias, even if the chosen read uses a slow address.
            for c in ended:
                model.add(sum(present) >= c)
    cost = sum(costs)
    if cap is not None:
        model.add(cost <= cap)
    model.minimize(cost)
    return model, assignments, data, ops, outputs, routes

def solve(mode, cap, seconds, direction_filter=None, cut_filter=None, reroute=None):
    model, assignments, data, ops, outputs, routes = build(mode, cap, direction_filter, cut_filter, reroute)
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.linearization_level = 2
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.random_seed = 412
    status = solver.solve(model)
    print(mode, cap, direction_filter, cut_filter, reroute, solver.status_name(status), solver.objective_value,
          solver.best_objective_bound, solver.num_branches, flush=True)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        tiers, ends = zip(*(next((t,e) for t,e,c in opts if solver.value(c)) for opts in assignments))
        for (cut,port), options in routes.items():
            ops[cut][2][port] = next(i for i,r in options if solver.value(r))
        suffix = f'{mode}-{cap}-{direction_filter}-{cut_filter}-{reroute}' 
        name = HERE / f'colored-{suffix}.ir'
        name.write_text(alloc.realize(data,ops,outputs,tiers,ends))
        (HERE / f'color-{suffix}.json').write_text(json.dumps(dict(tiers=tiers,ends=ends))+'\n')

if __name__ == '__main__':
    cli = argparse.ArgumentParser()
    cli.add_argument('mode', choices=['unrestricted','no-slow'])
    cli.add_argument('--cap',type=int)
    cli.add_argument('--seconds',type=int,default=20)
    cli.add_argument('--direction',type=int)
    cli.add_argument('--cut',type=int,help='zero-based instruction index')
    cli.add_argument('--reroute',type=int)
    args=cli.parse_args()
    solve(args.mode,args.cap,args.seconds,args.direction,args.cut,args.reroute)
