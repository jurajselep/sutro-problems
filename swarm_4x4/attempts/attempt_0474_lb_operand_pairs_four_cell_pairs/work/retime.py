"""Exact coloring with two movable A[1,3] copies and reroutable exact ports.

Two slots before every stationary instruction allow both copies in one gap.
An interval ends at the first stage when its value is no longer needed.
The solver may reserve extra residency for target aliases to model real gaps.
"""
import argparse
from collections import defaultdict
from math import isqrt
from pathlib import Path
import runpy

from ortools.sat.python import cp_model

HERE = Path(__file__).resolve().parent
helper = runpy.run_path(str(next(HERE.parents[1].glob('attempt_0350_*/work/allocate.py'))))
helper['parse'].__globals__['IR'] = HERE.parent / 'candidate/best_4x4.ir'
TARGET = 7

def build(radius, mode, cap, threshold):
    data, ops, outputs, demand = helper['parse']()
    original, first, second = [v for v, value in enumerate(data) if value.direction == TARGET]
    targets = [original, first, second]
    fixed = [ins for ins in ops if ins[1] not in targets]
    stages = {v: 3*k+2 for k, (_,v,_) in enumerate(fixed)}
    exit_stage = 3*len(fixed)+2
    fixed_reads = defaultdict(list)
    demands = []
    for k, (op, v, sources) in enumerate(fixed):
        for p, s in enumerate(sources):
            if s in targets:
                assert op == 'mul'
                demands.append((stages[v], k, p))
            else:
                fixed_reads[s].append(stages[v])
    for v in outputs:
        fixed_reads[v].append(exit_stage)
    saved_gaps = [sum(1 for _,v,_ in fixed if v < x) for x in targets[1:]]
    ranges = [range(max(0, g-radius), min(len(fixed), g+radius)+1) for g in saved_gaps]
    m = cp_model.CpModel()
    tiers = range(1, 1+isqrt(len(data)+max(9,threshold)))
    costs = []
    choice = {}
    static = defaultdict(list)
    target_intervals = defaultdict(list)
    births = {}
    ends = {}
    birth_stage = {}
    gap = {}
    moving_cuts = set()
    for j, v in enumerate(targets[1:]):
        slots = {g: m.new_bool_var(f'gap{v}_{g}') for g in ranges[j]}
        m.add_exactly_one(slots.values())
        for g, x in slots.items():
            m.add_hint(x, int(g == saved_gaps[j]))
        gap[v] = sum(g*x for g,x in slots.items())
        stages_for_write = {3*g+j:x for g,x in slots.items()}
        moving_cuts.update(k+1 for k in stages_for_write)
        birth_stage[v] = m.new_int_var_from_domain(
            cp_model.Domain.from_values(sorted(stages_for_write)), f'write{v}')
        m.add(birth_stage[v] == sum(k*x for k,x in stages_for_write.items()))
    m.add(birth_stage[first] < birth_stage[second])
    for v, value in enumerate(data):
        opts = {t:m.new_bool_var(f'v{v}t{t}') for t in tiers}
        m.add_exactly_one(opts.values())
        choice[v] = opts
        for t,x in opts.items():
            m.add_hint(x, int(t == 1+isqrt(value.original_address-1)))
        if v in targets:
            births[v] = 0 if v==original else birth_stage[v]+1
            end = m.new_int_var(1, exit_stage+1, f'end{v}')
            ends[v] = end
            span = m.new_int_var(1, exit_stage+1, f'span{v}')
            m.add(end == births[v]+span)
            for t,x in opts.items():
                target_intervals[t].append(m.new_optional_interval_var(births[v],span,end,x,f'live{v}t{t}'))
        else:
            birth = 0 if value.birth==0 else stages[v]+1
            end = max([birth, *fixed_reads[v]])+1
            for t,x in opts.items():
                costs.append(t*len(fixed_reads[v])*x)
                static[t].append((birth,end,x))
    cuts = {b for b,_,_ in static[1]} | moving_cuts
    present = {}
    for v in targets:
        for cut in cuts:
            started = m.new_bool_var(f'start{v}_{cut}')
            ended = m.new_bool_var(f'end{v}_{cut}')
            m.add(births[v] <= cut).only_enforce_if(started)
            m.add(births[v] > cut).only_enforce_if(~started)
            m.add(ends[v] <= cut).only_enforce_if(ended)
            m.add(ends[v] > cut).only_enforce_if(~ended)
            present[v,cut] = m.new_bool_var(f'present{v}_{cut}')
            m.add_min_equality(present[v,cut],[started,~ended])
    for t in tiers:
        for cut in sorted(cuts):
            terms = [x for b,e,x in static[t] if b<=cut<e]
            for v in targets:
                on = m.new_bool_var(f'occupies{v}_{cut}_{t}')
                a,b = present[v,cut],choice[v][t]
                m.add(on <= a)
                m.add(on <= b)
                m.add(on >= a+b-1)
                terms.append(on)
            m.add(sum(terms) <= 2*t-1)

    routes = {}
    for label, read, sources in [
        *((('mul',k,p), stage, targets) for stage,k,p in demands),
        *((('copy',v), birth_stage[v], targets[:j+1]) for j,v in enumerate(targets[1:])),
    ]:
        options = []
        for v in sources:
            for t,x in choice[v].items():
                r = m.new_bool_var(f'route{label}_{v}_{t}')
                m.add_implication(r,x)
                m.add(births[v] <= read).only_enforce_if(r)
                m.add(ends[v] > read).only_enforce_if(r)
                options.append((v,r))
                costs.append(t*r)
        m.add_exactly_one(r for _,r in options)
        routes[label] = options

    if mode != 'any':
        cheap = {v: m.new_bool_var(f'cheap{v}') for v in targets}
        for v,c in cheap.items():
            m.add(c == sum(x for t,x in choice[v].items() if t*t<=threshold))
        # At a demand, any earlier cheap birth requires a present cheap alias.
        # With no-loss, impose this at every stage through the final demand.
        cuts = ([stage for stage,_,_ in demands] if mode=='no-slow'
                else range(max(stage for stage,_,_ in demands)+1))
        for cut in cuts:
            started = []
            alive = []
            for v in targets:
                start = m.new_bool_var(f'started{v}_{cut}')
                end = m.new_bool_var(f'ended{v}_{cut}')
                m.add(births[v] <= cut).only_enforce_if(start)
                m.add(births[v] > cut).only_enforce_if(~start)
                m.add(ends[v] <= cut).only_enforce_if(end)
                m.add(ends[v] > cut).only_enforce_if(~end)
                seen = m.new_bool_var(f'seen{v}_{cut}')
                on = m.new_bool_var(f'alive{v}_{cut}')
                m.add_min_equality(seen,[cheap[v],start])
                m.add_min_equality(on,[seen,~end])
                started.append(seen)
                alive.append(on)
            for past in started:
                m.add_bool_or([~past,*alive])

    total = sum(costs)
    if cap is not None:
        m.add(total <= cap)
    m.minimize(total)
    return m, data, fixed, outputs, choice, gap, routes, stages, births, ends

def solve(args):
    m,data,fixed,outputs,choice,gap,routes,stages,births,ends = build(
        args.radius,args.mode,args.cap,args.threshold)
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = args.workers
    solver.parameters.max_time_in_seconds = args.seconds
    solver.parameters.random_seed = 474
    solver.parameters.linearization_level = args.linearization
    status = solver.solve(m)
    print(vars(args),solver.status_name(status),solver.objective_value,
          solver.best_objective_bound,solver.num_branches,flush=True)
    if status not in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return
    route = {label:next(v for v,x in options if solver.value(x))
             for label,options in routes.items()}
    selected = {v:next(t for t,x in opts.items() if solver.value(x)) for v,opts in choice.items()}
    ops = [(op,v,[route.get(('mul',k,p),s) for p,s in enumerate(src)])
           for k,(op,v,src) in enumerate(fixed)]
    for j,(v,g) in enumerate(gap.items()):
        vslot = solver.value(g)
        stages[v] = 3*vslot+j
        ops.append(('copy',v,[route['copy',v]]))
        print('copy',v,'gap',vslot,'source',route['copy',v],flush=True)
    ops.sort(key=lambda ins:stages[ins[1]])
    original_order = sorted(range(len(data)),key=lambda v:stages.get(v,-1))
    remap = {v:i for i,v in enumerate(original_order)}
    cls = helper['Value']
    vals = [cls(max(0,stages.get(v,-1)+1),data[v].original_address,data[v].direction)
            for v in original_order]
    for _,v,src in ops:
        for s in src:
            vals[remap[s]].reads.append(stages[v])
    for v in outputs:
        vals[remap[v]].reads.append(3*len(fixed)+2)
    final_ends = [solver.value(ends[v]) if v in ends else vals[remap[v]].end for v in original_order]
    remapped = [(op,remap[v],[remap[s] for s in src]) for op,v,src in ops]
    ir = helper['realize'](vals,remapped,[remap[v] for v in outputs],
                           [selected[v] for v in original_order],final_ends)
    output = HERE/f'retime-{args.radius}-{args.mode}-{args.threshold}-{args.cap}.ir'
    output.write_text(ir)
    from replay import replay
    measured = replay(output,args.threshold)
    print(output.name,measured,flush=True)
    from matmul import score_4x4
    score = score_4x4(ir)
    print('canonical score',score,flush=True)
    assert score == solver.objective_value
    target_charges = measured.get(TARGET, [])
    if args.mode=='no-slow':
        assert all(entry is not None for _,entry,_,_ in target_charges)
    elif args.mode=='no-loss':
        assert not target_charges

if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('radius',type=int)
    cli.add_argument('mode',choices=['any','no-slow','no-loss'])
    cli.add_argument('--seconds',type=float,default=20)
    cli.add_argument('--cap',type=int)
    cli.add_argument('--workers',type=int,default=2)
    cli.add_argument('--threshold',type=int,default=4)
    cli.add_argument('--linearization',type=int,default=2)
    solve(cli.parse_args())
