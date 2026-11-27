"""Jointly schedule a bounded finalization window and allocate the whole IR."""
import argparse
import json
from ortools.sat.python import cp_model
from early import W, ea

def solve(ir, lo, hi, budget, goal):
    pg, addr = ea.parse_ir_to_ssa(ir)
    n, births, ends, reads, _, _ = ea.extract_liveness_and_cliques(pg)
    model = cp_model.CpModel()
    pos = [0]*32 + [
        model.new_int_var(lo,hi,f'p{i}') if lo<=i<=hi else i
        for i in range(1,len(pg.ops)+1)
    ]
    model.add_all_different(pos[31+lo:32+hi])
    consumers = [[] for _ in range(n)]
    for op in pg.ops:
        for s in op.srcs:
            consumers[s].append(op.dest)
            if lo<=births[op.dest]<=hi or lo<=births[s]<=hi:
                model.add(pos[s] < pos[op.dest])
    early = []
    for v in pg.outputs:
        if lo <= births[v] <= hi:
            b = model.new_bool_var(f'early{v}')
            model.add(pos[v] < births[v]).only_enforce_if(b)
            early.append(b)
    if not early:
        raise ValueError('window has no output')
    model.add_bool_or(early)
    tiers = [[model.new_bool_var(f'x{v}_{t}') for t in range(1,8)] for v in range(n)]
    intervals = [[] for _ in range(7)]
    objective = []
    for v in range(n):
        model.add_exactly_one(tiers[v])
        moving_read = any(lo<=births[c]<=hi for c in consumers[v])
        moving_birth = lo<=births[v]<=hi
        end = ends[v]
        if v not in pg.outputs and moving_read:
            if len(consumers[v]) == 1:
                end = pos[consumers[v][0]]
            elif all(births[c]<=hi for c in consumers[v]):
                end = model.new_int_var(lo,hi,f'e{v}')
                model.add_max_equality(end,[pos[c] for c in consumers[v]])
                model.add_hint(end,ends[v])
        if isinstance(end,int) and not moving_birth:
            for t,x in enumerate(tiers[v],1):
                intervals[t-1].append(model.new_optional_fixed_size_interval_var(births[v],end-births[v],x,f'i{v}_{t}'))
        else:
            span = model.new_int_var(1,len(pg.ops)+1,f'd{v}')
            model.add(span == end-pos[v])
            model.add_hint(span,ends[v]-births[v])
            for t,x in enumerate(tiers[v],1):
                intervals[t-1].append(model.new_optional_interval_var(pos[v],span,end,x,f'i{v}_{t}'))
        for t,x in enumerate(tiers[v],1):
            model.add_hint(x,int(ea.addr_cost(addr[v])==t))
            objective.append(reads[v]*t*x)
        if moving_birth:
            model.add_hint(pos[v],births[v])
    for t,iv in enumerate(intervals,1):
        model.add_cumulative(iv,[1]*len(iv),2*t-1)
    model.add(sum(objective)<=goal)
    model.minimize(sum(objective))
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 1
    solver.parameters.max_time_in_seconds = budget
    status = solver.solve(model)
    report = dict(lo=lo,hi=hi,goal=goal,status=solver.status_name(status),bound=solver.best_objective_bound,
                  branches=solver.num_branches, seconds=round(solver.wall_time,3))
    if status not in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return report,None
    new_ops = sorted(pg.ops,key=lambda op: solver.value(pos[op.dest]))
    remap = list(range(32))+[o.dest for o in new_ops]
    new = ea.canonicalize_ssa(ea.SSAProgram(new_ops,pg.outputs))
    n,b,e,r,_,_=ea.extract_liveness_and_cliques(new)
    ts = [next(t for t,x in enumerate(tiers[v],1) if solver.value(x)) for v in remap]
    ir = ea.emit_ir_from_ssa(new,ea.color_tiers_fast(n,b,e,r,ts))
    cost = ea.verify_and_score_ir(ir)
    assert cost == solver.objective_value
    report['cost'] = cost
    return report,ir

if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--seed',default='best_early_outer.ir')
    p.add_argument('--goal',type=int,default=668)
    p.add_argument('--budget',type=float,default=25)
    p.add_argument('--label',default='joint')
    p.add_argument('windows', nargs='+', help='Inclusive one-based first:last instructions')
    a = p.parse_args()
    base = (W/a.seed).read_text()
    for part in a.windows:
        status,ir = solve(base,*map(int,part.split(':')),a.budget,a.goal)
        print(json.dumps(status),flush=True)
        if ir:
            a.goal = status['cost']-1
            (W/f"{a.label}_{status['cost']}.ir").write_text(ir)
