"""Choose two reduction trees and reschedule their panels under exact tier capacities."""
import argparse
from collections import defaultdict
from itertools import combinations
from pathlib import Path

from ortools.sat.python import cp_model
from dual import ea


def trees():
    for a,b in combinations(range(4),2):
        c,d = (j for j in range(4) if j not in (a,b))
        yield ((a,b),(4,c),(5,d))
        yield ((a,b),(4,d),(5,c))
        if a == 0:
            yield ((a,b),(c,d),(4,5))


def solve(args):
    pg, addr = ea.parse_ir_to_ssa(Path(args.seed).read_text())
    sem = ea.decompile_semantics(pg)
    ops = list(pg.ops)
    n = len(ops)
    chosen = [tuple(o.dest for o in ops if o.code == op and sem[o.dest][:2] == ('C', c))
              for c in args.cells for op in ('mul','add')]
    changed = set(sum(chosen, ()))
    affected = {v for v in changed if v >= args.cut+32}
    for v in changed:
        for u in range(max(32,v-args.radius), min(n+32,v+args.radius+1)):
            if u >= args.cut+32:
                affected.add(u)
    tracked_cols = {c%4 for c in args.cells}
    affected.update(o.dest for o in ops if o.dest>=args.cut+32 and o.code=='copy'
                    and (sem[o.dest][0]=='A' and sem[o.dest][2]==3
                         or sem[o.dest][0]=='B' and sem[o.dest][1]==3 and sem[o.dest][2] in tracked_cols))
    free_slots = sorted(v-31 for v in affected)
    mod = cp_model.CpModel()
    pos = {v: 0 for v in range(32)}
    for o in ops:
        v = o.dest
        if v not in affected:
            pos[v] = v-31
            continue
        allowed = [t for t in free_slots if abs(t-(v-31)) <= args.band]
        pos[v] = mod.new_int_var_from_domain(cp_model.Domain.from_values(allowed), f'pos{v}')
        mod.add_hint(pos[v],v-31)
    mod.add_all_different([pos[v] for v in affected])

    # Conditional data dependencies preserve all other instructions and their operand routing.
    ends = defaultdict(list)
    for v in pg.outputs:
        ends[v].append(n+1)

    def read(v, use, active=None):
        if active is None:
            mod.add(pos[v] < use)
            ends[v].append(use)
        else:
            mod.add(pos[v] < use).only_enforce_if(active)
            used = mod.new_int_var(0,n,f'use{v}_{len(ends[v])}')
            mod.add(used == use).only_enforce_if(active)
            mod.add(used == 0).only_enforce_if(~active)
            ends[v].append(used)

    dynamic = set(chosen[1]+chosen[3])
    decision = {}
    for products, reductions in zip(chosen[::2], chosen[1::2]):
        vals = products + reductions
        recipes = list(trees())
        enable = [mod.new_bool_var(f'tree{reductions[0]}_{i}') for i in range(len(recipes))]
        mod.add_exactly_one(enable)
        decision[reductions] = [(e,recipe,vals) for e,recipe in zip(enable,recipes)]
        for r,out in enumerate(reductions):
            for v in vals[:4+r]:
                using = [e for e,recipe in zip(enable,recipes) if vals.index(v) in recipe[r]]
                if not using:
                    continue
                if len(using) == len(enable):
                    read(v,pos[out])
                else:
                    optional = mod.new_bool_var(f'arc{v}_{out}')
                    mod.add(sum(using)==optional)
                    read(v,pos[out],optional)
        for e,recipe in zip(enable,recipes):
            match = all(set(ops[v-32].srcs) == {vals[i],vals[j]} for v,(i,j) in zip(reductions,recipe))
            mod.add_hint(e,int(match))

    # Allow both stages to read any existing replica of the selected inputs.
    copies = {o.dest:o.srcs[0] for o in ops if o.code=='copy'}
    by_sem = defaultdict(list)
    for v,tag in sem.items():
        if tag[0] in ('A','B'): by_sem[tag].append(v)
    route_tags = {sem[s] for c in args.cells for v in chosen[2*args.cells.index(c)]
                  for s in ops[v-32].srcs
                  if sem[s][0]=='A' and sem[s][2]==3 or sem[s][0]=='B' and sem[s][1]==3}
    reroute = {}
    for o in ops:
        v = o.dest
        if v in dynamic:
            continue
        for idx,s in enumerate(o.srcs):
            alts = by_sem.get(sem[s], [])
            if o.code != 'mul' or sem[s] not in route_tags or v < args.cut+32 or len(alts)<2:
                read(s,pos[v])
                continue
            choices = [(mod.new_bool_var(f'route{v}_{idx}_{u}'),u) for u in alts]
            mod.add_exactly_one(flag for flag,u in choices)
            for flag,u in choices:
                read(u,pos[v],flag)
                mod.add_hint(flag,int(u==s))
            reroute[v,idx] = choices

    active_lo, active_hi=min(free_slots),max(free_slots)
    tiers = {}
    time_in_tier = defaultdict(list)
    latest = {v: max((o.dest-31 for o in ops if v in o.srcs),default=0) for v in range(n+32)}
    for v in pg.outputs:
        latest[v] = n+1
    for v in range(n+32):
        use = ends[v]
        if not use:
            raise ValueError(v)
        if all(isinstance(u,int) for u in use):
            end = max(use)
        else:
            end = mod.new_int_var(0,n+1,f'end{v}')
            mod.add_max_equality(end,use)
        # A copy whose assigned readers all use originals can stay as a dead write.
        if v in copies:
            true_end = mod.new_int_var(1,n+1,f'write{v}')
            mod.add_max_equality(true_end,[end,pos[v]+1])
            end = true_end
        if isinstance(end,int) and isinstance(pos[v],int):
            duration = end-pos[v]
        else:
            duration = mod.new_int_var(1,n+1,f'span{v}')
            mod.add(duration==end-pos[v])
        opts = [mod.new_bool_var(f'tier{v}_{t}') for t in range(1,8)]
        mod.add_exactly_one(opts)
        tier = mod.new_int_var(1,7,f'tier{v}')
        mod.add(tier == sum(t*e for t,e in enumerate(opts,1)))
        mod.add_hint(tier,ea.addr_cost(addr[v]))
        tiers[v]=tier
        if latest[v] <= args.cut and v not in changed and all(isinstance(u,int) for u in use):
            mod.add(tier == ea.addr_cost(addr[v]))
        if args.pin and v not in changed and v not in affected:
            t = ea.addr_cost(addr[v])
            nearby = any(v in ops[u-32].srcs for u in affected)
            is_active = (max(v-31,0)<=active_hi and latest[v]>=active_lo
                         and (sem[v][0]=='C' or t<=3))
            if not nearby and not is_active:
                mod.add(tier==t)
            elif not nearby and is_active:
                mod.add(tier>=max(1,t-args.slack))
                mod.add(tier<=min(7,t+args.slack))
            elif v < 32:
                mod.add(tier >= max(t-1,1))
                mod.add(tier <= min(t+1,7))
        for t,e in enumerate(opts,1):
            time_in_tier[t].append(mod.new_optional_interval_var(pos[v],duration,end,e,f'v{v}_{t}'))
    for t,intervals in time_in_tier.items():
        mod.add_cumulative(intervals,[1]*len(intervals),2*t-1)

    # Every quadratic value is read once (including exits), whichever tree is selected.
    costs = [tiers[v] for v in range(n+32) if sem[v][0]=='C']
    for o in ops:
        if o.dest in dynamic or o.code == 'add':
            continue
        for i,s in enumerate(o.srcs):
            routes = reroute.get((o.dest,i))
            if routes is None:
                costs.append(tiers[s])
            else:
                cost = mod.new_int_var(1,7,f'rcost{o.dest}_{i}')
                for flag,u in routes:
                    mod.add(cost == tiers[u]).only_enforce_if(flag)
                costs.append(cost)
    mod.add(sum(costs) <= args.cap)
    moves = [pos[v] != (v-31) for v in changed & affected]
    if moves and not args.control:
        pos_kept = [mod.new_bool_var(f'kept{v}') for v in changed & affected]
        for flag,v in zip(pos_kept,changed & affected):
            mod.add(pos[v] == v-31).only_enforce_if(flag)
            mod.add(pos[v] != v-31).only_enforce_if(~flag)
        mod.add_bool_or([~v for v in pos_kept])
    sol = cp_model.CpSolver()
    sol.parameters.max_time_in_seconds = args.seconds
    sol.parameters.num_workers = args.workers
    sol.parameters.random_seed = 79
    status = sol.solve(mod)
    print(args.cells, 'affected', len(affected), 'band', args.band, 'reroutable reads', len(reroute),
          'status', sol.status_name(status), 'branches', sol.num_branches, flush=True)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return
    for reductions, options in decision.items():
        for enable, recipe, vals in options:
            if sol.value(enable):
                for v,(i,j) in zip(reductions,recipe):
                    ops[v-32]=ea.SSAOp('add',v,(vals[i],vals[j]))
    for (v,i),routes in reroute.items():
        src = list(ops[v-32].srcs)
        src[i] = next(u for flag,u in routes if sol.value(flag))
        ops[v-32]=ea.SSAOp('mul',v,tuple(src))
    ordered = sorted(ops,key=lambda o: sol.value(pos[o.dest]))
    trace = ea.canonicalize_ssa(ea.SSAProgram(ordered,pg.outputs))
    allocation, cost, exact = ea.solve_tier_exact(trace,max_tier=8,time_limit=3)
    print('exact allocation',cost,exact,flush=True)
    if allocation is not None:
        ir = ea.emit_ir_from_ssa(trace,allocation)
        assert ea.verify_and_score_ir(ir) == cost
        Path(args.output).write_text(ir)


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('seed')
    p.add_argument('output')
    p.add_argument('cells',type=int,nargs=2)
    p.add_argument('--cut',type=int,default=81)
    p.add_argument('--radius',type=int,default=0)
    p.add_argument('--band',type=int,default=12)
    p.add_argument('--cap',type=int,default=665)
    p.add_argument('--seconds',type=float,default=25)
    p.add_argument('--control',action='store_true')
    p.add_argument('--slack',type=int,default=0)
    p.add_argument('--workers',type=int,default=1)
    p.add_argument('--pin',action='store_true')
    solve(p.parse_args())
