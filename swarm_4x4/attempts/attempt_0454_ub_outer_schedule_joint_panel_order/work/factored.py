"""Restrict tier-matched merges to their earliest legal fixed-operation gap."""
import argparse
from collections import defaultdict, Counter
from itertools import combinations
from pathlib import Path
import time

from ortools.sat.python import cp_model
from beam import Panel, ea, span


WORK = Path(__file__).resolve().parent


def maps(pool, parents=(), path=()):
    if len(pool) == 1:
        yield parents, path
        return
    role = 4 + len(path)
    for (a, am), (b, bm) in combinations(pool, 2):
        rest = [(v, m) for v, m in pool if v not in (a,b)]
        yield from maps([*rest, (role, am | bm)],
                        parents + ((a, role-4), (b, role-4)),
                        path + (tuple(sorted((am,bm))),))


TREES = [(tuple(dict(parents)[i] for i in range(6)), path)
         for parents,path in maps([(i,1<<i) for i in range(4)])]


def solve(args):
    start = time.monotonic()
    pg, addresses = ea.parse_ir_to_ssa((WORK/args.anchor).read_text())
    outputs = tuple(map(int,args.outputs.split(',')))
    panel = Panel(pg,outputs)
    n = len(panel.fixed)
    stride = 3*len(outputs)+1
    finish = (n+1)*stride
    model = cp_model.CpModel()
    births = {op.dest: (i+1)*stride for i,op in enumerate(panel.fixed)}
    original = {}
    original_row = defaultdict(list)
    gap_usage = Counter()
    for gap,(c,a,b) in zip(panel.slots,panel.original):
        gap_usage[gap] += 1
        slot = gap*stride+gap_usage[gap]
        original_row[c].append((slot,a,b))
        original[c,a|b] = slot

    sem = ea.decompile_semantics(pg)
    values = {(c,mask):v for v,(tag,c,mask) in sem.items() if tag=='C' and c in outputs}
    _,_,_,reads,_,_ = ea.extract_liveness_and_cliques(pg)

    occupancies = defaultdict(list)
    demands = defaultdict(list)
    cost_terms = []

    def lifetime(birth, death, name, weight, known, fixed=False):
        tiers = range(1,args.tiers+1)
        if isinstance(birth,int) and isinstance(death,int):
            duration = death-birth
        else:
            duration = model.new_int_var(1,finish,name+'_span')
            model.add(duration==death-birth)
        ts = []
        weighted = []
        for tier in tiers:
            if fixed and abs(known-tier)>args.tier_band:
                continue
            use = model.new_bool_var(f'{name}_t{tier}')
            interval = model.new_optional_interval_var(birth,duration,death,use,
                                                       f'{name}_i{tier}')
            occupancies[tier].append(interval)
            demands[tier].append(1)
            cost_terms.append(use*(weight*tier))
            ts.append(use)
            weighted.append(tier*use)
            if known:
                model.add_hint(use,int(tier==known))
        model.add_exactly_one(ts)
        tier_id = model.new_int_var(1,args.tiers,name+'_tier')
        model.add(tier_id == sum(weighted))
        return tier_id

    deaths = {}
    for op in panel.fixed:
        for v in op.srcs:
            deaths[v] = births[op.dest]
    for c,v in enumerate(pg.outputs):
        if c not in outputs:
            deaths[v] = finish
    for v,d in deaths.items():
        lifetime(births.get(v,0),d,f'v{v}',reads[v],ea.addr_cost(addresses[v]),True)

    additions = {}
    tree_vars = {}
    peak = []
    structural_changes = []
    pressure_terms = []
    for c in outputs:
        leaves = [births[values[c,1<<i]] for i in range(4)]
        ref = original_row[c]
        origpath = tuple((a,b) for _,a,b in ref)
        old_masks = [a|b for a,b in origpath]
        allowed = [(i,p,m) for i,(p,m) in enumerate(TREES)
                   if not args.balance or c not in args.balance or
                   any(a.bit_count() == b.bit_count() == 2 for a,b in m)]
        old_tree = next(i for i,(_,m) in enumerate(TREES) if m==origpath)
        times = []
        min_gaps = []
        gaps = []
        for j,(slot,_,_) in enumerate(ref):
            g = slot//stride
            lo = 0 if args.free else max(0,g-args.band)
            hi = n if args.free else min(n,g+args.band)
            # All leaves used by an addition must precede its time.
            lo = max(lo,sorted(leaves)[j+1]//stride)
            domain = cp_model.Domain.from_intervals(
                [(i*stride+1,i*stride+stride-1) for i in range(lo,hi+1)])
            t = model.new_int_var_from_domain(domain,f'c{c}_a{j}')
            model.add_hint(t,slot)
            times.append(t)
            min_gaps.append(lo)
            merge_gap = model.new_int_var(lo,hi,f'c{c}_g{j}')
            model.add(merge_gap*stride < t)
            model.add(t < (merge_gap+1)*stride)
            gaps.append(merge_gap)
        model.add(times[0]<times[1])
        model.add(times[1]<times[2])
        additions[c] = times
        tree = model.new_int_var_from_domain(cp_model.Domain.from_values(
            [i for i,_,_ in allowed]),f'c{c}_tree')
        tree_vars[c] = tree
        model.add_hint(tree,old_tree)
        change = model.new_bool_var(f'c{c}_changed')
        model.add_allowed_assignments([tree,change],
            [(i,int(sorted(m)!=sorted(origpath))) for i,_,m in allowed])
        structural_changes.append(change)
        parent = [model.new_int_var(0,2,f'c{c}_parent{i}') for i in range(6)]
        model.add_allowed_assignments([tree,*parent],[(i,*p) for i,p,_ in allowed])
        tier_ids = []
        for v,b in enumerate([*leaves,*times]):
            if v < 6:
                d = model.new_int_var(1,finish-1,f'c{c}_death{v}')
                model.add_element(parent[v],times,d)
                model.add(d>b)
            else:
                d = finish
            mask = 1<<v if v<4 else old_masks[v-4]
            tier_ids.append(lifetime(b,d,f'c{c}_v{v}',1,ea.addr_cost(addresses[values[c,mask]])))
            if v<6:
                pressure_terms.append(d-b)
        if args.normalize:
            birth_gaps = [b//stride for b in leaves] + gaps
            for j,g in enumerate(gaps):
                children = [model.new_int_var(0,3+j,f'c{c}_a{j}_child{k}') for k in range(2)]
                model.add_allowed_assignments([tree,*children],
                    [(i,*(v for v,d in enumerate(p) if d==j)) for i,p,_ in allowed])
                sources = []
                matches = []
                for k,child in enumerate(children):
                    child_tier = model.new_int_var(1,args.tiers,f'c{c}_a{j}_child{k}_tier')
                    model.add_element(child,tier_ids[:4+j],child_tier)
                    child_gap = model.new_int_var(0,n,f'c{c}_a{j}_child{k}_gap')
                    model.add_element(child,birth_gaps[:4+j],child_gap)
                    sources.append(child_gap)
                    match = model.new_bool_var(f'c{c}_a{j}_match{k}')
                    model.add(child_tier==tier_ids[4+j]).only_enforce_if(match)
                    model.add(child_tier!=tier_ids[4+j]).only_enforce_if(~match)
                    matches.append(match)
                earliest = model.new_int_var(0,n,f'c{c}_a{j}_earliest')
                model.add_max_equality(earliest,[min_gaps[j],*sources,*gaps[max(0,j-1):j]])
                model.add(g==earliest).only_enforce_if(matches[0])
                model.add(g==earliest).only_enforce_if(matches[1])
        peak.extend(times)
    model.add_all_different(peak)
    for t,intervals in occupancies.items():
        model.add_cumulative(intervals,demands[t],2*t-1)
    model.add(sum(cost_terms)<=args.cap)
    model.add(sum(structural_changes)>=args.changes)
    if args.min_pressure:
        model.minimize(sum(pressure_terms))
    print('model',model.model_stats(),'build',round(time.monotonic()-start,3),flush=True)
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = args.workers
    solver.parameters.random_seed = 454
    solver.parameters.max_time_in_seconds = args.seconds
    solver.parameters.log_search_progress = args.verbose
    status = solver.solve(model)
    print('status',solver.status_name(status),'wall',round(time.monotonic()-start,3),
          'branches',solver.num_branches,flush=True)
    if status not in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return
    route = sorted((solver.value(t),c,a,b)
                   for c,times in additions.items()
                   for t,(a,b) in zip(times,TREES[solver.value(tree_vars[c])][1]))
    slots = [t//stride for t,_,_,_ in route]
    path = [(c,a,b) for _,c,a,b in route]
    out = panel.build(slots,path)
    place, score, exact = ea.solve_tier_exact(out,max_tier=8,time_limit=8)
    assert place and ea.verify_and_score_ir(ea.emit_ir_from_ssa(out,place)) == score
    print('placed',score,exact,'span',span(out),'model cost',solver.value(sum(cost_terms)),
          'route',list(zip(slots,path)),flush=True)
    (WORK/args.output).write_text(ea.emit_ir_from_ssa(out,place))


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--outputs',default='4,5')
    p.add_argument('--anchor',default='control.ir')
    p.add_argument('--output',default='factored.ir')
    p.add_argument('--band',type=int,default=3)
    p.add_argument('--tier-band',type=int,default=12)
    p.add_argument('--normalize',action='store_true')
    p.add_argument('--free',action='store_true')
    p.add_argument('--balance',type=int,nargs='*')
    p.add_argument('--changes',type=int,default=1)
    p.add_argument('--tiers',type=int,default=8)
    p.add_argument('--cap',type=int,default=665)
    p.add_argument('--seconds',type=float,default=20)
    p.add_argument('--workers',type=int,default=1)
    p.add_argument('--min-pressure',action='store_true')
    p.add_argument('--verbose',action='store_true')
    solve(p.parse_args())
