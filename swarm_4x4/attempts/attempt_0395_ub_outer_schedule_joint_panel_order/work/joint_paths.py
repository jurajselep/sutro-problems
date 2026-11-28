"""A set-partitioning model over whole output paths and unlabelled lifetimes."""
import argparse
import json
from collections import Counter, defaultdict
from itertools import combinations
import time

from ortools.sat.python import cp_model
from panel import WORK, Panel, ea, signature


def intervals_for_path(products, path):
    birth = {mask:a for a,mask,_ in products}
    spans = []
    for slot,a,b in path:
        x,y = birth.pop(a),birth.pop(b)
        assert max(x,y)<slot and a&b==0
        spans.extend(((x,slot),(y,slot)))
        birth[a|b] = slot
    assert list(birth)==[15]
    return (*spans,(birth[15],products[0][2]))


def output_paths(products, domains):
    def visit(role, pool, path, intervals):
        if role == 3:
            yield path, (*intervals, (path[-1][0], products[0][2]))
            return
        for slot in domains[role]:
            if role and slot <= path[-1][0]:
                continue
            alive = pool | {mask: birth for birth,mask,_ in products
                            if (not role or birth > path[-1][0]) and birth < slot}
            for a,b in combinations(sorted(alive), 2):
                remain = {mask: birth for mask,birth in alive.items() if mask not in (a,b)}
                remain[a|b] = slot
                if role == 2 and a|b != 15:
                    continue
                yield from visit(role+1, remain, (*path,(slot,a,b)),
                                 (*intervals,(alive[a],slot),(alive[b],slot)))
    yield from visit(0, {}, (), ())


def solve(args):
    start = time.monotonic()
    pg, original_addr = ea.parse_ir_to_ssa((WORK/args.anchor).read_text())
    outputs = tuple(map(int,args.outputs.split(',')))
    panel = Panel(pg, outputs)
    fixed = panel.fixed
    original_slots = []
    occurrences = Counter()
    for gap in panel.slots:
        original_slots.append((gap, occurrences[gap]))
        occurrences[gap] += 1
    orig = defaultdict(list)
    for slot,(c,a,b) in zip(original_slots,panel.original):
        orig[c].append((slot,a,b))

    grid_band = max([args.band,*args.expand])
    all_slots = set(original_slots)
    if not args.fixed_slots:
        for gap in occurrences:
            for g in range(max(0,gap-grid_band), min(len(fixed),gap+grid_band)+1):
                all_slots.update((g,r) for r in range(max(args.slots,occurrences[g])))
    positions = sorted({*( (g,-1) for g in range(1,len(fixed)+1)), *all_slots})
    position = {pair:i for i,pair in enumerate(positions,1)}
    finish = len(positions)+1
    births = {op.dest:position[g,-1] for g,op in enumerate(fixed,1)}
    indexed_slots = {position[s]:s for s in all_slots}
    leaves = defaultdict(list)
    for idx,(c,mask,dest) in panel.leaves.items():
        leaves[c].append((births[dest],mask,finish))
    sem = ea.decompile_semantics(pg)
    src = {(c,mask):v for v,(tag,c,mask) in sem.items() if tag == 'C' and c in outputs}
    weights = ea.extract_liveness_and_cliques(pg)[3]
    model = cp_model.CpModel()
    choices = {}
    slot_users = defaultdict(list)
    uses = defaultdict(list)
    known_tiers = defaultdict(Counter)
    per_c = {}
    column_file = WORK/args.column_pool if args.column_pool else None
    column_pool = json.loads(column_file.read_text()) if column_file and column_file.exists() else {}
    changed = []
    changed_orders = []
    pressure = []
    for c in outputs:
        original = tuple((position[s],a,b) for s,a,b in orig[c])
        domains = [sorted(i for i,(gap,_) in indexed_slots.items()
                          if abs(gap-s[0]) <= args.band) for s,_,_ in orig[c]]
        cases = dict(output_paths(leaves[c], domains))
        for extra in column_pool.get(str(c),[]):
            extra = tuple((position[g,r],a,b) for g,r,a,b in extra)
            cases[extra] = intervals_for_path(leaves[c],extra)
        cases = list(cases.items())
        cases.sort(key=lambda x: sum(b-a for a,b in x[1]))
        per_c[c] = len(cases)
        row = []
        for path,intervals in cases:
            if args.branch_pair and args.branch_pair[0] == c:
                if path[0][1] | path[0][2] != args.branch_pair[1]:
                    continue
            is_original = path == original
            if args.force_balance == c and not any(a.bit_count()==b.bit_count()==2 for _,a,b in path):
                continue
            v = model.new_bool_var(f'path_{c}_{len(row)}')
            row.append(v)
            choices[v] = (c,path)
            for slot,_,_ in path:
                slot_users[slot].append(v)
            for interval,multiplicity in Counter(intervals).items():
                uses[interval].append((v,multiplicity))
            model.add_hint(v,int(is_original))
            spans = sum(indexed_slots[b][0]-positions[a-1][0] for a,b in intervals if b != finish)
            pressure.append((v,spans))
            if tuple(sorted((a,b) for _,a,b in path)) != signature(panel.original,c):
                changed.append(v)
            if [indexed_slots[i] for i,_,_ in path] != [s for s,_,_ in orig[c]]:
                changed_orders.append(v)
            if is_original:
                for (slot,a,b), (left,right) in zip(path,zip(intervals[::2],intervals[1::2])):
                    known_tiers[left][ea.addr_cost(original_addr[src[c,a]])] += 1
                    known_tiers[right][ea.addr_cost(original_addr[src[c,b]])] += 1
                known_tiers[intervals[-1]][ea.addr_cost(original_addr[pg.outputs[c]])] += 1
        model.add_exactly_one(row)

    slot_refs = {}
    for slot,row in slot_users.items():
        if len(row)>1 or args.expand:
            slot_refs[slot] = model.add_at_most_one(row).index
    if args.change_tree:
        model.add(sum(changed)>=args.change_tree)
    if args.change_order:
        model.add(sum(changed_orders)>=args.change_order)

    def lifetime(a,b,weight,label,ub,hints):
        for t in range(1,args.tiers+1):
            x = model.new_int_var(0,min(ub,2*t-1),f'{label}_{t}')
            model.add_hint(x,hints[t])
            occupancy[t][a].append((b,x,min(ub,2*t-1)))
            cost.append(weight*t*x)
            yield x

    cost = []
    occupancy = {t:defaultdict(list) for t in range(1,args.tiers+1)}
    death = {}
    for op in fixed:
        for v in op.srcs:
            death[v] = births[op.dest]
    for c,v in enumerate(pg.outputs):
        if c not in outputs:
            death[v] = finish
    fixed_tiers = {}
    for v,b in death.items():
        a = births.get(v,0)
        fixed_tiers[v] = list(lifetime(a,b,weights[v],f'v{v}',1,
                                       Counter({ea.addr_cost(original_addr[v]):1})))
        model.add(sum(fixed_tiers[v])==1)
    for (a,b),items in uses.items():
        # One interval can appear in alternative paths. The sum counts the
        # selected copies and the tier variables distribute exactly that many.
        ub = sum(max(m for v,m in items if choices[v][0]==c)
                 for c in {choices[v][0] for v,_ in items})
        tier = list(lifetime(a,b,1,f'interval_{a}_{b}',ub,known_tiers[a,b]))
        model.add(sum(tier)==sum(v*m for v,m in items))
    capacity_refs = {}
    for t,by_start in occupancy.items():
        active = []
        for a in sorted(by_start):
            active = [(b,x,ub) for b,x,ub in active if b>a]
            active.extend(by_start[a])
            if sum(ub for _,_,ub in active)>2*t-1 or args.expand:
                capacity_refs[t,a] = model.add(sum(x for _,x,_ in active)<=2*t-1).index
    if args.price:
        from path_prices import restrict_with_prices
        model.minimize(sum(cost))
        excluded, dual = restrict_with_prices(model,args.cap,args.seconds,args.lp_method)
        if args.expand and dual:
            from project_prices import project
            project(args, dual, capacity_refs, slot_refs, finish, orig, indexed_slots,
                    leaves, [(births.get(v,0),b,weights[v]) for v,b in death.items()],
                    output_paths, intervals_for_path, choices.values(), column_file, column_pool)
        if excluded:
            print('status PRICE_EXCLUDED',flush=True)
            return
        model.clear_objective()
        if args.price_only:
            return
    model.add(sum(cost)<=args.cap)
    if args.min_pressure:
        model.minimize(sum(v*w for v,w in pressure))

    print('paths',per_c,'intervals',len(uses),'model',model.model_stats(),
          'build',round(time.monotonic()-start,3),flush=True)
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.random_seed = 395
    solver.parameters.max_time_in_seconds = args.seconds
    solver.parameters.log_search_progress = args.verbose
    status = solver.solve(model)
    print('status',solver.status_name(status),'branches',solver.num_branches,
          'wall',round(time.monotonic()-start,3),flush=True)
    if status not in (cp_model.FEASIBLE,cp_model.OPTIMAL):
        return
    merges = sorted((i,c,a,b) for v,(c,path) in choices.items() if solver.value(v)
                    for i,a,b in path)
    slots = [indexed_slots[i][0] for i,_,_,_ in merges]
    path = [(c,a,b) for _,c,a,b in merges]
    print('out',slots,path,'modeled cost',solver.value(sum(cost)),flush=True)
    proposal = panel.build(slots,path)
    # Independently recolor the selected complete trace.
    assign,score,exact = ea.solve_tier_exact(proposal, max_tier=8,time_limit=10)
    assert assign and score <= args.cap, (score,args.cap)
    ir = ea.emit_ir_from_ssa(proposal,assign)
    assert ea.verify_and_score_ir(ir) == score
    (WORK/args.output).write_text(ir)
    print('replayed',score,exact,flush=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--outputs',default='0,4,8,12,13')
    p.add_argument('--band',type=int,default=2)
    p.add_argument('--slots',type=int,default=1)
    p.add_argument('--tiers',type=int,default=8)
    p.add_argument('--cap',type=int,default=664)
    p.add_argument('--seconds',type=float,default=25)
    p.add_argument('--force-balance',type=int,default=-1)
    p.add_argument('--change-tree',type=int,default=0)
    p.add_argument('--change-order',type=int,default=0)
    p.add_argument('--anchor',default='control.ir')
    p.add_argument('--output',default='joint.ir')
    p.add_argument('--fixed-slots',action='store_true')
    p.add_argument('--verbose',action='store_true')
    p.add_argument('--min-pressure',action='store_true')
    p.add_argument('--price',action='store_true')
    p.add_argument('--price-only',action='store_true')
    p.add_argument('--lp-method',default='highs',choices=['highs','highs-ds','highs-ipm'])
    p.add_argument('--branch-pair',nargs=2,type=int)
    p.add_argument('--expand',nargs='*',type=int,default=[])
    p.add_argument('--column-pool')
    p.add_argument('--columns-per-output',type=int,default=16)
    solve(p.parse_args())
