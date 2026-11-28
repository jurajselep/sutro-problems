"""Joint panel tree selection, add timing, and exact tier-capacity placement."""
import argparse
from pathlib import Path
import time

from ortools.sat.python import cp_model
from panel_search import W, ea, PanelSearch


def solve(args, outputs, span, local):
    raw = args.anchor.read_text()
    search = PanelSearch(raw)
    base = search.base
    model = cp_model.CpModel()
    scale = 8
    n, old_birth, old_end, reads, _, _ = ea.extract_liveness_and_cliques(base)
    exit_time = scale*(len(base.ops)+1)
    active = {v for c in outputs for v in search.rows[c][4:]}
    movable_end = {v for c in outputs for v in search.rows[c][:6]}
    occupied = {old_birth[op.dest]*scale for op in base.ops if op.dest not in active}
    birth = [b*scale for b in old_birth]
    end = [e*scale for e in old_end]
    change = {}
    selected = {}
    for c in outputs:
        row = search.rows[c]
        tree0 = search.original[c][0]
        tree = model.new_int_var(0,14,f'tree{c}')
        model.add_hint(tree,tree0)
        selected[c] = tree
        second = sorted(old_birth[v] for v in row[:4])[1]
        fourth = max(old_birth[v] for v in row[:4])
        for j,v in enumerate(row[4:]):
            lower = fourth if j == 2 else second
            lo = max(scale*lower+1,(old_birth[v]-span)*scale)
            hi = min(exit_time-1,(old_birth[v]+span)*scale)
            birth[v] = model.new_int_var_from_domain(
                cp_model.Domain.from_values([i for i in range(lo,hi+1) if i not in occupied]),
                f'b{v}')
            model.add_hint(birth[v],old_birth[v]*scale)

        table = []
        for i,t in enumerate(ea.ALL_15_TREES):
            consumers = [None]*6
            for j, pair in enumerate(t):
                for x in pair:
                    consumers[x] = j
            table.append([i,*consumers])
        parents = [model.new_int_var(0,2,f'par{v}') for v in row[:6]]
        model.add_allowed_assignments([tree,*parents],table)
        for v,parent,par0 in zip(row,parents,table[tree0][1:]):
            model.add_hint(parent,par0)
            end[v] = model.new_int_var(1,exit_time-1,f'e{v}')
            model.add_element(parent,[birth[a] for a in row[4:]],end[v])
            model.add_hint(end[v],old_end[v]*scale)
            model.add(end[v]>birth[v])
        changed = model.new_bool_var(f'changed{c}')
        model.add(tree != tree0).only_enforce_if(changed)
        model.add(tree == tree0).only_enforce_if(~changed)
        change[c] = changed

    model.add(sum(change.values()) >= args.changed)
    model.add_all_different([birth[v] for v in sorted(active)])
    intervals = [[] for _ in range(args.tiers)]
    terms = []
    choices = {}
    frozen = 0
    for v in range(n):
        tier0 = ea.addr_cost(search.address[v])
        original_b = old_birth[v]*scale
        original_e = old_end[v]*scale
        if v in active or v in movable_end:
            size = model.new_int_var(1,exit_time,f'd{v}')
            model.add(size == end[v]-birth[v])
            model.add_hint(size,original_e-original_b)
        else:
            size = end[v]-birth[v]
        # Local probe fixes non-output values with long or remote lifetimes.
        if local and v not in active and v not in movable_end:
            affected = [old_birth[a] for a in active]
            overlap = any(old_birth[v] <= a+5 and old_end[v] >= a-5 for a in affected)
            if (old_end[v]-old_birth[v] > local or not overlap):
                intervals[tier0-1].append(model.new_fixed_size_interval_var(birth[v],size,f'fix{v}'))
                frozen += tier0*reads[v]
                continue
        lits = [model.new_bool_var(f'x{v}_{i}') for i in range(1,args.tiers+1)]
        choices[v] = lits
        model.add_exactly_one(lits)
        for i,lit in enumerate(lits,1):
            terms.append(i*reads[v]*lit)
            model.add_hint(lit,i == tier0)
            intervals[i-1].append(model.new_optional_interval_var(birth[v],size,end[v],lit,f'i{v}_{i}'))
    for i,items in enumerate(intervals,1):
        model.add_cumulative(items,[1]*len(items),2*i-1)
    total = sum(terms)+frozen
    model.add(total <= args.cutoff)
    # Total unfinished-value lifetime over this time scale. Constants from the
    # fixed products are omitted because they have no effect on minimization.
    pressure = sum(birth[search.rows[c][j]]*(1 if j < 6 else 2)
                   for c in outputs for j in range(4,7))
    if args.minimize_pressure:
        model.minimize(pressure)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = args.seconds
    solver.parameters.num_workers = args.workers
    solver.parameters.random_seed = 95
    solver.parameters.linearization_level = args.linearization
    solver.parameters.log_search_progress = args.verbose
    status = solver.solve(model)
    print(outputs,'span',span,'local',local,solver.status_name(status),
          'branches',solver.num_branches,'wall',round(solver.wall_time,2),flush=True)
    if status not in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return
    steps = {op.dest: op for op in base.ops}
    for c in outputs:
        row = search.rows[c]
        tree = solver.value(selected[c])
        for j,(a,b) in enumerate(ea.ALL_15_TREES[tree],4):
            steps[row[j]] = ea.SSAOp('add',row[j],(row[a],row[b]))
    order = sorted(steps,key=lambda v: solver.value(birth[v]))
    remap = {v:v for v in range(32)} | {v:i+32 for i,v in enumerate(order)}
    prog = ea.canonicalize_ssa(ea.SSAProgram([steps[v] for v in order],base.outputs))
    tiers = [0]*n
    for v in range(n):
        tiers[remap[v]] = (
            next(i for i,lit in enumerate(choices[v],1) if solver.value(lit))
            if v in choices else ea.addr_cost(search.address[v]))
    n,b,e,r,_,_ = ea.extract_liveness_and_cliques(prog)
    placement = ea.color_tiers_fast(n,b,e,r,tiers)
    ir = ea.emit_ir_from_ssa(prog,placement)
    actual = ea.verify_and_score_ir(ir)
    assert actual == solver.value(total)
    print('witness',actual,[(c,solver.value(selected[c])) for c in outputs],flush=True)
    (W/f'{args.prefix}_{actual}.ir').write_text(ir)


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--anchor',type=Path,default=W/'control.ir')
    p.add_argument('--outputs',default='1,2,5,6,9,10')
    p.add_argument('--span',type=int,default=30)
    p.add_argument('--local',type=int,default=0)
    p.add_argument('--tiers',type=int,default=7)
    p.add_argument('--seconds',type=float,default=20)
    p.add_argument('--workers',type=int,default=1)
    p.add_argument('--changed',type=int,default=1)
    p.add_argument('--cutoff',type=int,default=664)
    p.add_argument('--linearization',type=int,default=2)
    p.add_argument('--verbose',action='store_true')
    p.add_argument('--minimize-pressure',action='store_true')
    p.add_argument('--prefix',default='sat')
    args = p.parse_args()
    for panel in args.outputs.split(';'):
        solve(args, [int(s) for s in panel.split(',')],args.span,args.local)
