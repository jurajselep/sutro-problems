"""Single-cut mixed panel scheduling with full-trace tier capacities."""
import argparse
from collections import defaultdict
from pathlib import Path
from ortools.sat.python import cp_model

from interchange import W, ea

def solve(anchor, panel, seconds, cap, mode, pin, encoding):
    base, initial_address = ea.parse_ir_to_ssa(anchor.read_text())
    semantics = ea.decompile_semantics(base)
    groups = defaultdict(list)
    consumers = defaultdict(list)
    semantic_consumers = defaultdict(list)
    n, old_b, old_e, reads, _, _ = ea.extract_liveness_and_cliques(base)
    exit_time = len(base.ops) + 1
    for op in base.ops:
        for src in op.srcs:
            consumers[src].append(op.dest)
            if semantics[src][0] in ('A', 'B'):
                semantic_consumers[semantics[src]].append(op.dest)
        if op.code == 'mul':
            _, out, mask = semantics[op.dest]
            groups[(mask.bit_length()-1,out%4)].append(op.dest)
    columns = list(groups.items())
    (left, left_muls), (right, right_muls) = columns[panel:panel+2]
    earliest, latest = old_b[left_muls[0]], old_b[right_muls[-1]]
    # Include the copy staging the first column and the reductions before the next column.
    lo = earliest - (earliest > 1 and base.ops[earliest-2].code == 'copy')
    hi = (old_b[columns[panel+2][1][0]]-1 if panel+2 < len(columns) else len(base.ops))
    if hi > latest and base.ops[hi-1].code == 'copy':
        hi -= 1
    moved = [v for v in range(32,n) if lo <= old_b[v] <= hi]
    model = cp_model.CpModel()
    birth = old_b[:]
    for v in moved:
        birth[v] = model.new_int_var(lo, hi, f'b{v}')
        model.add_hint(birth[v],old_b[v])
    model.add_all_different([birth[v] for v in moved])
    for v in moved:
        for src in base.ops[v-32].srcs:
            model.add(birth[src] < birth[v])
    # Force a full input direction to finish ahead of a product on the left.
    # Fix the original left/right product orders only in the stable-merge run.
    if mode == 'stable':
        for chain in (left_muls, right_muls):
            for a,b in zip(chain,chain[1:]):
                model.add(birth[a]<birth[b])
    targets = []
    for tag, readers in semantic_consumers.items():
        if len([v for v in readers if base.ops[v-32].code == 'mul']) != 4:
            continue
        if max(readers) not in right_muls:
            continue
        for pivot in left_muls:
            tag_early = model.new_bool_var(f'early{tag}_{pivot}')
            for v in readers:
                if v != pivot:
                    model.add(birth[v] < birth[pivot]).only_enforce_if(tag_early)
                    model.add(birth[v] < old_b[max(readers)]).only_enforce_if(tag_early)
            # A pivot that also reads the same input cannot mark its release.
            if pivot in readers:
                model.add(tag_early == 0)
            targets.append(tag_early)
    model.add_bool_or(targets)

    intervals = [[] for _ in range(7)]
    choices = []
    ends = []
    costs = []
    for v in range(n):
        if v in base.outputs:
            end = exit_time
        elif any(r in moved for r in consumers[v]):
            end = model.new_int_var(1, exit_time, f'e{v}')
            model.add_max_equality(end,[birth[r] for r in consumers[v]])
            model.add_hint(end,old_e[v])
        else:
            end = old_e[v]
        ends.append(end)
        duration = end-birth[v]
        if not isinstance(duration,int):
            duration = model.new_int_var(1,exit_time,f'd{v}')
            model.add(duration == end-birth[v])
        options = [model.new_bool_var(f'x{v}_{tier}') for tier in range(1,8)]
        model.add_exactly_one(options)
        choices.append(options)
        if pin and v not in moved and not any(r in moved for r in consumers[v]):
            model.add(options[ea.addr_cost(initial_address[v])-1] == 1)
        for tier, lit in enumerate(options,1):
            if encoding == 'cumulative':
                intervals[tier-1].append(
                    model.new_optional_interval_var(birth[v],duration,end,lit,f'i{v}_{tier}'))
            model.add_hint(lit,ea.addr_cost(initial_address[v]) == tier)
            costs.append(tier*reads[v]*lit)
    if encoding == 'cumulative':
        for tier, items in enumerate(intervals,1):
            model.add_cumulative(items,[1]*len(items),2*tier-1)
    else:
        add_cut_capacities(model,birth,ends,old_b,old_e,choices,lo,hi,exit_time)
    model.add(sum(costs) <= cap)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_workers = 1
    solver.parameters.random_seed = 108
    status = solver.solve(model)
    print(panel,left,right,(lo,hi),mode,solver.status_name(status),
          'seconds',round(solver.wall_time,2),'branches',solver.num_branches,flush=True)
    if status not in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return
    order = sorted(range(32,n),key=lambda v:solver.value(birth[v]))
    trace = ea.canonicalize_ssa(ea.SSAProgram([base.ops[v-32] for v in order],base.outputs))
    tiers = [next(t for t,x in enumerate(choices[v],1) if solver.value(x))
             for v in [*range(32),*order]]
    n,b,e,r,_,_ = ea.extract_liveness_and_cliques(trace)
    placement = ea.color_tiers_fast(n,b,e,r,tiers)
    ir = ea.emit_ir_from_ssa(trace,placement)
    score = ea.verify_and_score_ir(ir)
    assert score == solver.value(sum(costs))
    print('witness',score,'early',[(tag,max(old_b[v] for v in users),
              max(solver.value(birth[v]) for v in users))
              for tag,users in semantic_consumers.items()
              if max(solver.value(birth[v]) for v in users)<max(old_b[v] for v in users)],flush=True)
    (W/f'sat_{panel}_{mode}_{score}.ir').write_text(ir)


def add_cut_capacities(model, birth, ends, old_b, old_e, choices, lo, hi, exit_time):
    """Use full-trace per-cut cardinalities with presence conditioned on tier."""
    constant_cuts = set()
    for t in range(1,exit_time+1):
        fixed = []
        dynamic = []
        for v,(b,e) in enumerate(zip(birth,ends)):
            if t <= lo or t > hi or isinstance(b,int) and isinstance(e,int):
                if old_b[v] < t <= old_e[v]:
                    fixed.append(v)
                continue
            if isinstance(b,int) and b >= t or isinstance(e,int) and e < t:
                continue
            activation = []
            if not isinstance(b,int):
                began=model.new_bool_var(f'before{v}_{t}')
                model.add(b<t).only_enforce_if(began)
                model.add(b>=t).only_enforce_if(~began)
                activation.append(began)
            if not isinstance(e,int):
                survives=model.new_bool_var(f'after{v}_{t}')
                model.add(e>=t).only_enforce_if(survives)
                model.add(e<t).only_enforce_if(~survives)
                activation.append(survives)
            dynamic.append((v,activation))
        if not dynamic:
            constant_cuts.add(tuple(fixed))
            continue
        for tier in range(7):
            terms = [choices[v][tier] for v in fixed]
            for v,activation in dynamic:
                both = model.new_bool_var(f'live{v}_{tier}_{t}')
                model.add_min_equality(both,[choices[v][tier],*activation])
                terms.append(both)
            model.add(sum(terms) <= 2*tier+1)
    sets = sorted([set(items) for items in constant_cuts],key=len,reverse=True)
    maximal = []
    for live in sets:
        if not any(live <= larger for larger in maximal):
            maximal.append(live)
    for live in maximal:
        for tier in range(7):
            model.add(sum(choices[v][tier] for v in sorted(live)) <= 2*tier+1)


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--anchor',type=Path,default=W/'control.ir')
    p.add_argument('--panels',type=int,nargs='+',default=[10,9,8,11,12,13,14,3,7,2,1,0,4,5,6])
    p.add_argument('--seconds',type=float,default=6)
    p.add_argument('--cap',type=int,default=664)
    p.add_argument('--encoding',choices=('cut','cumulative'),default='cumulative')
    p.add_argument('--pin',action='store_true')
    p.add_argument('--mode',choices=['stable','free'],default='stable')
    args = p.parse_args()
    for panel in args.panels:
        solve(args.anchor,panel,args.seconds,args.cap,args.mode,args.pin,args.encoding)
