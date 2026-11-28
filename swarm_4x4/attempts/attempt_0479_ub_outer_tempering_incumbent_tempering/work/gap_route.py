"""Jointly reassign neighboring adjoint packets using optional tier intervals."""
from collections import defaultdict
from pathlib import Path
import argparse
import itertools

from ortools.sat.python import cp_model

from adjoint479 import (WORK, SSAOp, SSAProgram, canonicalize_ssa,
                        emit_ir_from_ssa, packet_schedule, parse_ir_to_ssa,
                        pullback, verify_and_score_ir)
from exact_alloc import addr_cost, color_tiers_fast, extract_liveness_and_cliques


def solve(args):
    control, addresses = parse_ir_to_ssa(Path(args.reference).read_text())
    incumbent = parse_ir_to_ssa((WORK/"control.ir").read_text())[0]
    terms, _ = pullback(incumbent)
    _, roots = pullback(control)
    program = packet_schedule(control, terms, roots)
    owners = tuple(args.owners)
    stage_ids = defaultdict(list)
    fixed = []
    old_slot = {}
    stride = 5
    for idx, op in enumerate(program.ops, start=1):
        old_slot[op.dest] = stride*idx
        if op.code == "copy" and roots[op.dest] in owners:
            stage_ids[roots[op.dest]].append(op.dest)
        else:
            fixed.append(op)
    n = len(program.ops)
    exit_slot = stride*(n+1)
    copy_slots = {}
    old_stage_parents = {o.dest:o.srcs[0] for o in program.ops
                         if o.code=="copy" and roots[o.dest] in owners}
    for u in owners:
        old = stage_ids[u]
        assert len(old) <= 2
        uses = [old_slot[o.dest] for o in fixed if o.code=="mul"
                and any(roots[w] == u for w in o.srcs)]
        first = min(uses)
        last = max(uses)
        earliest = max(1,min([first]+[old_slot[w] for w in old])-stride*args.lead)
        while len(old) < 2:
            old.append(400+2*u+len(old))
        copy_slots[u] = [slot for slot in range(earliest,last+stride*args.band)
                         if slot%stride == 0 or slot%stride == stride-1]

    cp = cp_model.CpModel()
    pos = {u: 0 for u in range(32)}
    for op in fixed:
        v = op.dest
        if v not in args.move:
            pos[v] = old_slot[v]
            continue
        slots = [old_slot[w] for w in args.move
                 if abs(old_slot[w]-old_slot[v]) <= stride*args.band]
        pos[v] = cp.new_int_var_from_domain(cp_model.Domain.from_values(slots), f'op{v}')
        cp.add_hint(pos[v],old_slot[v])
    if args.move:
        cp.add_all_different([pos[v] for v in args.move])

    kinds = {o.dest:o.code for o in fixed}
    present = {}
    absent_slots = []
    for u in owners:
        for i,v in enumerate(stage_ids[u]):
            # Put unused captures in private slots beyond the terminal read.
            absent = exit_slot + 1 + len(absent_slots)
            absent_slots.append(absent)
            slots = [s for s in copy_slots[u]
                     if s not in {p for p in pos.values() if isinstance(p,int)}]
            pos[v] = cp.new_int_var_from_domain(cp_model.Domain.from_values(slots+[absent]),f'copy{v}')
            flag = cp.new_bool_var(f'live{v}')
            present[v] = flag
            kinds[v] = "copy"
            cp.add(pos[v] == absent).only_enforce_if(~flag)
            cp.add(pos[v] != absent).only_enforce_if(flag)
            cp.add_hint(pos[v],old_slot.get(v,absent))
            cp.add_hint(flag,v in old_stage_parents)
        a,b = stage_ids[u]
        cp.add_implication(present[b],present[a])
        if u in args.keep_second:
            cp.add(present[b] == 1)
        cp.add(pos[a] < pos[b]).only_enforce_if(present[b])
    cp.add_all_different([pos[v] for v in list(args.move)+list(present)])

    # Route each product operand and optional capture through one preceding node.
    reads = defaultdict(list)
    sources = {}
    changed = []
    hint_end = defaultdict(list)

    def attach(v,w,lit):
        if lit is None:
            if not isinstance(pos[v], int) or not isinstance(pos[w], int):
                cp.add(pos[v] < pos[w])
            else:
                assert pos[v] < pos[w]
            reads[v].append((pos[w],None))
        else:
            cp.add(pos[v] < pos[w]).only_enforce_if(lit)
            if v in present:
                cp.add_implication(lit,present[v])
            reads[v].append((pos[w],lit))

    def choose(w,index,vs,active=None,old=None):
        routes = {}
        for v in vs:
            flag = cp.new_bool_var(f'edge{v}_{w}_{index}')
            routes[v] = flag
            attach(v,w,flag)
            cp.add_hint(flag,v == old)
            if w not in present and v != old:
                changed.append(flag)
        cp.add(sum(routes.values()) == (1 if active is None else active))
        sources[w,index] = routes

    for op in fixed:
        v = op.dest
        for index,u in enumerate(op.srcs):
            root = roots.get(u)
            if root in owners:
                choose(v,index,[root,*stage_ids[root]],old=u)
            else:
                attach(u,v,None)
                sources[v,index] = u
            hint_end[u].append(old_slot[v])
    for u in owners:
        a,b = stage_ids[u]
        choose(a,0,[u],present[a],old=old_stage_parents.get(a))
        choose(b,0,[u,a],present[b],old=old_stage_parents.get(b))
    for u in program.outputs:
        reads[u].append((exit_slot,None))
        hint_end[u].append(exit_slot)
    if args.distinct:
        cp.add_bool_or(changed)
    if args.invert:
        u,v = args.invert
        assert old_slot[u] < old_slot[v]
        cp.add(pos[u] > pos[v])

    intervals = defaultdict(list)
    costs = []
    tiers = {}
    window_begin,window_end = args.window
    for v,birth in pos.items():
        end_times = []
        conditional = []
        fixed_reads = 0
        for t,lit in reads[v]:
            if lit is None:
                end_times.append(t)
                fixed_reads += 1
            else:
                read = cp.new_int_var(0,exit_slot,f'read_end{v}_{len(end_times)}')
                cp.add(read == t).only_enforce_if(lit)
                cp.add(read == 0).only_enforce_if(~lit)
                end_times.append(read)
                conditional.append(lit)
        if v in present:
            cp.add(sum(conditional) >= present[v])
        end_times.append(birth)
        old_tier = addr_cost(addresses[v]) if v in addresses else None
        if all(isinstance(x,int) for x in end_times):
            end = max(end_times)
            size = end-birth
            if size == 0:
                raise ValueError(f'unused value {v}')
        else:
            end = cp.new_int_var(1,exit_slot+len(absent_slots),f'end{v}')
            cp.add_max_equality(end,end_times)
            size = cp.new_int_var(0,exit_slot,f'duration{v}')
            cp.add(size == end-birth)
        allowed = range(1,8)
        if args.pin and v not in owners and v not in present:
            old_birth = old_slot.get(v,0)
            old_end = max(hint_end[v])
            if old_end < window_begin*stride or old_birth > window_end*stride:
                allowed = [old_tier]
        colors = {}
        for tier in allowed:
            flag = cp.new_bool_var(f'tier{v}_{tier}')
            colors[tier] = flag
            cp.add_hint(flag,tier == old_tier)
            intervals[tier].append(cp.new_optional_interval_var(birth,size,end,flag,f'live{v}_{tier}'))
            if fixed_reads:
                costs.append(tier*fixed_reads*flag)
            for lit in conditional:
                billed = cp.new_bool_var(f'bill{v}_{tier}_{lit.index}')
                cp.add_multiplication_equality(billed,[flag,lit])
                costs.append(tier*billed)
        cp.add(sum(colors.values()) == present.get(v,1))
        tiers[v] = colors
    for tier,items in intervals.items():
        cp.add_cumulative(items,[1]*len(items),2*tier-1)
    total = sum(costs)
    cp.add(total <= args.cap)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = args.seconds
    solver.parameters.num_search_workers = 1
    solver.parameters.random_seed = 479
    result = solver.solve(cp)
    print(solver.status_name(result), 'branches',solver.num_branches,
          'wall',solver.wall_time, flush=True)
    if result not in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return

    picked = {v:next(tier for tier,flag in colors.items() if solver.value(flag))
              for v,colors in tiers.items() if v not in present or solver.value(present[v])}
    pending = sorted((v for v in picked if v >= 32),key=lambda v:solver.value(pos[v]))
    def src(v,i):
        x = sources[v,i]
        return x if isinstance(x,int) else next(u for u,l in x.items() if solver.value(l))
    ids = {i:i for i in range(32)}
    ops = []
    ordered_tiers = [picked[i] for i in range(32)]
    for v in pending:
        code = kinds[v]
        operands = (ids[src(v,0)],) if code=="copy" else (ids[src(v,0)],ids[src(v,1)])
        ids[v] = 32+len(ops)
        ops.append(SSAOp(code,ids[v],operands))
        ordered_tiers.append(picked[v])
    final = canonicalize_ssa(SSAProgram(ops,tuple(ids[v] for v in program.outputs)))
    assert final.ops == ops
    nv,birth,end,counts,_,_ = extract_liveness_and_cliques(final)
    assign = color_tiers_fast(nv,birth,end,counts,ordered_tiers)
    text = emit_ir_from_ssa(final,assign)
    score = verify_and_score_ir(text)
    assert score == solver.value(total)
    Path(args.output).write_text(text)
    print('witness',score, 'stages',[(u,solver.value(pos[u])) for u in present if u in picked])


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('output')
    parser.add_argument('--reference',default=str(WORK/'control.ir'))
    parser.add_argument('--keep-second',type=int,nargs='*',default=[])
    parser.add_argument('--owners',type=int,nargs=2,default=(30,29))
    parser.add_argument('--move',type=int,nargs='*',default=[])
    parser.add_argument('--invert',type=int,nargs=2)
    parser.add_argument('--window',type=int,nargs=2,default=(90,127))
    parser.add_argument('--lead',type=int,default=10)
    parser.add_argument('--band',type=int,default=5)
    parser.add_argument('--seconds',type=float,default=40)
    parser.add_argument('--cap',type=int,default=664)
    parser.add_argument('--distinct',action='store_true')
    parser.add_argument('--pin',action='store_true')
    solve(parser.parse_args())
