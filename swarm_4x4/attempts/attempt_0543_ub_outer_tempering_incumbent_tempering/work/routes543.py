"""Exact discrete landing plans for adjoint inputs, with compressed liveness rows."""
from collections import defaultdict
from itertools import product
from pathlib import Path
import argparse
import random

from adjoint543 import (
    WORK, SSAOp, SSAProgram, adjoint_leaves, canonicalize_ssa,
    copy_signature, emit_ir_from_ssa, normalize, parse_ir_to_ssa, verify_and_score_ir,
)
from exact_alloc import addr_cost, color_tiers_fast, extract_liveness_and_cliques
from ortools.sat.python import cp_model


def plan_key(parents, edges):
    def tree(node):
        return tuple(sorted([("copy",tree(i)) for i,p in enumerate(parents,1) if p == node]
                            + [("reader", j) for j,p in enumerate(edges) if p == node]))
    return tree(0)


def options(reads, old_times, old_parents, old_routes, span, count):
    old_key = plan_key(old_parents,old_routes)
    old = old_times,old_parents,old_routes
    yield old, False
    seen = {old}
    arithmetic_slots = {t-1 for t in reads}
    nearby_old = {t for old in old_times for t in range(max(1,old-span*8),old+span*8+1)
                  if t%8 in (5,6)}
    slots = sorted(nearby_old | {slot-8*j for slot in arithmetic_slots
                                 for j in range(span+1) if slot-8*j > 0})
    for num in range(count+1):
        for parents in product(*(range(i) for i in range(1,num+1))):
            for routes in product(range(num+1),repeat=4):
                if set(routes+parents) != set(range(num+1)):
                    continue
                latest = [None]*(num+1)
                for idx in range(num,0,-1):
                    latest[idx] = min([r for r,v in zip(reads,routes) if v == idx] +
                                      [latest[j] for j,p in enumerate(parents,1) if p == idx])
                domains = [tuple(t for t in slots if t < e and
                                 (e-t <= 8*span+3 or t in old_times)) for e in latest[1:]]
                for times in product(*domains):
                    if tuple(sorted(set(times))) != times:
                        continue
                    opt = times,parents,routes
                    if opt in seen:
                        continue
                    seen.add(opt)
                    yield opt, plan_key(parents,routes) != old_key


def solve(args):
    control,_ = parse_ir_to_ssa((WORK/"incumbent.ir").read_text())
    template, physical = parse_ir_to_ssa(args.reference.read_text())
    leaves = adjoint_leaves(control)
    _, _, owners, _ = normalize(template, leaves)
    selected = set(args.owners)
    positions = dict.fromkeys(range(32),0)
    fixed = {}
    staged = defaultdict(list)
    reader_edges = defaultdict(list)
    closes = defaultdict(list)
    gap = 0
    ordinal = 0
    for op in template.ops:
        if op.code == "copy":
            ordinal += 1
            assert ordinal < 5
            t = 8*gap+ordinal
        else:
            gap += 1
            ordinal = 0
            t = 8*gap
        positions[op.dest] = t
        for i,v in enumerate(op.srcs):
            if op.code == "mul" and owners[v] in selected:
                reader_edges[owners[v]].append((op.dest,i,v))
            elif op.code != "copy" or owners[op.dest] not in selected:
                closes[v].append(t)
        if op.code == "copy" and owners[op.dest] in selected:
            staged[owners[op.dest]].append(op)
        else:
            fixed[op.dest] = op
    for v in template.outputs:
        closes[v].append(8*(gap+1))

    m = cp_model.CpModel()
    weighted = []
    by_tier = defaultdict(list)
    fixed_tiers = {}
    changing = []
    decision = {}
    landing = defaultdict(list)
    hints = {}
    all_options = {}

    def resource(name, b, e, n, allowed, present, initial):
        flags = {tier:m.new_bool_var(f"{name}@{tier}") for tier in allowed}
        m.add(sum(flags.values()) == present)
        for tier,flag in flags.items():
            by_tier[tier].append((b,e,flag))
            weighted.append(n*tier*flag)
            hints[flag] = tier == initial
        return flags

    busy = {positions[v] for v in fixed}
    spans = []
    for u in selected:
        old = staged[u]
        ids = {u:0} | {op.dest:i for i,op in enumerate(old,1)}
        times = tuple(positions[op.dest] for op in old)
        parents = tuple(ids[op.srcs[0]] for op in old)
        readers = tuple(positions[d] for d,_,_ in reader_edges[u])
        paths = tuple(ids[v] for _,_,v in reader_edges[u])
        assert len(readers) == 4
        spans.append((min(readers+times),max(readers)))
        possibilities = []
        for (births, incoming, routing), changed in options(
                readers,times,parents,paths,args.span,args.copies):
            if any(t in busy for t in births):
                continue
            bs = (0,*births)
            ends = [[t for t,v in zip(readers,routing) if v == i] +
                    [t for t,v in zip(births,incoming) if v == i] for i in range(len(bs))]
            keys = tuple((b,max(e),len(e)) for b,e in zip(bs,ends))
            possibilities.append((births,incoming,routing,keys,changed))
        all_options[u] = possibilities
        print("owner",u,"plans",len(possibilities),flush=True)

    window_a = min(x for x,_ in spans)-8*args.span
    window_b = max(y for _,y in spans)
    for v,seq in closes.items():
        birth,end = positions[v],max(seq)
        anchor = addr_cost(physical[v])
        if end < window_a or birth > window_b:
            allowed = (anchor,)
        else:
            allowed = range(max(1,anchor-args.radius),min(7,anchor+args.radius)+1)
        fixed_tiers[v] = resource(str(v),birth,end,len(seq),allowed,1,anchor)

    if args.pinned_scan:
        assert args.radius == 0 and len(selected) == 2
        combinations = []
        pin = {v:addr_cost(physical[v]) for v in closes}
        if args.retier:
            value, tier = args.retier
            assert value in pin and 1 <= tier <= 7
            pin[value] = tier
        base_cost = sum(len(seq)*pin[v] for v,seq in closes.items())
        end_time = 8*(gap+1)
        residual = [[2*t-1]*end_time for t in range(8)]
        for v,seq in closes.items():
            tier = pin[v]
            for t in range(positions[v],max(seq)):
                residual[tier][t] -= 1
        if any(min(capacity) < 0 for capacity in residual[1:]):
            print("INFEASIBLE pinned arithmetic residency",flush=True)
            return
        limit = args.cap-base_cost
        for u,plans in all_options.items():
            choices = []
            for plan in plans:
                slots,_,_,keys,changed = plan
                tiers = [tuple(t for t in range(1,8) if min(residual[t][b:e]) >= 1)
                         for b,e,n in keys]
                for assigned in product(*tiers):
                    cost = sum(t*n for t,(_,_,n) in zip(assigned,keys))
                    if cost > limit-4:
                        continue
                    loads = [[0]*end_time for _ in range(8)]
                    valid = True
                    for tier,(b,e,_) in zip(assigned,keys):
                        for t in range(b,e):
                            loads[tier][t] += 1
                            if loads[tier][t] > residual[tier][t]:
                                valid = False
                                break
                        if not valid:
                            break
                    if valid:
                        choices.append((cost,plan,assigned))
            print("independent plans",u,len(choices),
                  "minimum",min((x[0] for x in choices),default=None),flush=True)
            combinations.append(sorted(choices,key=lambda x:x[0]))
        left,right = combinations
        if not left or not right:
            print("INFEASIBLE pinned enumeration",flush=True)
            return
        checked = 0
        for cost_a, plan_a, tier_a in left:
            if cost_a+right[0][0] > limit:
                break
            for cost_b, plan_b, tier_b in right:
                if cost_a+cost_b > limit:
                    break
                if set(plan_a[0]) & set(plan_b[0]) or not (plan_a[-1] or plan_b[-1]):
                    continue
                checked += 1
                resources = (*zip(tier_a,plan_a[3]),*zip(tier_b,plan_b[3]))
                valid = all(sum(tier == s and b <= birth < e for s,(b,e,_) in resources)
                            <= residual[tier][birth] for tier in range(1,8)
                            for birth in range(end_time))
                if valid:
                    print("FEASIBLE pinned enumeration",checked,base_cost+cost_a+cost_b,
                          plan_a,plan_b,flush=True)
                    return
        print("INFEASIBLE pinned enumeration",checked,flush=True)
        return

    for u,plans in all_options.items():
        captures = defaultdict(list)
        assignments = []
        for i,(slots,parents,paths,keys,changed) in enumerate(plans):
            use = m.new_bool_var(f"plan{u}.{i}")
            hints[use] = i == 0
            assignments.append(use)
            if changed:
                changing.append(use)
            for key in keys:
                captures[key].append(use)
            for t in slots:
                landing[t].append(use)
        m.add_exactly_one(assignments)
        old_ids = [u]+[op.dest for op in staged[u]]
        initial = dict(zip(plans[0][3],(addr_cost(physical[v]) for v in old_ids)))
        tiers = {}
        for (b,e,n),uses in captures.items():
            tiers[b,e,n] = resource(f"{u}/{b}/{e}/{n}",b,e,n,range(1,8),
                                     sum(uses),initial.get((b,e,n)))
        decision[u] = assignments,tiers
    for flags in landing.values():
        m.add(sum(flags) <= 1)
    m.add_bool_or(changing)

    # For half-open lifetimes, tier overload can first occur only at a birth.
    for tier,values in by_tier.items():
        for b in sorted({b for b,_,_ in values}):
            group = [v for a,e,v in values if a <= b < e]
            if len(group) > 2*tier-1:
                m.add(sum(group) <= 2*tier-1)
    total = sum(weighted)
    m.add(total <= args.cap)
    for flag,hint in hints.items():
        m.add_hint(flag,hint)
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 1
    solver.parameters.random_seed = args.seed
    solver.parameters.max_time_in_seconds = args.seconds
    result = solver.solve(m)
    print(solver.status_name(result),"branches",solver.num_branches,"seconds",solver.wall_time,flush=True)
    if result not in (cp_model.FEASIBLE,cp_model.OPTIMAL):
        return
    used = {v:next(t for t,f in tiers.items() if solver.value(f)) for v,tiers in fixed_tiers.items()}
    edges = {}
    for u,(flags,tiers) in decision.items():
        j = next(j for j,flag in enumerate(flags) if solver.value(flag))
        times, parents, routes, keys, _ = all_options[u][j]
        print("plan",u,times,parents,routes,flush=True)
        values = (u,*(1000+10*u+i for i in range(len(times))))
        for i,(t,p) in enumerate(zip(times,parents),1):
            v = values[i]
            positions[v] = t
            fixed[v] = SSAOp("copy",v,(values[p],))
        for (d,i,_),p in zip(reader_edges[u],routes):
            edges[d,i] = values[p]
        for v,key in zip(values,keys):
            used[v] = next(t for t,f in tiers[key].items() if solver.value(f))
    ops = [SSAOp(o.code,o.dest,tuple(edges.get((o.dest,i),v) for i,v in enumerate(o.srcs)))
           for o in sorted(fixed.values(),key=lambda o:positions[o.dest])]
    final = canonicalize_ssa(SSAProgram(ops,template.outputs))
    assert len(final.ops) == len(ops)
    assert copy_signature(final) != copy_signature(template)
    n,b,e,w,_,_ = extract_liveness_and_cliques(final)
    assignment = color_tiers_fast(n,b,e,w,[used[v] for v in range(32)]+[used[o.dest] for o in ops])
    ir = emit_ir_from_ssa(final,assignment)
    score = verify_and_score_ir(ir)
    assert score == solver.value(total)
    args.output.write_text(ir)
    print("witness",score,flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("reference",type=Path)
    parser.add_argument("output",type=Path)
    parser.add_argument("--owners",type=int,nargs="+",required=True)
    parser.add_argument("--pinned-scan",action="store_true")
    parser.add_argument("--retier",type=int,nargs=2)
    parser.add_argument("--span",type=int,default=2)
    parser.add_argument("--radius",type=int,default=1)
    parser.add_argument("--copies",type=int,default=2)
    parser.add_argument("--cap",type=int,default=665)
    parser.add_argument("--seconds",type=float,default=15)
    parser.add_argument("--seed",type=int,default=543)
    solve(parser.parse_args())
