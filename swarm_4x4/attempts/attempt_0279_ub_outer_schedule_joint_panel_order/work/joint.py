"""Joint full-trace coloring and legal scheduling at a single boundary."""
import argparse
import sys
from collections import defaultdict
from ortools.sat.python import cp_model
from panels import ROOT, WORK, alloc, base, bounds, deps, ops, panels, release, uses

def run(seam, cap, seconds, priced, inner, anchor, keep_products):
    outer = bounds(seam)
    lo, hi = inner or outer
    assert outer[0] <= lo < hi <= outer[1]
    model = cp_model.CpModel()
    slots = list(range(len(ops)))
    slots[lo:hi] = [model.new_int_var(lo, hi-1, f"op{i}") for i in range(lo,hi)]
    model.add_all_different(slots[lo:hi])
    for i in range(lo,hi):
        for d in deps[i]:
            if d >= lo:
                model.add(slots[d] < slots[i])

    crosses = []
    for left, right in (panels[seam:seam+2], panels[seam:seam+2][::-1]):
        first = model.new_int_var(outer[0],outer[1]-1,f"first{left[0]}")
        last = model.new_int_var(outer[0],outer[1]-1,f"last{left[0]}")
        model.add_min_equality(first,[slots[i] for i in left])
        model.add_max_equality(last,[slots[i] for i in left])
        for i in right:
            b = model.new_bool_var(f"cross{i}")
            model.add(first < slots[i]).only_enforce_if(b)
            model.add(slots[i] < last).only_enforce_if(b)
            crosses.append(b)
    model.add_bool_or(crosses)

    earlier = []
    for tag, steps in uses.items():
        if not lo <= max(steps) < hi:
            continue
        b = model.new_bool_var(f"earlier{tag}")
        for i in steps:
            if i >= lo:
                model.add(slots[i] < max(steps)).only_enforce_if(b)
        earlier.append(b)
    model.add_bool_or(earlier)

    if anchor:
        saved = tuple(map(int,(WORK/f"{anchor}.order").read_text().split()))
        for pos,i in enumerate(saved[lo:hi],lo):
            assert lo <= i < hi
            model.add_hint(slots[i],pos)
        if keep_products:
            products = [i for i in saved[lo:hi] if ops[i].code == "mul"]
            for a,b in zip(products,products[1:]):
                model.add(slots[a] < slots[b])
    _, addr = alloc.parse_ir_to_ssa((WORK/"control.ir").read_text())
    n, births, ends, reads, _, _ = alloc.extract_liveness_and_cliques(base)
    by_value = defaultdict(set)
    for i, op in enumerate(ops):
        for v in op.srcs:
            by_value[v].add(i)
    variables = {}
    intervals = [[] for _ in range(7)]
    for v in range(n):
        birth, end = births[v], ends[v]
        start = birth
        finish = end
        if lo < birth <= hi:
            start = slots[birth-1] + 1
        if lo < end <= hi:
            finish = model.new_int_var(lo+1,hi,f"end{v}")
            model.add_max_equality(finish,[slots[i]+1 for i in by_value[v] if i >= lo])
        spans = end-birth
        if lo < birth <= hi or lo < end <= hi:
            spans = model.new_int_var(1,len(ops)+1,f"span{v}")
            model.add(spans == finish-start)
        variables[v] = [model.new_bool_var(f"x{v}_{t}") for t in range(1,8)]
        model.add_exactly_one(variables[v])
        for t,b in enumerate(variables[v]):
            intervals[t].append(model.new_optional_interval_var(start,spans,finish,b,f"i{v}_{t}"))
            model.add_hint(b, int(alloc.addr_cost(addr[v])==t+1))

    for t, group in enumerate(intervals):
        model.add_cumulative(group,[1]*len(group),2*t+1)
    cost = sum(reads[v]*(t+1)*b for v,row in variables.items() for t,b in enumerate(row))
    model.add(cost <= cap)
    if priced:
        sys.path.insert(0,str(next(ROOT.glob("attempts/attempt_0251*/work"))))
        from storage_dual import install_bound
        masks = {sum(1<<v for v in range(n) if births[v] <= cut < ends[v])
                 for cut in range(len(ops)+1) if cut <= lo or cut >= hi}
        cliques = []
        for mask in sorted(masks,key=int.bit_count,reverse=True):
            if not any(mask & big == mask for big in cliques):
                cliques.append(mask)
        print("PRICE",seam,(lo,hi),cap,len(cliques),flush=True)
        if not install_bound(model,variables,reads,cliques,7,cap):
            print("JOINT",seam,(lo,hi),cap,"INFEASIBLE_BY_DUAL",0,flush=True)
            return
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.random_seed = 279
    solver.parameters.max_time_in_seconds = seconds
    result = solver.solve(model)
    print("JOINT",seam,(lo,hi),cap,solver.status_name(result),solver.num_branches,flush=True)
    if result not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return
    order = sorted(range(len(ops)), key=lambda i: solver.value(slots[i]))
    assert release(order)
    assert all(order.index(d) < order.index(i) for i in order for d in deps[i])
    pg = alloc.canonicalize_ssa(alloc.SSAProgram([ops[i] for i in order],base.outputs))
    chosen = [next(t+1 for t,b in enumerate(variables[v]) if solver.value(b))
              for v in [*range(32),*(ops[i].dest for i in order)]]
    n,b,e,r,*_ = alloc.extract_liveness_and_cliques(pg)
    ir = alloc.emit_ir_from_ssa(pg,alloc.color_tiers_fast(n,b,e,r,chosen))
    score = alloc.verify_and_score_ir(ir)
    assert score == solver.value(cost) <= cap
    label = f"joint-{seam}-{cap}"
    (WORK/f"{label}.ir").write_text(ir)
    (WORK/f"{label}.order").write_text(" ".join(map(str,order))+"\n")
    print("BEST",score,seam,release(order),flush=True)

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("seams",type=int,nargs="+")
    ap.add_argument("--cap",type=int,default=665)
    ap.add_argument("--inner",nargs=2,type=int)
    ap.add_argument("--anchor")
    ap.add_argument("--keep-products",action="store_true")
    ap.add_argument("--priced",action="store_true")
    ap.add_argument("--seconds",type=float,default=30)
    args = ap.parse_args()
    for seam in args.seams:
        run(seam,args.cap,args.seconds,args.priced,args.inner,args.anchor,args.keep_products)
