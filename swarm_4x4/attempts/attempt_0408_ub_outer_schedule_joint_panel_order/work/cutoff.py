"""Joint cutoff for a single seam via optional live intervals in CP-SAT."""
import argparse
from pathlib import Path
from types import SimpleNamespace
import sys

from ortools.sat.python import cp_model

from panel import ROOT, WORK, alloc, base, identity, ops, parents, products, release, score, uses

sys.path.insert(0, str(next(ROOT.glob("attempts/attempt_0316*/work"))))
from mandatory_graph import cliques, windows_graph
from pricing import indexed_bits, price

def solve(args):
    lo, hi = args.lo, args.hi
    n, birth, end, reads, _, peak = alloc.extract_liveness_and_cliques(base)
    trace = SimpleNamespace(n=n, birth=birth, end=end, reads=reads, pg=base, m=len(ops))
    bound = max(peak, sum(b<=lo<e for b,e in zip(birth,end)) + hi-lo)
    tiers = (bound+2)//2
    caps = [2*t-1 for t in range(1,tiers+1)]
    extras = [tuple(map(int,s.split(":"))) for s in args.before]
    if args.skeleton:
        supplied = map(int, args.skeleton.read_text().split())
        skeleton = [i for i in supplied if i in products and lo <= i < hi]
        assert sorted(skeleton) == [i for i in products if lo <= i < hi]
        extras.extend(zip(skeleton, skeleton[1:]))
    graph = windows_graph(trace, lo, hi, extras)
    if graph is None:
        print("CYCLIC")
        return
    mandatory = {c: caps for c in cliques(graph)}
    floor, surplus, prices = price(reads, mandatory)
    budget = args.cap*1024-floor
    print("PRICE", floor/1024, "cliques", len(mandatory), "tiers", tiers, flush=True)
    if budget < 0:
        print("DUAL_INFEASIBLE")
        return

    model = cp_model.CpModel()
    pos = {i: model.new_int_var(lo, hi-1, f"op{i}") for i in range(lo,hi)}
    model.add_all_different(pos.values())
    for i in pos:
        for d in parents[i]:
            if d in pos:
                model.add(pos[d]<pos[i])
    for a,b in extras:
        model.add(pos[a]<pos[b])

    # Verify mixing between the two edge columns at the chosen inner seam.
    p0,p1 = map(int,args.panels.split(":"))
    left = list(products)[4*p0:4*p0+4]
    right = list(products)[4*p1:4*p1+4]
    positions = {i: pos.get(i,i) for i in identity}
    if not args.calibrate:
        min_end = []
        max_end = []
        for group in (left,right):
            pl = [positions[i] for i in group]
            lb = model.new_int_var(0,len(ops)-1,"first")
            ub = model.new_int_var(0,len(ops)-1,"last")
            model.add_min_equality(lb,pl)
            model.add_max_equality(ub,pl)
            min_end.append(lb)
            max_end.append(ub)
        model.add(min_end[0]<max_end[1])
        model.add(min_end[1]<max_end[0])
        flags = []
        for tag, ins in uses.items():
            if sum(i in products for i in ins) != 4 or max(ins) not in pos:
                continue
            if args.target and "".join(map(str,tag)) not in args.target:
                continue
            flag = model.new_bool_var("earlier")
            for i in ins:
                model.add(positions[i] <= max(ins)-args.advance).only_enforce_if(flag)
            flags.append(flag)
        if args.all_targets:
            for flag in flags:
                model.add(flag == 1)
        else:
            model.add_bool_or(flags)

    x = []
    objective = []
    for v in range(n):
        row = {t: model.new_bool_var(f"v{v}t{t}") for t in range(tiers) if surplus[v][t] <= budget}
        model.add_exactly_one(row.values())
        objective.extend(reads[v]*(t+1)*b for t,b in row.items())
        x.append(row)
    model.add(sum(objective) <= args.cap)
    for c in mandatory:
        ids = list(indexed_bits(c))
        for t, cap in enumerate(caps):
            cells = [x[v][t] for v in ids if t in x[v]]
            if len(cells) > cap:
                model.add(sum(cells) <= cap)
    for c,t,cap,p in prices:
        if budget < p*cap:
            model.add(sum(x[v][t-1] for v in indexed_bits(c) if t-1 in x[v]) >= cap-budget//p)

    # Positions are zero-based. A value written in operation i first occupies
    # a cell at cut i+1. Its last read at j occupies the cut before operation j.
    readers = [[] for _ in range(n)]
    for i, op in enumerate(ops):
        for v in set(op.srcs):
            readers[v].append(i+1)
    for v in base.outputs:
        readers[v].append(len(ops)+1)
    intervals = [[] for _ in caps]
    for v in range(n):
        b,e = birth[v],end[v]
        if e <= b:
            continue
        start = pos[b-1]+1 if b-1 in pos else b
        if e-1 in pos:
            finish = model.new_int_var(lo+1,hi,f"end{v}")
            model.add_max_equality(finish,[pos[r-1]+1 if r-1 in pos else r for r in readers[v]])
        else:
            finish = e
        size = finish-start
        if (b-1 in pos or e-1 in pos):
            size = model.new_int_var(1,len(ops)+1,f"span{v}")
            model.add(size == finish-start)
        for t, flag in x[v].items():
            interval = model.new_optional_interval_var(start,size,finish,flag,f"live{v}t{t}")
            intervals[t].append(interval)
    for t, cap in enumerate(caps):
        if len(intervals[t]) > cap:
            model.add_cumulative(intervals[t], [1]*len(intervals[t]), cap)

    _, incumbent = alloc.parse_ir_to_ssa((WORK/"control.ir").read_text())
    for i,v in pos.items():
        model.add_hint(v,i)
        if args.calibrate:
            model.add(v == i)
    for v, row in enumerate(x):
        for t, flag in row.items():
            model.add_hint(flag, int(t+1==alloc.addr_cost(incumbent[v])))
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 2
    solver.parameters.random_seed = 408
    solver.parameters.max_time_in_seconds = args.seconds
    result = solver.solve(model)
    print("CP", solver.status_name(result), "branches", solver.num_branches, "wall", solver.wall_time, flush=True)
    if result == cp_model.MODEL_INVALID:
        print(model.validate())
    if result in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        order = identity[:lo] + tuple(sorted(pos,key=lambda i:solver.value(pos[i]))) + identity[hi:]
        actual, exact, ir = score(order, 20)
        assert ir and actual <= args.cap
        assert args.calibrate or release(order)
        print("REPLAY", actual, exact, release(order), order[lo:hi], flush=True)
        (WORK/f"{args.name}.ir").write_text(ir)
        (WORK/f"{args.name}.order").write_text(" ".join(map(str,order))+"\n")

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("name")
    ap.add_argument("lo",type=int)
    ap.add_argument("hi",type=int)
    ap.add_argument("panels")
    ap.add_argument("cap",type=int)
    ap.add_argument("--before",nargs="*",default=[])
    ap.add_argument("--target",nargs="*",default=[])
    ap.add_argument("--advance",type=int,default=1)
    ap.add_argument("--seconds",type=int,default=30)
    ap.add_argument("--calibrate",action="store_true")
    ap.add_argument("--all-targets",action="store_true")
    ap.add_argument("--skeleton",type=Path)
    solve(ap.parse_args())
