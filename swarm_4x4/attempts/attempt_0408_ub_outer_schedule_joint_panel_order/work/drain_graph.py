"""Test a simultaneous two-input release on a fixed-stripe frontier graph."""
import argparse
from collections import defaultdict
from pathlib import Path
from types import SimpleNamespace
import sys

from ortools.sat.python import cp_model
from panel import ROOT, WORK, alloc, base, identity, products, release, score, uses

sys.path.insert(0,str(next(ROOT.glob("attempts/attempt_0382*/work"))))
from graph_path import Window, bits, maximize_cliques, tier_master

def graph(win, order, targets, advance, max_states):
    left,right = win.left,win.right
    skeleton = [i-left for i in order if i in products and left<=i<right]
    previous = dict(zip(skeleton[1:],skeleton))
    deadlines = {}
    for term in targets:
        last = max(uses[term])-advance
        for i in uses[term]:
            if left<=i<right:
                deadlines[i-left] = min(last,deadlines.get(i-left,right))
            elif i>last:
                return []
    layers = [{(0,win.initial): []}]
    for depth in range(right-left):
        nxt = defaultdict(list)
        for idx,(done,live) in enumerate(layers[-1]):
            for i,d2,l2 in win.neighbors(done,live):
                if i in previous and not (done >> previous[i] & 1):
                    continue
                if any(left+depth>=latest and not (d2>>j&1) for j,latest in deadlines.items()):
                    continue
                nxt[d2,l2].append(idx)
        layers.append(dict(nxt))
        if sum(map(len,layers)) > max_states:
            raise OverflowError("frontier state limit")
    if not layers[-1]:
        return []
    good = set(range(len(layers[-1])))
    for level in reversed(range(1,len(layers))):
        layers[level] = {k:v for idx,(k,v) in enumerate(layers[level].items()) if idx in good}
        good = {i for ids in layers[level].values() for i in ids}
        remap = {old:new for new,old in enumerate(sorted(good))}
        layers[level] = {k:[remap[i] for i in v] for k,v in layers[level].items()}
    return layers

def solve(args):
    order = tuple(map(int,args.skeleton.read_text().split()))
    win = Window(base,args.lo,args.hi)
    targets = [(word[0],int(word[1]),int(word[2])) for word in args.target]
    try:
        layers = graph(win,order,targets,args.advance,args.states)
    except OverflowError as error:
        print(error)
        return
    if not layers:
        print("EMPTY")
        return
    counts = [1]
    for layer in layers[1:]:
        counts = [sum(counts[i] for i in ps) for ps in layer.values()]
    print("PATHS",sum(counts),flush=True)
    n,birth,end,reads,_,_ = alloc.extract_liveness_and_cliques(base)
    assert min(reads)>0
    for layer in layers:
        for done, live in layer:
            direct = sum(1<<v for v in range(n)
                         if (birth[v]<=win.left or (birth[v]<=win.right and done>>(birth[v]-win.left-1)&1))
                         and (end[v]>win.right or win.uses[v] & (win.full^done)))
            assert direct==live
    size = max(row.bit_count() for row in [*win.outside, *(l for layer in layers for _,l in layer)])
    opts = SimpleNamespace(cap=args.cap,tiers=(size+2)//2,dual=True)
    print("GRAPH",sum(map(len,layers)),"WIDTH",size,"TIERS",opts.tiers,flush=True)
    model,x,fixed = tier_master(win,opts,layers)
    if model is None:
        return
    projected = [sum(1<<v for v,row in enumerate(x) if row[t].proto.domain[1])
                 for t in range(opts.tiers)]
    static = [maximize_cliques(row & mask for row in fixed) for mask in projected]
    active = [[model.new_constant(1)]]
    for depth,layer in enumerate(layers[1:],1):
        flags = [model.new_bool_var(f"path{depth}_{i}") for i in range(len(layer))]
        model.add_exactly_one(flags)
        for flag, ((done,live),preds) in zip(flags,layer.items()):
            model.add_bool_or([flag.negated(), *(active[-1][i] for i in preds)])
            witness = sum(1<<(i-args.lo) for i in order[args.lo:args.lo+depth])
            model.add_hint(flag,int(done==witness))
            for t,mask in enumerate(projected):
                row = live & mask
                capacity = 2*t+1
                if row.bit_count()>capacity and not any(row&hold==row for hold in static[t]):
                    model.add(sum(x[v][t] for v in bits(row)) <= capacity).only_enforce_if(flag)
        active.append(flags)
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 2
    solver.parameters.random_seed = 408
    solver.parameters.max_time_in_seconds = args.seconds
    status = solver.solve(model)
    print("SOLVE",solver.status_name(status),solver.wall_time,solver.num_branches,flush=True)
    if status not in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return
    done = 0
    local = []
    for layer, flags in zip(layers[1:],active[1:]):
        nxt = next(d for (d,_),flag in zip(layer,flags) if solver.value(flag))
        assert (nxt ^ done).bit_count() == 1
        local.append(args.lo+(nxt^done).bit_length()-1)
        done = nxt
    completion = identity[:args.lo] + tuple(local) + identity[args.hi:]
    actual,exact,ir = score(completion,20)
    assert ir and actual<=args.cap
    assert all(any(t==target and b-a>=args.advance for t,b,a in release(completion)) for target in targets)
    (WORK/f"{args.name}.ir").write_text(ir)
    (WORK/f"{args.name}.order").write_text(" ".join(map(str,completion))+"\n")
    print("REPLAY", actual, exact, release(completion),local)

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("name")
    ap.add_argument("lo",type=int)
    ap.add_argument("hi",type=int)
    ap.add_argument("cap",type=int)
    ap.add_argument("--advance",type=int,default=2)
    ap.add_argument("--target",nargs="+",default=["A13","A23"])
    ap.add_argument("--skeleton",type=Path,default=WORK/"tail.order")
    ap.add_argument("--seconds",type=int,default=40)
    ap.add_argument("--states",type=int,default=5000)
    solve(ap.parse_args())
