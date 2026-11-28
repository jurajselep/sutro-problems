"""Select an interleaved path through legal prefix sets and color its live cliques."""
import argparse
from collections import defaultdict
import sys

from ortools.sat.python import cp_model
from panels import ROOT, WORK, alloc, base, bounds, deps, ops, panels, release, uses

sys.path.insert(0,str(next(ROOT.glob("attempts/attempt_0251*/work"))))
from storage_dual import install_bound

def solve(seam,lo,hi,cap,seconds,spine,tiers,advance,pin,before):
    assert bounds(seam)[0] <= lo < hi <= bounds(seam)[1]
    n,birth,end,reads,_,peak = alloc.extract_liveness_and_cliques(base)
    sides = {i:g for g,panel in enumerate(panels[seam:seam+2]) for i in panel}
    nbits = hi-lo
    def bits(ids):
        return sum(1<<(i-lo) for i in ids if lo<=i<hi)
    exclusions = []
    for v in range(n):
        if end[v] > hi or birth[v] > hi:
            continue
        last = [i for i in range(lo,hi) if v in ops[i].srcs]
        if last:
            exclusions.append((1<<v,bits(last)))
    def fixed_cut(cut):
        return sum(1<<v for v in range(n) if birth[v]<=cut<end[v])
    frozen = {fixed_cut(g) for g in range(len(ops)+1) if g<=lo or g>=hi}
    fixed = []
    for clique in sorted(frozen,key=int.bit_count,reverse=True):
        if not any(clique & known == clique for known in fixed):
            fixed.append(clique)
    entry = fixed_cut(lo)
    dependence = [bits(deps[i]) for i in range(lo,hi)]
    for a,b in before:
        assert lo <= a < hi and lo <= b < hi
        dependence[b-lo] |= bits([a])
    deadlines = defaultdict(list)
    for steps in uses.values():
        last = max(steps)
        if lo < last < hi:
            if last-advance+1 > lo:
                deadlines[last-advance+1].append(bits(steps))
    if spine:
        order = list(map(int,(WORK/f"{spine}.order").read_text().split()))
        m = [i for i in order[lo:hi] if ops[i].code=="mul"]
        for a,b in zip(m,m[1:]):
            dependence[b-lo] |= bits([a])
    side_prefix = [sides[i] for i in range(lo) if i in sides]
    initial = 0,side_prefix[-1] if side_prefix else -1,sum(a!=b for a,b in zip(side_prefix,side_prefix[1:])),False
    side_suffix = [sides[i] for i in range(hi,len(ops)) if i in sides]
    def update(last, turns, seq):
        for side in seq:
            turns = min(2,turns+int(last>=0 and last!=side))
            last = side
        return last,turns
    layer = [{initial}]
    arrows = []
    for p in range(lo,hi):
        following = defaultdict(list)
        for state in sorted(layer[-1]):
            used,last,turns,early = state
            for digit in range(nbits):
                bit = 1<<digit
                if (used & bit) or (dependence[digit] & ~used):
                    continue
                new = used | bit
                side = sides.get(lo+digit)
                nextlast,nextturns = update(last,turns,[] if side is None else [side])
                released = early or any(need & new == need for need in deadlines[p+1])
                if p+1==hi and (not released or update(nextlast,nextturns,side_suffix)[1]<2):
                    continue
                target = new,nextlast,nextturns,released
                following[state].append(target)
        arrows.append(following)
        layer.append(set(y for ys in following.values() for y in ys))
    for d in range(nbits-1,-1,-1):
        layer[d] = {st for st in layer[d] if any(y in layer[d+1] for y in arrows[d].get(st,[]))}
    print("PATH",seam,lo,hi,cap,"layer sizes",[len(s) for s in layer],flush=True)
    if not layer[0]:
        print("INFEASIBLE no eligible orders",flush=True)
        return

    def local_clique(used):
        clique = entry
        for digit in range(nbits):
            if used>>digit&1:
                clique |= 1<<ops[lo+digit].dest
        for val,users in exclusions:
            if users & used == users:
                clique &= ~val
        return clique

    if tiers == 0:
        width = max(peak, max(local_clique(st[0]).bit_count() for row in layer for st in row))
        tiers = (width+2)//2
        print("FULL_TIERS",tiers,"max live bound",width,flush=True)

    model = cp_model.CpModel()
    vx = {v:[model.new_bool_var(f"x{v}_{t}") for t in range(1,tiers+1)] for v in range(n)}
    for row in vx.values():
        model.add_exactly_one(row)
    cost = sum((t+1)*w*vx[v][t] for v,w in enumerate(reads) for t in range(tiers))
    model.add(cost<=cap)
    if not install_bound(model,vx,reads,fixed,tiers,cap):
        print("INFEASIBLE fixed cuts",flush=True)
        return

    active = defaultdict(list)
    selectors = [{st:model.new_bool_var(f"s{d}_{i}") for i,st in enumerate(sorted(states))}
                 for d,states in enumerate(layer)]
    for d, row in enumerate(selectors):
        model.add_exactly_one(row.values())
        if 0<d<nbits:
            for st,var in row.items():
                active[local_clique(st[0])].append(var)
        if d<nbits:
            for st,var in row.items():
                model.add_bool_or([var.Not(),*(selectors[d+1][y] for y in arrows[d][st] if y in selectors[d+1])])
    if pin:
        order = list(map(int,(WORK/f"{pin}.order").read_text().split()))
        mask = 0
        for d,i in enumerate(order[lo:hi],1):
            assert lo <= i < hi
            mask |= 1<<(i-lo)
            model.add_bool_or([var for st,var in selectors[d].items() if st[0]==mask])
        _, known = alloc.parse_ir_to_ssa((WORK.parent/"candidate"/"best_4x4.ir").read_text())
        for idx,v in enumerate([*range(32),*(ops[i].dest for i in order)]):
            actual = alloc.addr_cost(known[idx])
            for t,b in enumerate(vx[v],1):
                model.add_hint(b,int(t==actual))
    for clique in fixed+sorted(active):
        if clique in active and clique not in fixed and any(clique & f == clique for f in fixed):
            continue
        ids = [v for v in range(n) if clique>>v&1]
        enable = None
        if clique not in fixed:
            enable = model.new_bool_var(f"enable{clique}")
            model.add_max_equality(enable,active[clique])
        for t in range(tiers):
            limit = 2*t+1
            if len(ids)>limit:
                row = model.add(sum(vx[v][t] for v in ids)<=limit)
                if enable is not None:
                    row.only_enforce_if(enable)
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.random_seed = 279
    solver.parameters.max_time_in_seconds = seconds
    status = solver.solve(model)
    print("STATUS",solver.status_name(status),"branches",solver.num_branches,flush=True)
    if status not in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return
    masks = [next(st[0] for st,var in row.items() if solver.value(var)) for row in selectors]
    order = [*range(lo),*(lo+(a^b).bit_length()-1 for a,b in zip(masks,masks[1:])),*range(hi,len(ops))]
    assert max(old-new for _,old,new in release(order)) >= advance
    pg = alloc.canonicalize_ssa(alloc.SSAProgram([ops[i] for i in order],base.outputs))
    assigned = [next(t+1 for t,bit in enumerate(vx[v]) if solver.value(bit))
                for v in [*range(32),*(ops[i].dest for i in order)]]
    n,b,e,r,*_ = alloc.extract_liveness_and_cliques(pg)
    ir = alloc.emit_ir_from_ssa(pg,alloc.color_tiers_fast(n,b,e,r,assigned))
    score = alloc.verify_and_score_ir(ir)
    assert score == solver.value(cost) <= cap
    label = f"path-{seam}-{cap}"
    (WORK/f"{label}.ir").write_text(ir)
    (WORK/f"{label}.order").write_text(" ".join(map(str,order))+"\n")
    print("BEST",score,seam,release(order),flush=True)

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("seam",type=int)
    ap.add_argument("--window",type=int,nargs=2)
    ap.add_argument("--cap",type=int,default=665)
    ap.add_argument("--seconds",type=float,default=35)
    ap.add_argument("--spine")
    ap.add_argument("--pin")
    ap.add_argument("--before",type=int,nargs=2,action="append",default=[])
    ap.add_argument("--advance",type=int,default=1)
    ap.add_argument("--tiers",type=int,default=7)
    args=ap.parse_args()
    solve(args.seam,*(args.window or bounds(args.seam)),args.cap,args.seconds,args.spine,args.tiers,args.advance,args.pin,args.before)
