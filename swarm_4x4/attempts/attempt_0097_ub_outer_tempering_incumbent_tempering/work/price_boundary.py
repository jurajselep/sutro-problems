"""Exact cutoff checks for fixed-route schedules, with rational LP certificates."""
import argparse
from collections import Counter
from itertools import chain
from pathlib import Path

from exact_alloc import (
    Bounds, LinearConstraint, SSAProgram, TIER_CAPS_8, addr_cost,
    color_tiers_fast, coo_matrix, decompile_semantics, emit_ir_from_ssa,
    extract_liveness_and_cliques, linprog, milp, np, parse_ir_to_ssa,
    verify_and_score_ir, vstack, canonicalize_ssa,
)

SCALE = 4096
TARGET = 664


def price(prog, check_integer=True, capture=None):
    nv, birth, end, reads, cliques, _ = extract_liveness_and_cliques(prog)
    weights = (np.asarray(reads)[:, None] * np.arange(1, 9)).ravel()
    eq = coo_matrix((np.ones(nv*8), (np.repeat(np.arange(nv), 8), np.arange(nv*8))),
                    shape=(nv, nv*8)).tocsc()
    columns = []
    bounds = []
    row_keys = []
    for clique in cliques:
        base = 8*np.asarray(clique)
        for tier, cap in enumerate(TIER_CAPS_8):
            if len(clique) > cap:
                columns.append(base+tier)
                bounds.append(cap)
                row_keys.append((clique,tier,cap))
    rows = np.repeat(np.arange(len(columns)), list(map(len, columns)))
    columns = np.concatenate(columns)
    ub = coo_matrix((np.ones(len(rows)), (rows, columns)), shape=(len(bounds), nv*8))
    res = linprog(weights, A_ub=ub.tocsc(), b_ub=bounds, A_eq=eq, b_eq=np.ones(nv),
                  bounds=(0, None), method="highs")
    if not res.success:
        raise RuntimeError(res.message)
    multipliers = np.maximum(0, np.rint(-SCALE*res.ineqlin.marginals)).astype(np.int64)
    reduced = weights*SCALE
    np.add.at(reduced, columns, multipliers[rows])
    # Every feasible exact coloring has total reduced cost at least the sum
    # of the independent per-value minima, less the priced tier capacities.
    certificate = int(reduced.reshape(nv,8).min(axis=1).sum() - multipliers @ bounds)
    if certificate > TARGET*SCALE:
        if capture is not None:
            capture([(tuple(clique), tier, int(cap), int(mul))
                     for (clique,tier,cap),mul in zip(row_keys,multipliers) if mul])
        return "dual", (certificate + SCALE - 1)//SCALE, None
    x = res.x.reshape(nv,8)
    if np.max(np.abs(x - x.round())) > 1e-6:
        if not check_integer:
            return "lp_open", (certificate + SCALE - 1)//SCALE, None
        eq_and_ub = vstack([eq,ub,weights[None,:]],format="csc")
        limits = np.r_[np.ones(nv),bounds,TARGET]
        result = milp(weights, integrality=np.ones(nv*8), bounds=Bounds(0,1),
                      constraints=LinearConstraint(eq_and_ub, np.r_[np.ones(nv), np.zeros(len(bounds)+1)], limits),
                      options={"time_limit":.30})
        if result.status == 2:
            return "integer_infeasible", 665, None
        if result.x is None:
            return "integer_open", (certificate + SCALE - 1)//SCALE, None
        x = result.x.reshape(nv,8)
    tiers = list(x.argmax(axis=1)+1)
    score = sum(w*t for w,t in zip(reads,tiers))
    if score > TARGET:
        return "integer_open", (certificate + SCALE - 1)//SCALE, None
    ir=emit_ir_from_ssa(prog,color_tiers_fast(nv,birth,end,reads,tiers))
    assert verify_and_score_ir(ir)==score
    return "exit", score, ir


def relocations(prog):
    where = {op.dest: i for i,op in enumerate(prog.ops)}
    earliest = [max((where.get(s,-1)+1 for s in op.srcs),default=0) for op in prog.ops]
    latest = [len(prog.ops)-1 for _ in prog.ops]
    for i,op in enumerate(prog.ops):
        for s in op.srcs:
            if s in where:
                latest[where[s]]=min(latest[where[s]],i-1)
    for i,op in enumerate(prog.ops):
        for j in range(earliest[i],latest[i]+1):
            if i==j:
                continue
            reordered = prog.ops[:]
            reordered.pop(i)
            reordered.insert(j,op)
            yield (i,j), canonicalize_ssa(SSAProgram(reordered,prog.outputs))


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--root",type=Path)
    ap.add_argument("--pool",type=Path,action="append",default=[])
    ap.add_argument("--limit",type=int,default=100000)
    ap.add_argument("out",type=Path)
    args=ap.parse_args()
    if args.root:
        prog,_=parse_ir_to_ssa(args.root.read_text())
        inputs=relocations(prog)
    else:
        records={}
        for filename in args.pool:
            for line in filename.read_text().splitlines():
                name, cost, parent, kind = line.split()
                records[name]=(int(cost),int(parent),int(kind))
        paths=sorted(records,key=lambda name:(records[name][1]!=0,records[name][0],-records[name][2],name))
        def load():
            for name in paths:
                ir=Path(name).read_text()
                assert verify_and_score_ir(ir)==records[name][0]
                yield name,parse_ir_to_ssa(ir)[0]
        inputs=load()
    counts=Counter()
    unique_liveness=set()
    low=1000
    for key,prog in inputs:
        _, _, _, reads, cliques, _ = extract_liveness_and_cliques(prog)
        signature=(tuple(reads), tuple(sorted(tuple(c) for c in cliques)))
        if signature in unique_liveness:
            counts['duplicate']+=1
            continue
        unique_liveness.add(signature)
        status, bound, ir=price(prog)
        low=min(low,bound)
        counts[status]+=1
        if ir:
            print('exit',key, bound, flush=True)
            args.out.write_text(ir)
            break
        if status!='dual' or len(unique_liveness)%100==0:
            print(key,status,bound,'minimum',low,dict(counts),flush=True)
        if len(unique_liveness)>=args.limit:
            break
    print('finished',len(unique_liveness),'minimum',low,dict(counts),flush=True)


if __name__=='__main__':
    main()
