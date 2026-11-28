"""Enumerate single copy insertion, deletion and retiming on the dispatch program."""
from collections import defaultdict, Counter
from itertools import combinations
from pathlib import Path
from time import monotonic
import sys
W = Path(__file__).resolve().parent
sys.path.insert(0, str(next(W.parents[1].glob("attempt_0075*/work"))))
import exact_alloc as ea

base, _ = ea.parse_ir_to_ssa((W/"control.ir").read_text())
N = len(base.ops)
uses = defaultdict(list)
birth = dict.fromkeys(range(32), -1)
for i, op in enumerate(base.ops):
    birth[op.dest] = i
    for j, s in enumerate(op.srcs):
        uses[s].append((i,j))
for j,v in enumerate(base.outputs):
    uses[v].append((N,j))

def proposals():
    for i, op in enumerate(base.ops):
        if op.code != "copy":
            continue
        yield "delete", i, None, op.srcs[0], uses[op.dest]
        for cut in range(max(birth[op.srcs[0]]+1,i-6), min(uses[op.dest][0][0]+1,i+7)):
            if cut not in (i,i+1):
                yield "retime", i, cut, op.srcs[0], uses[op.dest]
    for src, ports in uses.items():
        if len(ports) < 2:
            continue
        for size in range(1,len(ports)+1):
            for group in combinations(ports,size):
                cut = group[0][0]
                if cut < N:
                    yield "insert", None, cut, src, group

def rewrite(drop,cut,src,ports):
    new_id=32+N
    replacement = new_id if cut is not None else src
    reroute = set(ports)
    ops = []
    for i,op in enumerate(base.ops):
        if i==cut:
            ops.append(ea.SSAOp("copy",new_id,(src,)))
        if i!=drop:
            ops.append(ea.SSAOp(op.code,op.dest,tuple(replacement if (i,j) in reroute else s
                                                   for j,s in enumerate(op.srcs))))
    outs = tuple(replacement if (N,j) in reroute else s for j,s in enumerate(base.outputs))
    return ea.canonicalize_ssa(ea.SSAProgram(ops,outs))

def main():
    start=monotonic()
    counts, repeats, checks = Counter(),Counter(),Counter()
    seen={(tuple(base.ops),base.outputs)}
    best=10000
    for kind,*args in proposals():
        pg=rewrite(*args)
        key=tuple(pg.ops),pg.outputs
        if key in seen:
            repeats[kind]+=1
            continue
        seen.add(key)
        counts[kind]+=1
        mapping,cost,exact=ea.solve_tier_exact(pg,max_tier=8,cutoff=min(best,665),time_limit=.5)
        if mapping:
            ir=ea.emit_ir_from_ssa(pg,mapping)
            assert ea.verify_and_score_ir(ir)==cost
            checks[kind]+=1
            print("witness",kind,args,cost,exact,monotonic()-start,flush=True)
            (W/"pilot-best.ir").write_text(ir)
            best=cost
        if sum(counts.values())%100==0:
            print("progress",counts,repeats,monotonic()-start,flush=True)
    print("done",counts,repeats,checks,monotonic()-start,flush=True)

if __name__=="__main__":
    main()
