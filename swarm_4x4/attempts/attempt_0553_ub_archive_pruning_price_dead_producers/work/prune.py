"""Exact SSA ancestor read costs for archive prefixes with one fewer boundary obligation."""
from array import array
from collections import defaultdict
from functools import lru_cache
from pathlib import Path
import argparse
import json
import sys

WORK = Path(__file__).resolve().parent
sys.path.insert(0, str(next(WORK.parents[1].glob("attempt_0552_ub_archive_replicas_*/work"))))
from replicas import ARCHIVE, ATTEMPTS, TIER, emit_bridge, graph, interfaces, score_4x4, shortest, steps, trace


def prune_prefix(ir, cut):
    raw = WORK/"raw-bridge.ir"
    raw.write_text(ir)
    inputs, ops, outputs = trace(raw)
    live = set(outputs)
    kept = []
    for k in reversed(range(len(ops))):
        op,dst,srcs = ops[k]
        if k < cut and dst not in live:
            continue
        live.discard(dst)
        live.update(srcs)
        kept.append(op+" "+",".join(str(a) for a in [dst,*srcs]))
    result = [",".join(map(str,inputs)),*reversed(kept),",".join(map(str,outputs))]
    return "\n".join(result)+"\n"


def run(limit):
    files = [p for s,p in json.loads((ARCHIVE/"census.json").read_text()) if s<=2000][:limit]
    ids, edges, skipped = graph(files)
    reverse = [{} for _ in edges]
    for u, neighbors in enumerate(edges):
        for v, weight in neighbors.items():
            reverse[v][u] = weight
    suffix,after = shortest(reverse,1)
    del reverse,edges
    targets = {}
    for key in ids:
        codes = array("H"); codes.frombytes(key)
        matches = {}
        for j,tag in enumerate(codes):
            if j and codes[j-1]==tag:
                continue
            v = ids.get(key[:2*j]+key[2*j+2:])
            if v is not None:
                matches[tag] = v
        if matches:
            targets[key] = matches
    print("indexed",len(targets),"drop-compatible seam profiles",flush=True)
    del ids
    cases = saved = 0
    best = 10**8
    record = None
    for n,f in enumerate(files):
        try:
            inputs,ops,outputs = prog = trace(ATTEMPTS/f)
            states = interfaces(prog,False)
        except (KeyError,ValueError):
            continue
        weights = defaultdict(int)
        for k,(_,_,srcs) in enumerate(ops):
            w = sum(TIER[a] for a in srcs)
            weights[w] |= 1<<k
        @lru_cache(maxsize=2048)
        def energy(mask):
            return sum(w*(mask&bits).bit_count() for w,bits in weights.items())
        ancestors = dict.fromkeys(inputs,0)
        raw_cost = 0
        for k,(state,_) in enumerate(states):
            key = array("H",(tag for tag,_ in state)).tobytes()
            matches = targets.get(key)
            if matches:
                prefix = [0]
                for _,addr in state:
                    prefix.append(prefix[-1] | ancestors[addr])
                rest=0
                for j in reversed(range(len(state))):
                    tag,addr = state[j]
                    if tag in matches:
                        v=matches[tag]
                        cost=energy(prefix[j]|rest)
                        cases+=1
                        saved+=cost<raw_cost
                        total=cost+suffix[v]
                        if total<best:
                            best=total
                            record=n,k,tag,addr,v,raw_cost-cost
                    rest |= ancestors[addr]
            if k<len(ops):
                _,dst,srcs=ops[k]
                bits=1<<k
                for a in srcs:
                    bits |= ancestors[a]
                ancestors[dst]=bits
                raw_cost+=sum(TIER[a] for a in srcs)
        energy.cache_clear()
        if (n+1)%5000==0:
            print("tested",n+1,"programs, best",best,flush=True)
    if record is None:
        print("no matching cuts",flush=True)
        return
    n,k,tag,addr,v,gain=record
    head=[(n,i) for i in range(-1,k)]
    tail=steps(v,after)
    raw=emit_bridge(files,head,tail,tag,False,drop_address=addr,scratch=WORK)
    ir=prune_prefix(raw,k)
    exact=score_4x4(ir)
    assert exact==best,(exact,best)
    (WORK/f"best-{limit}.ir").write_text(ir)
    candidate=WORK.parent/"candidate/best_4x4.ir"
    if exact<score_4x4(candidate.read_text()):
        candidate.write_text(ir)
    result=dict(programs=len(files)-skipped,states_with_targets=len(targets),cases=cases,cheaper_prefixes=saved,
                best=exact,raw_score=score_4x4(raw),saved_reads=gain,source=files[n],cut=k,
                dropped_address=addr,dropped_label=tag,tail=[(files[i],step) for i,step in tail])
    print({k:v for k,v in result.items() if k!="tail"},flush=True)
    (WORK/f"result-{limit}.json").write_text(json.dumps(result))


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--limit",type=int,default=24740)
    run(p.parse_args().limit)
