"""Optimize the output subset inside each of the three permanent-write intervals."""
from itertools import combinations
import json
from pathlib import Path
import random
import sys

from slice_probe import CAPS, DIMS, PAIRS, SOURCE, build, shape, typed_entries, verify_control

def pair_optimum(demands):
    """Each distinct paid-entry set needs only its strongest subset demand."""
    ranked = sorted(((score, paid, mask) for paid,(score,mask) in demands.items()),
                    reverse=True)
    best, _, label = ranked[0]
    picked = (label,0)
    for i,(score,paid,label) in enumerate(ranked):
        if 2*score <= best:
            break
        for other, other_paid, other_label in ranked[i+1:]:
            if score + other <= best:
                break
            combined = score + other - (paid & other_paid).bit_count()
            if combined > best:
                best,picked = combined,(label,other_label)
    return best,picked

def best_intervals(reads, outputs, ops, exact, pairs=PAIRS, paired=False):
    cuts = [0] + sorted(v[1]+1 for v in outputs) + [len(reads)]
    raw = [sum(a>s and not q for row in reads for a,_,q,_ in row) for s in CAPS]
    cached = {}

    def interval(i,j):
        if (i,j) in cached:
            return cached[i,j]
        lo,hi = cuts[i],cuts[j]
        labels = [k for k,v in enumerate(outputs) if lo <= v[1] < hi]
        ls,qs = zip(*(typed_entries(reads,[outputs[k]],ops,lo,hi) for k in labels)) if labels else ((),())
        versions = sorted(set().union(*ls,*qs))
        ids = {v: 1 << j for j,v in enumerate(versions)}
        lbits = [sum(ids[v] for v in l) for l in ls]
        qbits = [sum(ids[v] for v in q if v[2]) for q in qs]
        freebits = [sum(ids[v] for v in versions if v[3] and (v[0] <= s or v[2])) for s in CAPS]
        paidbits = [sum(ids[v] for v in versions if v[0] > s and not v[2]) for s in CAPS]
        local = [sum(a > s and not q for row in reads[lo:hi] for a,_,q,_ in row) for s in CAPS]
        best = [0]*len(CAPS)
        chosen = [0]*len(CAPS)
        score_by_paid = [dict() for _ in CAPS]
        states = [(0,0,0)]
        for k,l,q in zip(labels,lbits,qbits):
            states += [(mask | 1<<k, lm | l, qm | q) for mask,lm,qm in states]
        for mask,lm,qm in states:
            q = qm.bit_count()
            d = shape(mask,q) if exact else DIMS[max(0,mask.bit_count()-q)]
            for t, (free,paid) in enumerate(zip(freebits,paidbits)):
                need = max(0,d-(free & lm).bit_count())
                if exact:
                    assert need <= (paid & lm).bit_count() <= local[t]
                if need > best[t]:
                    best[t],chosen[t] = need,mask
                if paired:
                    paid_mask = paid & lm
                    scores = score_by_paid[t]
                    if paid_mask not in scores or need > scores[paid_mask][0]:
                        scores[paid_mask] = need,mask
        if paired:
            for t, scores in enumerate(score_by_paid):
                best[t],chosen[t] = pair_optimum(scores)
                if exact:
                    assert best[t] <= local[t]
        cached[i,j] = best,chosen
        return best,chosen

    result = {}
    for a,b in pairs:
        blocks = [interval(0,a),interval(a,b),interval(b,17)]
        result[a,b] = ([sum(v[t] for v,_ in blocks) for t in range(len(CAPS))],
                       [[m[t] for _,m in blocks] for t in range(len(CAPS))])
    return raw,result

def dependency_order(events):
    """All read/write conflicts retain their order, preserving input versions and types."""
    writer, readers = {}, {}
    predecessors = []
    for i, (_,dst,src,*_) in enumerate(events):
        pred = {writer[a] for a in src if a in writer}
        if dst in writer:
            pred.add(writer[dst])
        pred.update(readers.get(dst,()))
        for a in src:
            readers.setdefault(a,set()).add(i)
        writer[dst] = i
        readers[dst] = set()
        predecessors.append(pred)
    return predecessors

def sample_order(preds,rng):
    edges = [[] for _ in preds]
    indegrees = [len(p) for p in preds]
    for i, pred in enumerate(preds):
        for p in pred:
            edges[p].append(i)
    ready = [i for i,d in enumerate(indegrees) if d==0]
    order = []
    while ready:
        slot = rng.randrange(len(ready))
        i = ready[slot]
        ready[slot] = ready[-1]
        ready.pop()
        order.append(i)
        for j in edges[i]:
            indegrees[j] -= 1
            if indegrees[j] == 0:
                ready.append(j)
    return order

def shuffle_trials(paths):
    rng = random.Random(488)
    pairs = ((3,8),(7,10),(7,12))
    witnesses = []
    for record in paths:
        events = record["events"]
        pred = dependency_order(events)
        best = None
        for _ in range(96):
            order = sample_order(pred,rng)
            trace = build(record["inputs"],[events[i] for i in order],record["exits"])
            raw,result = best_intervals(*trace,False,pairs=pairs)
            gap = max(result[p][0][0]-raw[0] for p in pairs)
            if best is None or gap < best[0]:
                best = gap,order
        gap, order = best
        best_trace = build(record["inputs"],[events[i] for i in order],record["exits"])
        raw, result = best_intervals(*best_trace,False)
        witnesses.append(dict(sample_deficit=gap, order=order, raw=raw,
                              best_sweep=[max(v[0][j]-x for v in result.values())
                                          for j,x in enumerate(raw)]))
        print("shuffle",len(witnesses)-1,gap,witnesses[-1]["best_sweep"],flush=True)
    Path(__file__).with_name("shuffle_witnesses.json").write_text(json.dumps(witnesses)+"\n")

if __name__ == "__main__":
    paths = json.loads(SOURCE.read_text())["paths"]
    if "--shuffle" in sys.argv:
        shuffle_trials(paths)
    else:
        paired = "--paired" in sys.argv
        outcomes = [best_intervals(*build(p["inputs"],p["events"],p["exits"]),False,paired=paired)
                    for p in paths]
        for t,s in enumerate(CAPS):
            common = max((min(r[p][0][t]-raw[t] for raw,r in outcomes),p) for p in PAIRS)
            optimum = [max(v[0][t]-raw[t] for v in r.values()) for raw,r in outcomes]
            print(s,common,min(optimum),max(optimum),flush=True)
        raw,result = verify_control(lambda *args: best_intervals(*args,paired=paired))
        for t,s in enumerate(CAPS):
            floor, pair = max((v[0][t],p) for p,v in result.items())
            print("control",s,floor,pair,result[pair][1][t],raw[t],flush=True)
