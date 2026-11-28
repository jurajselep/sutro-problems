"""Optimize the output subset inside each of the three permanent-write intervals."""
from itertools import combinations
import json
from pathlib import Path

from slice_probe import CAPS, DIMS, PAIRS, SOURCE, build, shape, typed_entries, verify_control

def best_intervals(reads, outputs, ops, exact, pairs=PAIRS):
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
        states = [(0,0,0)]
        for k,l,q in zip(labels,lbits,qbits):
            states += [(mask | 1<<k, lm | l, qm | q) for mask,lm,qm in states]
        singles = [list() for _ in CAPS]
        for k,l,qm in zip(labels,lbits,qbits):
            q = qm.bit_count()
            d = shape(1<<k,q) if exact else DIMS[max(0,1-q)]
            for t, (free,paid) in enumerate(zip(freebits,paidbits)):
                need = max(0,d-(free & l).bit_count())
                if need:
                    singles[t].append((need,paid & l,1<<k))
        for mask,lm,qm in states:
            q = qm.bit_count()
            d = shape(mask,q) if exact else DIMS[max(0,mask.bit_count()-q)]
            for t, (free,paid) in enumerate(zip(freebits,paidbits)):
                need = max(0,d-(free & lm).bit_count())
                if exact:
                    assert need <= (paid & lm).bit_count() <= local[t]
                if need > best[t]:
                    best[t],chosen[t] = need,(mask,0)
                lp = paid & lm
                for other, rp, singleton in singles[t]:
                    combined = need+other-(lp & rp).bit_count()
                    if exact:
                        assert combined <= (lp | rp).bit_count() <= local[t]
                    if combined > best[t]:
                        best[t],chosen[t] = combined,(mask,singleton)
        cached[i,j] = best,chosen
        return best,chosen

    result = {}
    for a,b in pairs:
        blocks = [interval(0,a),interval(a,b),interval(b,17)]
        result[a,b] = ([sum(v[t] for v,_ in blocks) for t in range(len(CAPS))],
                       [[m[t] for _,m in blocks] for t in range(len(CAPS))])
    return raw,result

if __name__ == "__main__":
    paths = json.loads(SOURCE.read_text())["paths"]
    outcomes = [best_intervals(*build(p["inputs"],p["events"],p["exits"]),False)
                for p in paths]
    for t,s in enumerate(CAPS):
        common = max((min(r[p][0][t]-raw[t] for raw,r in outcomes),p) for p in PAIRS)
        optimum = [max(v[0][t]-raw[t] for v in r.values()) for raw,r in outcomes]
        print(s,common,min(optimum),max(optimum),flush=True)
    raw,result = verify_control(best_intervals)
    for t,s in enumerate(CAPS):
        floor, pair = max((v[0][t],p) for p,v in result.items())
        print("control",s,floor,pair,result[pair][1][t],raw[t],flush=True)
