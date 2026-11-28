"""Exact extension of all saturated inverse forms. Equations and replay are over GF(2)."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
import sys

WORK = Path(__file__).resolve().parent
ATTEMPTS = WORK.parents[1]
sys.path.insert(0, str(next(ATTEMPTS.glob("attempt_0514_*/work"))))
from full_intersection import INVERSES, image, xor_values


def positions(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length()-1
        bits ^= low


def forms(n,edges):
    result = {}
    for s in range(1,16):
        rows = [0]*n
        for a,b,tag in edges:
            if (s&tag).bit_count()%2:
                rows[a] ^= 1<<b
                rows[b] ^= 1<<a
        result[s]=rows
    return result


def offset(a,b):
    return b*(b-1)//2+a if a<b else a*(a-1)//2+b


def coefficients(rows,i,j):
    word=0
    for a in positions(rows[i]):
        for b in positions(rows[j]):
            if a!=b: word ^= 1<<offset(a,b)
    return word


def solve(n,matrices,selectors):
    size=n*(n-1)//2
    basis={}
    sources=[]
    for s in selectors:
        rows=matrices[s]
        for i,j in combinations(range(n),2):
            co=coefficients(rows,i,j)
            eq=sum(co<<(size*k) for k in positions(INVERSES[s]))
            rhs=(rows[i]>>j)&1
            if not eq and not rhs: continue
            combo=1<<len(sources)
            sources.append((s,i,j))
            while eq:
                pivot=eq.bit_length()-1
                if pivot not in basis:
                    basis[pivot]=(eq,rhs,combo)
                    break
                v,r,h=basis[pivot]
                eq ^= v
                rhs ^= r
                combo ^= h
            if not eq and rhs:
                return dict(consistent=False,rank=len(basis),certificate=[sources[k] for k in positions(combo)])
    solution=0
    for pivot,(eq,rhs,_) in sorted(basis.items()):
        if ((solution&eq).bit_count()&1)^rhs: solution |= 1<<pivot
    return dict(consistent=True,rank=len(basis),solution=hex(solution))


def replay(n,edges,out):
    """Rebuild each certificate by enumerating ordered edge neighbors and independent form variables."""
    coefficients=set()
    rhs=0
    for s,i,j in out["certificate"]:
        neighbors=[set() for _ in range(n)]
        for a,b,tag in edges:
            if sum((s>>k&1)*(tag>>k&1) for k in range(4))%2:
                neighbors[a].symmetric_difference_update([b])
                neighbors[b].symmetric_difference_update([a])
        rhs ^= j in neighbors[i]
        for k in range(4):
            if INVERSES[s]>>k&1:
                for a in neighbors[i]:
                    for b in neighbors[j]:
                        if a!=b: coefficients.symmetric_difference_update([(k,*sorted((a,b)))])
    assert not coefficients and rhs==1


def verify_solution(n,mats,selectors,out):
    bits=int(out["solution"],16)
    hs=[]
    for k in range(4):
        shift=k*n*(n-1)//2
        hs.append([sum(1<<j for j in range(n) if i!=j and bits>>(shift+offset(i,j))&1) for i in range(n)])
    for s in selectors:
        a=mats[s]
        h=[xor_values(hs[k][i] for k in positions(INVERSES[s])) for i in range(n)]
        for i in range(n):
            across=xor_values(h[k] for k in positions(a[i]))
            assert xor_values(a[k] for k in positions(across))==a[i]


def run(name,n,edges):
    matrices=forms(n,edges)
    ranks={s:len(image(m)) for s,m in matrices.items()}
    sat=[s for s,r in ranks.items() if r==32]
    out=solve(n,matrices,sat)
    if out["consistent"]:
        verify_solution(n,matrices,sat,out)
    else:
        replay(n,edges,out)
    print(name,Counter(ranks.values()),"saturated",len(sat),"extension",out["consistent"],
          "proof length",len(out.get("certificate",[])),flush=True)
    return dict(name=name,directions=n,selectors=sat,ranks=ranks,**out)


if __name__=="__main__":
    src=next(ATTEMPTS.glob("attempt_0528_*/work/certificates.json"))
    graphs=json.loads(src.read_text())
    results=[run(g["id"],len(g["columns"]),g["edges"]) for g in graphs]
    classic=graphs[0]
    assert results[0]["consistent"]
    valid=run("classical plus discarded edge",34,classic["edges"]+[[32,33,1]])
    assert valid["consistent"] and len(valid["selectors"])==7
    (WORK/"results.json").write_text(json.dumps(results+[valid],indent=2))
