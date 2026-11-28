"""Find the fewest selectors whose common-inverse restrictions must be removed."""
from itertools import combinations
import json

from dual import WORK, ATTEMPTS, INVERSES, forms, positions, replay, solve, verify_solution


def components(n,edges):
    neighbors=[set() for _ in range(n)]
    for a,b,_ in edges:
        neighbors[a].add(b); neighbors[b].add(a)
    found=set()
    for start in range(n):
        if start in found: continue
        members=[start]; found.add(start)
        for v in members:
            for w in sorted(neighbors[v]-found):
                members.append(w);found.add(w)
        members.sort()
        component=[[members.index(a),members.index(b),s] for a,b,s in edges if a in members]
        yield members,component


def analyze(g):
    n=len(g["columns"]); edges=g["edges"]
    blocks=[(members,sub,forms(len(members),sub)) for members,sub in
            sorted(components(n,edges),key=lambda item:len(item[0]))]
    conflicts={}
    enumerated=0
    for removed in range(16):
        for exceptions in combinations(range(1,16),removed):
            excluded=sum(1<<s for s in exceptions)
            enumerated+=1
            if any(not (mask&excluded) for mask in conflicts):continue
            selectors=[s for s in range(1,16) if s not in exceptions]
            for members,sub,m in blocks:
                out=solve(len(members),m,selectors)
                if out["consistent"]: continue
                replay(len(members),sub,out)
                cert=out["certificate"]
                mask=sum(1<<s for s in {s for s,_,_ in cert})
                conflicts[mask]=dict(members=members,certificate=cert)
                break
            else:
                out=solve(n,forms(n,edges),selectors)
                assert out["consistent"]
                verify_solution(n,forms(n,edges),selectors,out)
                print("graph",g["id"],"needs at least",removed,"exceptions, e.g.",exceptions,
                      "certified by",len(conflicts),"inconsistent subsystems",flush=True)
                return dict(id=g["id"],minimum=removed,exceptions=exceptions,considered=enumerated,
                            conflicts=conflicts,extension=out["solution"])


if __name__=="__main__":
    graphs=json.loads(next(ATTEMPTS.glob("attempt_0528_*/work/certificates.json")).read_text())
    results=[analyze(g) for g in graphs]
    (WORK/"exceptions.json").write_text(json.dumps(results,indent=2))
