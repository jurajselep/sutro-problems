"""Project the proved bounds onto (multiplications, frequent operands, distinct directions)
and then the physical degree counts. No precomputed case list bounds the search.
"""
import json
from collections import Counter
from pathlib import Path
import runpy
from z3 import And, If, Ints, Or, Solver, sat, unsat

work = Path(__file__).resolve().parent
root = work.parents[1]
old = runpy.run_path(str(next(root.glob("attempt_0439_*/work/peer_arithmetic.py"))))
c,n0,n1,n4,m,q,t,p,q1,e,r,d,H,g,D=old["vs"]
clean,mixed=Ints("clean mixed")

def solve(shallow):
    slv=Solver()
    slv.add(*(n>=0 for n in (*old["vs"],clean,mixed)))
    slv.add(*(cons for key,cons in old["constraints"].items() if key not in {"new","hcap","overlap"}))
    slv.add(n1+n4+m+q+t+p+q1+e+r<=shallow,
            Or(q>=3,96<=3*n4+m+q+2*If(q>=1,q-1,0)),
            264<=2*n0+2*m+4*p+2*d, 316<=2*c+2*n0+4*p+2*r+2*d,
            2*H<=n0+m+4*p+2*d+36, 2*D<=n0+m+2*d+36,
            2*H+140<=3*c+n0+t+2*p+2*r,
            480+5*clean<=4*D+8*p,
            Or(And(p>=39,4*p>=152+3*clean+(clean+3)/4),485+5*clean<=4*D+8*p),
            32+2*D+mixed<=clean+2*(4+m+n0+d))
    for k in range(6):
        slv.add(Or(mixed!=k,32+2*D+mixed<=clean+2*(4+m+n0+2**k-1)))
    families={}
    while (result:=slv.check())==sat:
        w=slv.model()
        P,C,V=key=tuple(w.eval(x).as_long() for x in (p,c,D))
        families[key]={str(x):w.eval(x).as_long() for x in (*old["vs"],clean,mixed)}
        slv.add(Or(p!=P,c!=C,D!=V))
    assert result==unsat, result
    return dict(sorted(families.items()))

def profiles(P,C,V):
    slack=4*V+8*P-480-C
    for B in range(2*C,min(slack//2,2*P-V)+1):
        n=2*P-V-B
        for Z in range((slack-2*B)//8+1):
            for M in range(16):
                for N in range(16-M):
                    excess=slack-2*B-8*Z-2*M-N
                    if excess<0: continue
                    f=(2+B)*N-(C*max(0,N-1) if excess==0 else 0)
                    if f<max(0,V-n-Z)*max(0,2-M): continue
                    if M==2 and (224>7*n+4*f or 224+C>6*n+B+4*(2+B)*N): continue
                    if M==3 and 32>n+f: continue
                    if M==4 and B==N==0 and n<32 and 320>4*max(0,V-n)+9*n: continue
                    yield P,C,V,B,Z,M,N

if __name__=="__main__":
    for cap in (448,449):
        families=solve(cap-61)
        rows=[pr for key in families for pr in profiles(*key)]
        print(cap,"families",len(families),"physical",len(rows),"distinct families with physical rows",len(set(x[:3] for x in rows)),flush=True)
        print("product histogram",dict(sorted(Counter(x[0] for x in rows).items())),flush=True)
        if cap==448:
            ref=json.loads(next(root.glob("attempt_0504_*/work/join.json")).read_text())
            assert set(rows)=={tuple(x["profile"]) for x in ref["two-major"]}
        (work/f"frontier{cap}.json").write_text(json.dumps({"shallow":cap-61,"witnesses":list(families.values()),"profiles":rows},indent=1)+"\n")
