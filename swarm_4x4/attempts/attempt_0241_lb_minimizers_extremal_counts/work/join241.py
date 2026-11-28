"""Solve a shared five-threshold lift, projecting whole rows and exact directions."""
from pathlib import Path
import json
from z3 import And, If, Int, Or, SolverFor, sat, unsat

WORK = Path(__file__).resolve().parent
S = (0, 1, 4, 9, 16, 25)

def lift(row, family, band_payments=True, all_covers=True, *, rank25=0, min_losses=0, with_cut=True):
    c,n0,n1,n4,m4,q4,t0,p,q1,e4,r9,r16,r25,d = row
    v = family[2]
    n,m,q,e,i,u = [[Int(f'{name}{j}') for j in S] for name in 'nmqeiu']
    solver = SolverFor("QF_LIA")
    solver.add(*(v >= 0 for counts in (n,m,q,e,i,u) for v in counts))
    solver.add(n[0]==n0,n[1]==n1,n[2]==n4,m[2]==m4,
               q[1]==q1,q[2]==q4,e[0]==16,e[1]==15,e[2]==e4,
               n[0]+m[0]+q[0]==t0,m[0]>=2*p,m[1]>=p,q[0]>=p+32+d)
    total = [n[j]+m[j]+q[j]+e[j] for j in range(6)]
    solver.add(total[3]==r9,total[4]==r16,total[5]==r25,sum(total)==448)
    solver.add(sum(i)==32,sum(u)==c)
    h = max(120+c+(c+3)//4, 121 if p<40 else 120)
    if p<=38 or 4*p<152+3*c+(c+3)//4:
        h=max(h,122+c+c//4)
    for j,s in enumerate(S):
        n_next,m_next,q_next,e_next = [a[j+1] if j<5 else 0 for a in (n,m,q,e)]
        solver.add(n[j]>=n_next,m[j]>=m_next,q[j]>=q_next,e[j]>=e_next, i[j]>=u[j])
        if j<5:
            solver.add(i[j]<=S[j+1]-s,e[j]-e_next<=S[j+1]-s)
        if band_payments:
            solver.add(n[j]-n_next>=i[j]-u[j],m[j]-m_next>=4*u[j])
        solver.add(n[j]+c>=32-s,n[j]+m[j]>=32-s)
        if j<=4:
            solver.add(q[j]+e[j]>=17-s)
        if j==3:
            solver.add(q[j]+e[j]>=8)
        if all_covers:
            if j>0:
                solver.add(v+If(n[j]<32-s,3,0)<=s+m[j]+n1+d,
                           2*v<=n0+m[j]+32+s+2*d,
                           32+v+h<=2*(s+m[j]+n0+d)+2*p,
                           h<=s+m[j]+n1+d+2*p,
                           2*h<=n0+m[j]+32+s+2*d+4*p,
                           32+2*h<=c+2*(s+m[j]+n0+d)+4*p)
                solver.add(t0+m[j]+s>=200,
                           672+3*c<=2*(t0+n0)+4*(m[j]+s)+4*p,
                           544+5*c<=2*(t0+m[j]+s)+4*p,
                           Or(546+5*c<=2*(t0+m[j]+s)+4*p,
                              416+5*c<=2*(n0+m[j]+s)+8*p))
            solver.add(96+2*h<=c+t0+n0+2*(m[j]+s)+2*p,
                       32+2*h<=t0+m[j]+s+2*p,
                       Or(33+2*h<=t0+m[j]+s+2*p,
                          2*h<=n0+m[j]+32+s+4*p))
    # Exact endpoint Hall and the re-entry charge use this same operations list.
    for j,s in enumerate(S[1:], 1):
        supply = 2*(s+m[j]+n0+d)+2*p
        solver.add(32+v+h <= supply)
        solver.add(32+2*h+2*min_losses <= supply+c+2*p)
    cut = {}
    if with_cut:
        names = ("permanent", "operand_nonmul", "operand_mul", "operand_quad",
                 "prefix_nonmul", "prefix_mul", "prefix_quad", "pivot")
        cut = {kind:[Int(f"{kind}_{s}") for s in S] for kind in names}
        perm, live_n, live_m, live_q, pre_n, pre_m, pre_q, pivot = cut.values()
        solver.add(*(x>=0 for xs in cut.values() for x in xs))
        solver.add(sum(pivot)==1, pivot[-1]==0)
        solver.add(sum(perm)<=3)
        for j,s in enumerate(S):
            nb,mb,qb,eb = [xs[j]-(xs[j+1] if j+1<len(S) else 0) for xs in (n,m,q,e)]
            capacity = S[j+1]-s if j+1<len(S) else 10
            solver.add(perm[j]+live_n[j]+live_m[j]+live_q[j] == capacity)
            solver.add(perm[j]<=eb, live_n[j]+pre_n[j]<=nb,
                       live_m[j]+pre_m[j]<=mb, live_q[j]+pre_q[j]+pivot[j]<=qb)
            solver.add(pivot[j]<=live_m[j])
            if j==len(S)-1:
                solver.add(pre_n[j]+pre_m[j]+pre_q[j]==0)
        solver.add(rank25 <= q[-1]-pre_q[-1])

    result = solver.check()
    if result == unsat:
        return
    assert result==sat, result
    model=solver.model()
    assert all(str(model.eval(h))=="True" for h in solver.assertions())
    witness = {name:[model.eval(x).as_long() for x in counts]
            for name,counts in zip(('nonmul','mul','quadratic','exit','inputs_by_band','untouched_by_band'),
                                   (n,m,q,e,i,u))}
    witness.update({name:[model.eval(x).as_long() for x in xs] for name,xs in cut.items()})
    return witness

def main():
    pairs=json.loads((WORK/'frontier-lifts.json').read_text())
    records=[]
    for row,family in pairs:
        base=lift(row,family,with_cut=False)
        joined=lift(row,family)
        ranks=[k for k in range(1,11) if lift(row,family,rank25=k)]
        charges=[k for k in range(1,5) if lift(row,family,min_losses=k)]
        records.append(dict(row=row,family=family,base=base,joined=joined,
                            admissible_rank25=ranks,admissible_min_losses=charges))
        print("SAT" if joined else "UNSAT", *row, "|", *family,
              "rank25", ranks, "losses at all positive tiers", charges)
    print("Exact Hall/tier",sum(r["base"] is not None for r in records))
    print("With nested cut",sum(r["joined"] is not None for r in records))
    (WORK/'joint241.json').write_text(json.dumps(records,indent=2)+'\n')

if __name__=='__main__':
    main()
