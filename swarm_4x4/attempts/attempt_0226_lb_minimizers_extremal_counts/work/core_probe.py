"""Solve a shared five-threshold lift, projecting whole rows and exact directions."""
from pathlib import Path
import json
from z3 import And, If, Int, Or, SolverFor, sat, unsat

WORK = Path(__file__).resolve().parent
S = (0, 1, 4, 9, 16, 25)

def lift(row, family, band_payments=True, all_covers=True):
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
    original = list(solver.assertions())
    tracked = SolverFor("QF_LIA")
    for k, assumption in enumerate(original):
        tracked.assert_and_track(assumption, f"c{k}")
    result = tracked.check()
    if result == unsat:
        causes = [int(str(id)[1:]) for id in tracked.unsat_core()]
        for cause in causes.copy():
            reduced = SolverFor("QF_LIA")
            reduced.add(*(original[k] for k in causes if k != cause))
            if reduced.check() == unsat:
                causes.remove(cause)
        print("CORE", *(original[k] for k in sorted(causes)), sep="\n")
    result = solver.check()
    if result == unsat:
        return
    assert result==sat, result
    model=solver.model()
    assert all(str(model.eval(h))=="True" for h in solver.assertions())
    return {name:[model.eval(x).as_long() for x in counts]
            for name,counts in zip(('nonmul','mul','quadratic','exit','inputs_by_band','untouched_by_band'),
                                   (n,m,q,e,i,u))}

def main():
    pairs=json.loads((WORK/'joined.json').read_text())
    saved=[]
    for row,family in pairs:
        w=lift(row,family)
        print("SAT" if w else "UNSAT", *row," | ",*family)
        if w:
            saved.append({'row':row,'family':family,'lift':w})
    (WORK/'witnesses.json').write_text(json.dumps(saved,indent=2)+'\n')
    print(f"{len(saved)}/{len(pairs)} lifts")

if __name__=='__main__':
    main()
