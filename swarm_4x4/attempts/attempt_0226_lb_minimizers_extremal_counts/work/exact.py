"""Enumerate the three joined endpoint families directly in integer arithmetic."""
import json
from pathlib import Path
import z3

WORK = Path(__file__).resolve().parent
NAMES = "c n0 n1 n4 m4 q4 t0 p q1 e4 r9 r16 r25 d".split()
VARS = dict(zip(NAMES, z3.Ints(" ".join(NAMES))))
globals().update(VARS)

def base(product, vertices, add_band=True):
    # Only c=0 families remain after the conditional graph join.
    assert product in (36,37,38)
    h=122
    return dict(
        freq=c==0, products=p==product,
        nonnegative=z3.And(*(v>=0 for v in VARS.values())),
        touch1=n1>=31,touch4=n4>=28,cut=3*n4+m4+3*q4>=93,
        exit4=e4>=12,spill4=q4+e4>=13,cut9=r9>=34,r16_floor=r16>=20,r25_floor=r25>=10,
        reserve0=t0>=n0+3*p+d+32,reserve1=2*q1>=p+2*d+32,
        cap=n1+n4+m4+q4+t0+p+q1+e4+r9+r16+r25+31<=448,
        hall4=2*h+24<=2*n0+2*m4+4*p+2*d,hall9=2*h+76<=2*n0+4*p+2*r9+2*d,
        copy4=2*h+88<=n0+2*m4+t0+2*p,copy9=2*h+140<=n0+2*r9+t0+2*p,
        cv4=vertices<=n1+m4+d+4,cv9=vertices+22<=n1+r9+d,
        both4=2*vertices<=n0+m4+2*d+36,both9=2*vertices<=n0+r9+2*d+10,
        hall9_phys=32+vertices+h<=2*(n0+r9+d-22)+2*p,
        overlap=z3.And(z3.Implies(q4==0,96<=3*n4+m4),z3.Implies(q4==1,95<=3*n4+m4),z3.Implies(q4==2,92<=3*n4+m4)),
        finals=z3.And(z3.Implies(q4==0,43<=n4+m4),z3.Implies(q4==1,42<=n4+m4),z3.Implies(q4==2,39<=n4+m4)),
        create4=z3.And(2*h+28<=m4+t0+2*p,z3.Or(2*h+29<=m4+t0+2*p,2*h<=n0+m4+4*p+36)),
        create9=z3.And(2*h+54<=t0+2*p+r9,z3.Or(2*h+55<=t0+2*p+r9,2*h<=n0+4*p+r9+10)),
        bands=26+n4+8+h+16<=n1+r9+n0+2*p+d+9 if add_band else True,
    )

def enumerate_exact(product, vertices, add_band=True):
    solver=z3.SolverFor("QF_LIA")
    solver.add(*base(product,vertices,add_band).values())
    rows=[]
    while (result:=solver.check())==z3.sat:
        model=solver.model()
        row=tuple(model.eval(v).as_long() for v in VARS.values())
        rows.append(row)
        solver.add(z3.Or(*(v!=x for v,x in zip(VARS.values(),row))))
    assert result==z3.unsat, result
    return sorted(rows)

if __name__=='__main__':
    from collections import Counter
    witnesses = json.loads((WORK/'witnesses.json').read_text())
    for product,vertices in ((36,51),(37,48),(38,46)):
        prior=enumerate_exact(product,vertices,False)
        after=enumerate_exact(product,vertices)
        want={tuple(w['row']) for w in witnesses if w['family'][0]==product}
        print(product,vertices,len(prior),len(after),len(want))
        print('extra',list(set(after)-want)[:5])
        print('missing',list(want-set(after))[:5])
