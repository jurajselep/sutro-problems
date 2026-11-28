"""Solve a shared five-threshold lift, projecting whole rows and exact directions."""
from pathlib import Path
import json
from z3 import If, Int, Or, SolverFor, sat, unsat
from functools import cache

WORK = Path(__file__).resolve().parent
S = (0, 1, 4, 9, 16, 25)

def prefix_rank(mask):
    rows = sum(bool(mask & (15 << (4*r))) for r in range(4))
    cols = sum(bool(mask & (0x1111 << c)) for c in range(4))
    return 4*(rows+cols)

RECTANGLES = [
    (sum(1 << (4*r+c) for r in range(4) for c in range(4)
         if rows >> r & 1 and cols >> c & 1), 4*(rows.bit_count()+cols.bit_count()))
    for rows in range(16) for cols in range(16)
]

@cache
def need(mask, cap, q):
    options = []
    for rect, linear in RECTANGLES:
        exterior = (mask & ~rect).bit_count()
        if exterior <= cap+q:
            options.append(max(0, linear+exterior-cap-q))
    return min(options)

def shape_cuts(solver, n, m, q, e, order):
    prefix = [0]
    for out in order:
        prefix.append(prefix[-1] | (1 << out))
    lin, quad = {}, {}
    for j, cap in enumerate(S[1:], 1):
        lin[j] = [0]+[Int(f'lin_{cap}_{i}') for i in range(1,16)]+[n[j]+m[j]]
        quad[j] = [0]+[Int(f'quad_{cap}_{i}') for i in range(1,16)]+[q[j]]
        for i in range(1,17):
            solver.add(lin[j][i]>=lin[j][i-1],quad[j][i]>=quad[j][i-1])
            if j>1:
                solver.add(lin[j-1][i]-lin[j-1][i-1]>=lin[j][i]-lin[j][i-1],
                           quad[j-1][i]-quad[j-1][i-1]>=quad[j][i]-quad[j][i-1])
        for a in range(1,16):
            solver.add(lin[j][a] >= max(0,prefix_rank(prefix[a])-cap))
            for b in range(a+1,17):
                for left,right in ((a,b),(b,16)):
                    if left==right:
                        continue
                    dq = quad[j][right]-quad[j][left]
                    dl = lin[j][right]-lin[j][left]
                    # Maximal relaxation: place all cheap final outputs last.
                    # Restricting exit order is used only to construct witnesses.
                    for expensive in range(max(0,16-cap),17):
                        already_cheap = prefix[left] ^ prefix[min(left,expensive)]
                        target = prefix[right] ^ prefix[left] | already_cheap
                        prev_need = None
                        for x in range(41 if j==1 else 4):
                            amount = need(target,cap,x)
                            if amount==0:
                                break
                            if prev_need is not None and prev_need!=amount:
                                solver.add(Or(e[j]!=expensive,dq>=x,dl>=prev_need))
                            prev_need = amount
                        else:
                            x += 1
                        if prev_need is not None:
                            solver.add(Or(e[j]!=expensive,dq>=x,dl>=prev_need))
    return dict(zip(('linear_gaps_by_tier','quadratic_gaps_by_tier'), (lin,quad)))

def lift(row, family, band_payments=True, all_covers=True, *, rank25=0, min_losses=0, with_cut=True, order=None):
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
        # Three independent projected quadratics must come from cut cells.
        # The head is the only new multiplication seed in this projection.
        solver.add(sum(perm) + sum(live_q) >= 3)
        # With no quadratics initially, a prefix spanning three projected
        # quadratics has at least three products with two pure operands each.
        solver.add(sum(pre_m) >= 6)
        # Each initial input in these c=0 rows has a nonmul read before its
        # first overwrite. If the read is still owed, its version is live.
        assert c == 0
        paid = [Int(f"original_paid_{s}") for s in S]
        for j in range(len(S)):
            next_n = n[j+1] if j+1 < len(S) else 0
            pending = i[j] - paid[j]
            solver.add(paid[j] >= 0, pending >= 0, paid[j] <= pre_n[j],
                       pending <= live_n[j] + live_m[j],
                       pending <= n[j] - next_n - pre_n[j])
        cut["original_paid"] = paid
        recovery = Int("separated_recovery")
        repeated = Int("retained_high_repeat")
        fresh = Int("fresh_high_result")
        solver.add(recovery >= 0, repeated >= 0, fresh >= 0)
        solver.add(recovery + sum(pre_n[-1:] + pre_m[-1:] + pre_q[-1:]) <= 0,
                   live_n[-1] + live_m[-1] + live_q[-1] + perm[-1] + repeated + fresh <= r25)
        cut["forbidden_events"] = [recovery, repeated, fresh]


    shape = shape_cuts(solver,n,m,q,e,order) if order else {}
    gap = Int('permanent_writes_at_rank_loss')
    if order and with_cut:
        solver.add(gap==sum(perm))
        for j in range(1,len(S)):
            already_expensive = If(gap < e[j], gap, e[j])
            solver.add(sum(perm[j:]) == already_expensive)
            for g in range(4):
                # The live-in boundary belongs to a single output gap across every band.
                for kind, pre in (('linear_gaps_by_tier',[a+b for a,b in zip(pre_n,pre_m)]),
                                  ('quadratic_gaps_by_tier',pre_q)):
                    series = shape[kind][j]
                    solver.add(Or(gap!=g,sum(pre[j:])>=series[g]))
                    solver.add(Or(gap!=g,sum(pre[j:])<=series[g+1]))

    solver.set(timeout=8000)
    result = solver.check()
    if result != sat and result != unsat:
        return 'unknown' 
    if result == unsat:
        return
    assert result==sat, result
    model=solver.model()
    assert all(str(model.eval(h))=="True" for h in solver.assertions())
    witness = {name:[model.eval(x).as_long() for x in counts]
            for name,counts in zip(('nonmul','mul','quadratic','exit','inputs_by_band','untouched_by_band'),
                                   (n,m,q,e,i,u))}
    witness.update({name:[model.eval(x).as_long() for x in xs] for name,xs in cut.items()})
    witness.update({kind:{j:[x if isinstance(x,int) else model.eval(x).as_long() for x in seq]
                          for j,seq in tiers.items()} for kind,tiers in shape.items()})
    if order and with_cut:
        witness['permanent_writes_at_rank_loss'] = model.eval(gap).as_long()
    return witness

def main():
    pairs=json.loads((WORK/'frontier-lifts.json').read_text())
    records=[]
    orders=[list(range(16)), [4*r+c for r in (0,2,1,3) for c in range(4)],
            [4*r+c for u,v in ((0,0),(0,2),(2,0),(2,2))
             for r in range(u,u+2) for c in range(v,v+2)]]
    for row,family in pairs:
        base=lift(row,family)
        if base is None:
            continue
        for order in orders:
            joined=lift(row,family,order=order)
            if isinstance(joined,dict):
                break
        records.append(dict(row=row,family=family,order=order,joined=joined))
        print("SAT" if isinstance(joined,dict) else joined, *row, "|", *family, flush=True)
    print("Exact Hall/tier plus ordered rank-loss shape witness",sum(isinstance(r["joined"],dict) for r in records))
    (WORK/'version_join.json').write_text(json.dumps(records,indent=2)+'\n')

if __name__=='__main__':
    main()
