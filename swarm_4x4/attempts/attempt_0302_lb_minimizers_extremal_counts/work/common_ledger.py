"""Join the archived full tier lift and both rank-loss cuts on one ledger."""
from pathlib import Path
import json
from z3 import And, If, Implies, Int, Or, SolverFor, sat, unsat

WORK = Path(__file__).resolve().parent
S = (0, 1, 4, 9, 16, 25)

def lift(row, family, exits, separator, exit_cap, separator_cap, ranked=False, min_spill_budget=0):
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
        solver.add(n[j]-n_next>=i[j]-u[j],m[j]-m_next>=4*u[j])
        solver.add(n[j]+c>=32-s,n[j]+m[j]>=32-s)
        if j<=4:
            solver.add(q[j]+e[j]>=17-s)
        if j==3:
            solver.add(q[j]+e[j]>=8)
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
    # Recover disjoint bands from the SAME cumulative read and original-input counters.
    # Only the six-band split of the parent model changes here.
    permanent, prefix, pivot, untouched, prior_nonmul, prior_mul, prior_quad = [
        [Int(f"{name}_{s}") for s in S] for name in
        ("permanent", "prefix", "pivot", "still_original", "prior_nonmul", "prior_mul", "prior_quad")
    ]
    fields = (permanent, prefix, pivot, untouched, prior_nonmul, prior_mul, prior_quad)
    solver.add(*(value >= 0 for field in fields for value in field))
    widths = (1, 3, 5, 7, 9, 10)
    solver.add(sum(permanent) <= 3, sum(pivot) == 1, prefix[-1] == 0, pivot[-1] == 0,
               permanent[-1] == e[-1], e[-1] == exits)
    if exit_cap:
        solver.add(e[-1] <= 2)
    if separator_cap:
        solver.add(35 + separator + prefix[-1] <= 25 + total[-1])
    for j, width in enumerate(widths):
        nb, mb, qb, eb = [a[j] - (a[j+1] if j+1 < len(S) else 0)
                          for a in (n,m,q,e)]
        reads = nb + mb + qb + eb
        solver.add(i[j] <= width, eb <= width, permanent[j] <= eb,
                   pivot[j] <= width - permanent[j],
                   prefix[j] + width - permanent[j] + eb + pivot[j] <= reads,
                   prior_nonmul[j] + prior_mul[j] + prior_quad[j] == prefix[j],
                   prior_nonmul[j] <= nb, prior_mul[j] <= mb, prior_quad[j] <= qb,
                   untouched[j] <= i[j], untouched[j] <= width - permanent[j],
                   i[j] - untouched[j] <= prefix[j],
                   3*u[j] <= reads - width, i[j] + 3*u[j] + eb <= reads)
        if j >= 4:
            solver.add(u[j] == 0, nb - prior_nonmul[j] >= untouched[j])
    if ranked:
        # Reuse the earlier ranked return inequalities on these reads, rather
        # than solving them against a different preselected tier allocation.
        low = [Int(f"low_rank_{s}") for s in S]
        high = [Int(f"high_rank_{s}") for s in S]
        returns = [Int(f"returns_{s}") for s in S]
        addsub, clean = Int("addsub"), Int("clean")
        solver.add(0 <= clean, 0 <= addsub, 32 <= clean + addsub, addsub <= n0,
                   480 + 5 * clean <= 4 * v + 8 * p, low[0] >= p, high[0] >= 32)
        for j, tier in enumerate(S):
            solver.add(low[j] >= 0, high[j] >= 0, low[j] + high[j] == q[j])
            if j:
                solver.add(low[j] <= low[j-1], high[j] <= high[j-1])
            if 1 <= tier <= 16:
                solver.add(returns[j] >= 0,
                           2 * (v + returns[j]) + addsub <= 2 * (tier + m[j] + n0 + d),
                           Implies(And(e[j] == 16 - tier, q[j] <= 2), high[j] >= 1))
        solver.add(min_spill_budget <= returns[2] + low[2])
        tags = [Int(f"tag_{tag}") for tag in range(16)]
        support = [Int(f"support_{f}") for f in range(1, 16)]
        solver.add(*(tag >= 0 for tag in tags), sum(tags) == p,
                   sum(support) <= 4 * v + 8 * p)
        for f, count in enumerate(support, 1):
            active = sum(tags[tag] for tag in range(16) if (tag & f).bit_count() % 2)
            solver.add(32 <= count, count <= v, count <= 2 * active)
    result = solver.check()
    if result == unsat:
        return
    assert result==sat, result
    model=solver.model()
    assert all(str(model.eval(h))=="True" for h in solver.assertions())
    return {name:[model.eval(x).as_long() for x in counts]
            for name,counts in zip(('nonmul','mul','quadratic','exit','inputs_by_band','passive_by_band',
                                    'permanent','prefix','pivot','untouched','prior_nonmul','prior_mul','prior_quad'),
                                   (n,m,q,e,i,u,*fields), strict=True)}

def main():
    swarm = WORK.parents[2]
    archived = next(swarm.glob("attempts/attempt_0226*/work/witnesses.json"))
    pairs = json.loads(archived.read_text())
    assert len(pairs) == 9
    results = {}
    for name, ec, sc, ranked in (("common", False, False, False), ("exit", True, False, False),
                                 ("separator", False, True, False), ("joint", True, True, False),
                                 ("joint-ranked", True, True, True)):
        accepted = {}
        for exits in range(4):
            for sep in range(2):
                witnesses = []
                for entry in pairs:
                    if witness := lift(entry["row"], entry["family"], exits, sep, ec, sc, ranked):
                        witnesses.append(dict(row=entry["row"], family=entry["family"], lift=witness))
                accepted[f"{exits},{sep}"] = witnesses
        results[name] = accepted
        print(name, "rows", len({tuple(w["row"]) for ws in accepted.values() for w in ws}),
              "branches", {k: len(ws) for k,ws in accepted.items()}, flush=True)
    (WORK / "common_ledger_witnesses.json").write_text(json.dumps(results, indent=2) + "\n")

if __name__ == "__main__":
    main()
