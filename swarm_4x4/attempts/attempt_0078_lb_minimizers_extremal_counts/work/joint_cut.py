"""Enumerate the frozen Lean scalar projection and test the joint cut at 437."""
from collections import Counter

from z3 import If, Implies, Ints, Or, Solver, sat, unsat


def enumerate_projection(cap, combined):
    projected = Ints("c n0 n1 n4 m4 q4 t0 p q1 e4 r9 r16 r25")
    c, n0, n1, n4, m4, q4, t0, p, q1, e4, r9, r16, r25 = projected
    arrivals = 3*n4 + m4
    cost = t0 + n1 + p + q1 + n4 + m4 + q4 + e4 + r9 + r16 + r25 + 31
    solver = Solver()
    solver.add(
        *(x >= 0 for x in projected),
        32 <= c+n0, 31 <= c+n1, 28 <= c+n4,
        n0+2*p+64 <= t0, n0+3*p+32 <= t0,
        536+5*c <= 2*t0+2*m4+4*p, p+32 <= 2*q1,
        Or(538+5*c <= 2*t0+2*m4+4*p, 408+5*c <= 2*n0+2*m4+8*p),
        528+5*c <= 4*(n1+m4+q1)+6*p,
        93 <= arrivals+3*q4, 12 <= e4, 13 <= e4+q4,
        Implies(q4 <= 2, 96 <= arrivals+2*q4),
        196 <= t0+m4, 34 <= r9,
        656+3*c <= 2*t0+2*n0+4*m4+4*p,
        756 <= 2*t0+2*n0+4*r9+c+4*p,
        Or(588+3*c <= 2*t0+2*r9+4*p, 522+3*c <= 2*t0+2*r9+2*p),
        20 <= r16, 8 <= r25, cost <= cap,
    )
    cut = []
    if combined:
        q_suffix, resident, unread, pre16, post16, pre25, post25 = cut = Ints(
            "q_suffix resident unread pre16 post16 pre25 post25"
        )
        solver.add(
            *(x >= 0 for x in cut),
            # 0068 ResidentCut.overlap_single.
            Implies(q4 <= 1, 95 <= arrivals),
            # 0067 ResidentCut.overlap_suffix, at the seventh permanent write.
            q_suffix <= q4, resident <= 4,
            Implies(q4 <= 2, 96 <= arrivals+q_suffix+2*If(q_suffix > 0, q_suffix-1, 0)),
            Implies(q4 <= 2, Implies(q_suffix == 0, Implies(resident >= 1, 98 <= arrivals))),
            Implies(q4 <= 2, Implies(q_suffix == 0, Implies(resident >= 2, 99 <= arrivals))),
            Implies(q4 <= 2, Implies(q_suffix == 0, Implies(resident >= 3, 100 <= arrivals))),
            Implies(q4 <= 2, Implies(q_suffix == 1, Implies(resident >= 2, 98 <= arrivals))),
            Implies(q4 <= 2, Implies(resident >= 1, 96 <= arrivals+If(q_suffix > 0, q_suffix-1, 0))),
            # At the separate CutwidthM1 cut, suffix includes exit reads.
            Or(unread == 1, unread == 2),
            pre16+post16 == r16, pre25+post25 == r25,
            pre16 >= 16-unread, post16 >= 4+unread,
            pre25 >= 7-unread, pre25 <= pre16, post25 <= post16,
            # Every unread initial address is used eventually, but it
            # may be cheap, so only the prefix has this particular bound.
        )
    rows = {}
    while (status := solver.check()) == sat:
        model = solver.model()
        row = tuple(model.eval(x).as_long() for x in projected)
        rows[row] = tuple(model.eval(x).as_long() for x in cut)
        solver.add(Or(*(x != val for x, val in zip(projected, row))))
    assert status == unsat, status
    print(f"cap={cap} combined={combined} rows={len(rows)} "
          f"(P,Q4)={sorted(Counter((r[7],r[5]) for r in rows).items())}")
    if rows:
        row = min(rows, key=lambda r: (r[5] != 1 or r[9] != 12 or 3*r[3]+r[4] != 95, r))
        print("witness", dict(zip(map(str, projected + cut), row + rows[row])))
    return rows


if __name__ == "__main__":
    assert not enumerate_projection(436, False)
    base = enumerate_projection(437, False)
    combined = enumerate_projection(437, True)
    assert combined.keys() <= base.keys()
