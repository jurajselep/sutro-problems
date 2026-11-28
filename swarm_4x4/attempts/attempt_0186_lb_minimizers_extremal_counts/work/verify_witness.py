"""Check saved lifts using ordinary integer arithmetic, without importing Z3."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LIMITS = [0, 1, 4, 9, 16, 25]
LABELS = dict(
    pure_copy="N", quadratic_copy="Q", pure_addsub="NN", mixed_addsub="NQ",
    quadratic_addsub="QQ", cancelling_addsub="QQ", essential_mul="MM",
    other_mul="MM", mixed_mul="MQ", quadratic_mul="QQ", exit="E",
)
N, M, Q, E = "nonmul_pure", "mul_pure", "quadratic", "exit"

for name, expected in (("base", 28), ("visibility", 20)):
    rows = {tuple(map(int, line.split())) for line in (ROOT / f"{name}.rows").read_text().splitlines()}
    lifts = json.loads((ROOT / f"{name}.witnesses.json").read_text())
    assert len({tuple(lift["row"]) for lift in lifts}) == len(lifts) == expected
    for lift in lifts:
        c, n0, n1, n4, m4, q4, t0, p, q1, e4, r9, r16, r25, d = lift["row"]
        assert tuple(lift["row"]) in rows
        counts = {kind: [0] * 6 for kind in "NMQE"}
        products = cancelled = 0
        for op, bands, multiplicity in lift["patterns"]:
            assert multiplicity > 0 and len(bands) == len(LABELS[op])
            assert all(0 <= b < 6 for b in bands)
            for kind, b in zip(LABELS[op], bands):
                counts[kind][b] += multiplicity
            if op == "essential_mul":
                assert bands != [0, 0]
                products += multiplicity
            if op == "cancelling_addsub":
                cancelled += multiplicity * sum(b >= 1 for b in bands)
        assert products == p and cancelled == d
        assert lift["bands"] == {name: counts[kind] for name, kind in zip((N,M,Q,E), "NMQE")}
        initial, missed = lift["initial"], lift["untouched"]
        assert sum(initial) == 32 and sum(missed) == c
        for j, (i, u) in enumerate(zip(initial, missed)):
            assert 0 <= u <= i and i-u <= counts["N"][j] and 4*u <= counts["M"][j]
            if j < 5:
                capacity = LIMITS[j+1] - LIMITS[j]
                assert i <= capacity and counts["E"][j] <= capacity

        tail = {k: [sum(v[j:]) for j in range(6)] for k,v in counts.items()}
        n, m, q, e = (tail[k] for k in "NMQE")
        r = list(map(sum, zip(n, m, q, e)))
        h = max(120+c+(c+3)//4, 121 if p < 40 else 0)
        if 4*p < 152+3*c+(c+3)//4 or (name == "visibility" and p <= 38):
            h = max(h, 122+c+c//4)
        assert (n[0],n[1],n[2],m[2],q[2],q[1],e[2]) == (n0,n1,n4,m4,q4,q1,e4)
        assert (e[0],e[1],r[0],*r[3:]) == (16,15,t0+16,r9,r16,r25)
        assert q[0] >= p+32+d
        assert sum(r) == sum((j+1)*v for b in counts.values() for j,v in enumerate(b)) == 447
        for j,s in enumerate(LIMITS):
            assert n[j]+m[j] >= 32-s and n[j] >= 32-s-c
            if s <= 16:
                assert q[j]+e[j] >= 17-s
            if s:
                assert t0+m[j]+s >= 200
                assert 672+3*c <= 2*(t0+n0)+4*(m[j]+s)+4*p
                assert 544+5*c <= 2*(t0+m[j]+s)+4*p
                assert 546+5*c <= 2*(t0+m[j]+s)+4*p or 416+5*c <= 2*(n0+m[j]+s)+8*p
                if s <= 21:
                    assert r[j] >= 52-2*s
                assert 2*h <= n0+m[j]+32+s+2*d+4*p
                assert h <= s+m[j]+n1+d+2*p
                assert 32+2*h <= c+2*(s+m[j]+n0+d)+4*p
            assert 96+2*h <= c+t0+n0+2*(m[j]+s)+2*p
            rhs = t0+m[j]+32+s+2*p
            assert 64+2*h <= rhs
            assert 64+2*h < rhs or 2*h <= n0+m[j]+32+s+4*p
    print(f"{name}: checked {len(lifts)} distinct cost-447 lifts")
