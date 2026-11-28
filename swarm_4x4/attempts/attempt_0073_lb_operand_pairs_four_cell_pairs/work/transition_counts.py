from pair_probe import solve
rows = solve(437, True, False, False).rows
cuts = [
    ("distinct original sources at addresses 5–9", lambda r: r[4] + 25 <= r[10]),
    ("address-one partners for those original sources", lambda r: r[4]+2*r[2] <= r[1]+r[3]),
    ("distinct original sources at addresses 5–16", lambda r: r[4] <= 12 + r[11] - 16),
    ("distinct original sources at addresses 5–25", lambda r: r[4] <= 21 + r[12] - 7),
]
for name, cut in cuts:
    rows = set(filter(cut, rows))
    print(name, len(rows))
for r in sorted(rows):
    c,n0,n1,n4,m4,q4,t0,p,q1,e4,r9,r16,r25 = r
    print(r, "minimum above-nine mul reads", m4-5, "above-nine excess", r9-30-(m4-5))
for r in sorted(rows):
    print("partner slack",r[1]+r[3]-r[4]-2*r[2],"cheap extra n1",r[2]-r[3])
print("with no quadratic cancellation", [r for r in sorted(rows) if r[8]==34])
