from itertools import combinations
from baseline import enumerate_rows

def evaluate(row, tier):
    c,n0,n1,n4,m4,q4,t0,p,q1,e4,r9,r16,r25,d = row
    budget = {9:r9-31+c, 16:r16-17+c, 25:r25-7+c}[tier]
    shift = tier+budget
    return {
        'clean': 672+3*c <= 2*(t0+n0)+4*shift+4*p,
        'dual': 240 <= n0+shift+32+2*d+4*p,
        'pair': 120 <= shift+n1+d+2*p,
        'mix': 200 <= t0+shift,
        'charge': (546+5*c <= 2*(t0+shift)+4*p
                   or 416+5*c <= 2*(n0+shift)+8*p),
    }

for cap in (438,439,440):
    rows = enumerate_rows(cap,True)
    tests = [(s,n) for s in (9,16,25) for n in evaluate(next(iter(rows)),s)]
    filtered = [r for r in rows if all(evaluate(r,s)[n] for s,n in tests)]
    print(cap, len(filtered))
    for r in sorted(filtered)[:16]: print(r)
    if not filtered:
        for s,n in tests:
            print(s,n,sum(evaluate(r,s)[n] for r in rows))
