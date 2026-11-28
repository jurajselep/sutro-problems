from baseline import enumerate_rows

for row in sorted(enumerate_rows(438, True)):
    c,n0,n1,n4,m4,q4,t0,p,q1,e4,r9,r16,r25,d = row
    m9 = r9 - 30 + c
    tests = {
        "pair4": 480+5*c <= 4*(4+n1+m4+d)+8*p,
        "charge9": (546+5*c <= 2*(t0+m9+9)+4*p
                    or 416+5*c <= 2*(n0+m9+9)+8*p),
        "cover9": 544+5*c <= 2*(t0+m9+9)+4*p,
        "dual9": 960+10*c <= 4*(n0+m9+41+2*d)+16*p,
        "mix9": 200 <= t0+m9+9,
        "mix16": 200 <= t0+r16-16+16,
        "mix25": 200 <= t0+r25-7+25,
        "clean16": 672+3*c <= 2*(t0+n0)+4*(r16+c)+4*p,
        "charge4": 538+5*c <= 2*t0+2*m4+4*p or 408+5*c <= 2*n0+2*m4+8*p,
        "budget_gap": m4 <= 2*p,
    }
    print(row, ', '.join(k for k,v in tests.items() if not v) or 'survived')
