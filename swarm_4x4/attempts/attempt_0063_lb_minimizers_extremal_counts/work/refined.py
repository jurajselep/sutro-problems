def refine(x, scope):
    c,n0,n1,n4,m4,q4,t,p,q1,e4,r9,r16,r25,extra = (scope[s] for s in
        'c n0 n1 n4 m4 q4 t p q1 e4 r9 r16 r25 extra'.split())
    stages = (0,1,4,9,16,25)
    n = {0:n0,1:n1,4:n4}
    m = {4:m4}
    q = {1:q1,4:q4}
    e = {4:e4}
    r = {9:r9,16:r16,25:r25}
    d,k = x.var('clean',hi=32),x.var('addsub')
    x.add(d>=c,d+k>=32,k<=n0,p>=30)
    for s in stages:
        if s not in n: n[s] = x.var(f'n{s}')
        if s not in q: q[s] = x.var(f'q{s}')
        if s not in m: m[s] = x.var(f'm{s}')
        if s not in e: e[s] = x.var(f'e{s}')
        x.add(n[s]+c>=32-s,4*n[s]+m[s]>=4*(32-s), e[s]>=max(0,16-s),e[s]<=16,
              t+m[s]+s>=200,2*(t+m[s]+s)+4*p>=544+5*c,
              2*(t+n0)+4*(m[s]+s)+4*p>=608+5*d+2*k)
        x.either(2*(t+m[s]+s)+4*p>=546+5*c,2*(n0+m[s]+s)+8*p>=416+5*c)
        if s in r: x.add(r[s]==n[s]+m[s]+q[s]+e[s])
    for a,b in zip(stages,stages[1:]):
        for cat in n,m,q,e: x.add(cat[a]>=cat[b])
    x.add(t==n0+m[0]+q[0],m[0]>=2*p,m[1]>=p,q[0]>=p+32,q[0]>=64,q1>=32,
          3*n4+m4+4*q4>=95,
          t+n1+m[1]+q1+n4+m4+q4+e4+r9+r16+r25+e[0]+e[1]<=x.cap)
    if 'tier1exact' in extra: x.add(m[1]==p)
    if 'arrival9' in extra:
        # Linear lower bound obtained from the two-part output split envelope.
        x.add(3*n[9]+m[9]+2*q[9]>=76)
    if 'trial' in extra:
        x.add(q[4]>=3)
