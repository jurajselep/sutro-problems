from star_model import *
def profile_span(h):
    # 2 type-parity bits, 15 active-parity bits, 240 complete stub-parity bits.
    cols=[]
    for t in F:
        for l in range(16):
            if not ((Q[t,l]^V[t])&~h):
                cols.append(1|(V[t]<<1)|(1<<(17+16*(t-1)+l)))
    for t,s in combinations(F,2):
        v=V[t]|V[s]
        for a in range(16):
            for b in range(16):
                if not (Q[t,a]^Q[s,b]^v)&~h:
                    cols.append(2|(v<<1)|(1<<(17+16*(t-1)+a))|(1<<(17+16*(s-1)+b)))
    basis={}
    def reduce(v):
        while v:
            k=v.bit_length()-1
            if k not in basis:break
            v^=basis[k]
        return v
    for c in cols:
        v=reduce(c)
        if v:basis[v.bit_length()-1]=v
    return cols,basis,reduce
if __name__=='__main__':
    for ln in (base/'paired.jsonl').read_text().splitlines():
        case=json.loads(ln)
        if case['status']!='OPTIMAL' or case['case'][-1]:continue
        p,d,c,h,_,_,n1,n2,_=case['case']
        cols,basis,red=profile_span(h); r=red((n1%2)|((n2%2)<<1))
        print(json.dumps(dict(h=h,n_columns=len(cols),rank=len(basis),parity_infeasible=bool(r))))
