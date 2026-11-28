"""Keep odd pair uses per edge and pool all even residual multiplicities by projective line."""
from families import w,prior,case,inventory
from low import options,F
from adder import Adder
from collections import defaultdict
from time import perf_counter
import json,sys
def encode(kind):
    leaves,with_failures=options(1738,0);pairs=[(a,b) for a,b,_ in with_failures]
    W={t:int(v) for t,v in zip(F,inventory(case))}
    lines=[tuple(sorted((a[0],b[0],a[0]^b[0]))) for a,b in pairs]
    distinct=sorted(set(lines));labels=sorted({*leaves,*[v for p in pairs for v in p]})
    group=defaultdict(list);ends=defaultdict(list)
    for j,(l,(a,b)) in enumerate(zip(lines,pairs)):group[l].append(j);ends[a].append(j);ends[b].append(j)
    base=len(pairs);varline={l:base+i for i,l in enumerate(distinct)};offset=base+len(distinct)
    box=[(0,1) for _ in pairs]+[(0,min(W[t] for t in l)//2) for l in distinct]
    if kind in ('leaf','cycle'):box += [(0,W[a[0]]//2) for a in leaves]
    enc=Adder(box);equalities=0;parities=0
    if kind == 'cycle':
        from cycle import reduce
        reduce(enc,pairs,lines,leaves,ends,W)
    line_total={i:1 for i in range(base)};line_total.update({idx:2 for idx in varline.values()})
    enc.row(21,21,line_total);equalities+=1
    def parity(bits):
        terms=sorted(bits)
        while len(terms)>1:
            terms=[enc.gate('xor',terms[i],terms[i+1]) if i+1<len(terms) else terms[i] for i in range(0,len(terms),2)]
        return terms[0] if terms else -1
    odd={a:parity([enc.bits[j][0] for j in ends[a]]) for a in labels}
    for a in labels:
        if a not in leaves:enc.clause(-odd[a]);parities+=1
    for t in F:
        terms={j:1 for j,line in enumerate(lines) if t in line};terms.update({varline[l]:2 for l in distinct if t in l})
        leaf=next((a for a in leaves if a[0]==t),None)
        if not leaf:enc.row(W[t],W[t],terms)
        elif kind in ('leaf','cycle'):
            i=offset+leaves.index(leaf);terms[i]=2;enc.row(W[t],W[t],terms)
            enc.clause(-odd[leaf],enc.bits[i][0]);enc.clause(odd[leaf],-enc.bits[i][0]);parities+=1
        else:
            enc.row(None,W[t],terms)
            # The residual W[t]-I[t] must have twice the leaf parity as its low two bits.
            heap=[[],[]]
            for j,a in terms.items():
                for k,x in enumerate(enc.bits[j]):
                    bit=k+(a==2)
                    if bit<2:heap[bit].append(x)
            heap[1].append(odd[leaf])
            result=enc.add(heap)
            for bit,x in enumerate(result[:2]):enc.clause(x if W[t]>>bit&1 else -x)
        equalities+=1
    path=w/f'{kind}.cnf'
    with path.open('w') as f:
        print('p cnf',enc.top,len(enc.clauses),file=f)
        for cl in enc.clauses:print(*cl,0,file=f)
    res=dict(encoding=kind,pair_types=base,lines=len(distinct),labels=len(labels),leaf_types=len(leaves),variables=enc.top,clauses=len(enc.clauses),bytes=path.stat().st_size)
    (w/f'{kind}-encoding.json').write_text(json.dumps(res)+'\n');print(res)
if __name__=='__main__':encode(sys.argv[1])
