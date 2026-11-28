from insert import w,_parse,score_4x4
from math import isqrt
import sys
ir=(w/'winner.ir').read_text();inp,ops,out=_parse(ir);mem={a:i for i,a in enumerate(inp)}
dag=[];hints=inp[:]
for i,(op,args) in enumerate(ops,32):
    dst,*src=args
    if op!='copy' and len(src)==1:src.insert(0,dst)
    dag.append((op,[mem[a] for a in src]));mem[dst]=i;hints.append(dst)
exits=[mem[a] for a in out]
if sys.argv[1]=='export':
    with (w/'dag.txt').open('w') as f:
        print(len(dag),file=f)
        for _,args in dag:print(*args,*([] if len(args)==2 else [-1]),file=f)
        print(*exits,file=f);print(*[isqrt(a-1)+1 for a in hints],file=f)
else:
    rows=(w/('exact-layout.txt' if sys.argv[1]=='exact' else 'final-layout.txt')).read_text().splitlines()
    score=int(rows[0]);order=list(map(int,rows[1].split()));tier=list(map(int,rows[2].split()))
    n=len(order);last=[-1]*len(hints);birth=[0]*len(hints)
    for t,v in enumerate(order,1):
        birth[v]=t
        for a in dag[v-32][1]:last[a]=max(last[a],t-1)
    for v in exits:last[v]=n
    cells=[-1]*len(hints);address=[0]*len(hints)
    for v in sorted(range(len(hints)),key=birth.__getitem__):
        k=tier[v];a=next(a for a in range((k-1)**2+1,k*k+1) if cells[a]<birth[v])
        address[v]=a;cells[a]=last[v]
    csv=lambda arr:','.join(map(str,arr))
    text='\n'.join([csv(address[:32]),*[dag[v-32][0]+' '+csv([address[v],*[address[a] for a in dag[v-32][1]]]) for v in order],csv([address[v] for v in exits])])+'\n'
    assert score_4x4(text)==score
    (w/('exact.ir' if sys.argv[1]=='exact' else 'polished.ir')).write_text(text);print(score)
