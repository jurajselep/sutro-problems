from pathlib import Path
from math import isqrt
import sys
w=Path(__file__).resolve().parent
sys.path.insert(0,str(w.parents[3]))
from matmul import _parse,score_4x4
control=(w.parent/'candidate/best_4x4.ir').read_text()
inp,ops,outs=_parse(control);n=len(ops);src=[];names=[];mem={a:v for v,a in enumerate(inp)};hints=inp[:]
for i,(op,args) in enumerate(ops):
    dst,*ab=args
    if len(ab)==1 and op!='copy':ab.insert(0,dst)
    names.append(op);src.append([mem[a] for a in ab]);hints.append(dst);mem[dst]=32+i
exits=[mem[a] for a in outs]
def render(order):
    last=[-1]*len(hints);first=[0]*len(hints);reads=[0]*len(hints)
    for t,v in enumerate(order):
        first[v]=t+1
        for a in src[v-32]: last[a]=t;reads[a]+=1
    for v in exits:last[v]=n;reads[v]+=1
    cells=[0]*80;addr=[0]*len(hints)
    for v in sorted(range(len(hints)),key=lambda x:(-reads[x],first[x])):
        bit=((1<<(last[v]-first[v]+1))-1)<<first[v];a=1
        while cells[a]&bit:a+=1
        hint=hints[v]
        if isqrt(hint-1)==isqrt(a-1) and not cells[hint]&bit:a=hint
        cells[a]|=bit;addr[v]=a
    csv=lambda v:','.join(map(str,v))
    return '\n'.join([csv(addr[:32]),*[names[v-32]+' '+csv([addr[v],*[addr[a] for a in src[v-32]]]) for v in order],csv([addr[v] for v in exits])])+'\n'
if __name__=='__main__':
    with (w/'dag.txt').open('w') as f:
        print(n,file=f)
        for ab in src: print(*ab,*([] if len(ab)==2 else [-1]),file=f)
        print(*exits,file=f)
