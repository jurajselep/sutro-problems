"""Embed one rank-seven block into the incumbent DAG, retaining complete output sums."""
from collections import Counter
from functools import lru_cache
from itertools import combinations,product
from pathlib import Path
from math import isqrt
from time import perf_counter
import sys,json
w=Path(__file__).resolve().parent
sys.path.insert(0,str(w.parents[3]))
from matmul import _parse,score_4x4
ir=(w.parent/'candidate/best_4x4.ir').read_text();inputs,trace,outputs=_parse(ir)
def decode():
    mem={a:i for i,a in enumerate(inputs)};label=list(range(32));ops=[]
    for i,(op,args) in enumerate(trace):
        dst,*src=args
        if op!='copy' and len(src)==1:src.insert(0,dst)
        old=[mem[a] for a in src];v=32+i;triple=None
        aliases={}
        for a,x in mem.items():
            t=label[x]
            if t is not None and (t not in aliases or a<aliases[t][0]):aliases[t]=(a,x)
        if op=='mul':
            x,y=sorted(label[z] for z in old);r,k=divmod(x,4);kk,c=divmod(y-16,4);assert k==kk;triple=r,k,c
        label.append(label[old[0]] if op=='copy' else None)
        ops.append((op,dst,old,triple,{k:v[1] for k,v in aliases.items()}))
        mem[dst]=v
    return ops,[mem[a] for a in outputs]
original,exits=decode()
def construct(R,K,C,mask):
    # A,B,C,D and E,F,G,H are the two 2x2 input blocks.
    a,b,c,d=[4*r+k for r in R for k in K];e,f,g,h=[16+4*k+j for k in K for j in C]
    expressions=[
       ('mul',('add',a,d),('add',e,h)),('mul',('add',c,d),e),('mul',a,('sub',f,h)),
       ('mul',d,('sub',g,e)),('mul',('add',a,b),h),('mul',('sub',c,a),('add',e,f)),
       ('mul',('sub',b,d),('add',g,h))]
    u,v,z,t,q,s,y=expressions
    block=[('add',('sub',('add',u,t),q),y),('add',z,q),('add',v,t),('add',('add',('sub',u,v),z),s)]
    slots={(r,k,j):(2*ri+jj,kk) for ri,r in enumerate(R) for kk,k in enumerate(K) for jj,j in enumerate(C)}
    ops=[];hints=inputs[:];lift=list(range(32));memo={}
    def emit(op,src,hint):
        val=32+len(ops);ops.append((op,src));hints.append(hint);return val
    def expr(node,available):
        if isinstance(node,int):return lift[available[node]] if node in available else node
        if node not in memo:
            op,x,y=node;memo[node]=emit(op,(expr(x,available),expr(y,available)),0)
        return memo[node]
    for op,dest,src,triple,alias in original:
        if triple in slots:
            index,kk=slots[triple]
            result=expr(block[index],alias) if kk==((mask>>index)&1) else None
        else:
            ss=tuple(lift[j] for j in src)
            if None in ss:
                if op=='copy':result=None
                else:
                    assert op=='add';result=next((v for v in ss if v is not None),None)
            else:result=emit(op,ss,dest)
        lift.append(result)
    out=[lift[i] for i in exits];needed=set(out)
    for i in reversed(range(len(ops))):
        if 32+i in needed:needed.update(ops[i][1])
    active=[i for i in range(32,len(hints)) if i in needed];remap={old:new for new,old in enumerate(list(range(32))+active)}
    small=[(ops[i-32][0],tuple(remap[j] for j in ops[i-32][1])) for i in active]
    assert sum(op=='mul' for op,_ in small)==63
    return small,[*inputs,*[hints[i] for i in active]],[remap[x] for x in out]
def allocate(data,mode):
    ops,hints,out=data;n=len(hints);reads=[0]*n;last=[-1]*n
    for i,(_,src) in enumerate(ops,start=32):
        for v in src:reads[v]+=1;last[v]=i
    for v in out:reads[v]+=1;last[v]=n
    masks=[]
    for v in range(n):
        start=0 if v<32 else v+1
        masks.append(((1<<(last[v]-start+1))-1)<<start)
    cells=[0]*100;addr=[0]*n
    if mode==0:rank=sorted(range(n),key=lambda v:(not hints[v],-reads[v],v))
    else:rank=sorted(range(n),key=lambda v:(-reads[v],not hints[v],v))
    for v in rank:
        hint=hints[v];m=masks[v];a=1
        if mode==0 and hint and not cells[hint]&m:a=hint
        else:
            while cells[a]&m:a+=1
            if hint and not cells[hint]&m and isqrt(hint-1)==isqrt(a-1):a=hint
        cells[a]|=m;addr[v]=a
    # Release each range and move it to the cheapest nonconflicting cell.
    for v in sorted(range(n),key=reads.__getitem__,reverse=True):
        a=addr[v];m=masks[v];cells[a]^=m;b=1
        while cells[b]&m:b+=1
        if isqrt(a-1)>isqrt(b-1):a=b
        cells[a]|=m;addr[v]=a
    return sum(need*(isqrt(a-1)+1) for a,need in zip(addr,reads)),addr
def render(data,addr):
    ops,_,out=data
    csv=lambda vals:','.join(map(str,vals))
    return '\n'.join([csv(addr[:32]),*[op+' '+csv([addr[32+i],*[addr[v] for v in src]]) for i,(op,src) in enumerate(ops)],csv(addr[i] for i in out)])+'\n'
def main():
    pairs=list(combinations(range(4),2));start=perf_counter();best=10**6;screened=0;families=[];verified=0;full_seconds=0;winner=''
    for R,K,C in product(pairs,repeat=3):
        minimum=10**6;final=''
        for orient in (0,1,2,3):
            r=R[::-1] if orient&1 else R;c=C[::-1] if orient&2 else C
            for mask in range(16):
                data=construct(r,K,c,mask)
                for mode in (0,1):
                    cost,addr=allocate(data,mode);screened+=1
                    if cost<minimum:minimum=cost;final=render(data,addr)
        t=perf_counter();assert score_4x4(final)==minimum;full_seconds+=perf_counter()-t;verified+=1
        families.append([R,K,C,minimum])
        (w/'finalists').mkdir(exist_ok=True)
        (w/'finalists'/f'block-{len(families):03}-{minimum}.ir').write_text(final)
        if minimum<best:
            best=minimum;(w/'winner.ir').write_text(final);print(len(families),best,flush=True)
    elapsed=perf_counter()-start
    res=dict(blocks=len(families),construction_parameters=screened//2,layout_evaluations=screened,elapsed=elapsed,layouts_per_second=screened/elapsed,symbolic_checks=verified,symbolic_seconds=full_seconds,best=best)
    (w/'families.json').write_text(json.dumps(families)+'\n');(w/'stats.json').write_text(json.dumps(res)+'\n');print(res,flush=True)
if __name__=='__main__':main()
