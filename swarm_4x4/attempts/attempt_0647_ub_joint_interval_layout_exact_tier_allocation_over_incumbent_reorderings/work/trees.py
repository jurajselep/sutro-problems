"""Reassociate complete four-term output trees, preserving ready-product constraints."""
import itertools,json,random,subprocess,sys,time
from collections import defaultdict
from pathlib import Path
import dag
from dag import w,n,names,exits,score_4x4
original=[s[:] for s in dag.src];rng=random.Random(647986)
def cells():
    labels=list(range(32));products=defaultdict(list);slots=defaultdict(list)
    for i,(op,src) in enumerate(zip(names,original),32):
        if op=='copy':v=labels[src[0]];assert v<32
        elif op=='mul':
            a,b=sorted(labels[j] for j in src);r,k=divmod(a,4);kk,c=divmod(b-16,4);assert k==kk;v=32+4*r+c;products[v].append(i)
        else:
            v=labels[src[0]];assert v==labels[src[1]] and v>=32;slots[v].append(i)
        labels.append(v)
    return products,slots
products,slots=cells()
def alternatives(nodes,places):
    options=[]
    def emit(j,unused,edges):
        if j==3:options.append(edges);return
        t=places[j];ready=[v for v in unused if v<t]
        for a,b in itertools.combinations(ready,2):
            emit(j+1,sorted([v for v in unused if v not in (a,b)]+[t]),edges+[(t,[a,b])])
    emit(0,sorted(nodes),[]);return options
opts={c:alternatives(p,slots[c]) for c,p in products.items()}
def main():
    seen=set();pools=[];start=time.perf_counter()
    for idx in range(32):
        while True:
            src=[s[:] for s in original]
            for c in rng.sample(list(opts),rng.randint(1,7)):
                for v,parents in rng.choice(opts[c]):src[v-32]=parents
            sig=tuple(tuple(sorted(s)) for s in src)
            if sig not in seen:seen.add(sig);break
        prefix=f'graph-{idx:02}';path=w/(prefix+'.txt')
        lines=[str(n)]+[' '.join(map(str,p if len(p)==2 else p+[-1])) for p in src]+[' '.join(map(str,exits))]
        path.write_text('\n'.join(lines)+'\n')
        result=subprocess.run([w/'probe','2',prefix,str(647+idx)],capture_output=True,text=True,check=True)
        info=result.stdout.splitlines()[-1]
        for row in (w/(prefix+'-top.txt')).read_text().splitlines()[:3]:
            lb,*order=map(int,row.split());pools.append((lb,prefix,order))
        print(prefix,info,flush=True)
    # Keep comparable representation across all graph/schedule combinations.
    selected=sorted(pools,key=lambda r:r[0])[:65]
    (w/'tree-pool.json').write_text(json.dumps(selected)+'\n')
    print('graph sectors',len(seen),'seconds',time.perf_counter()-start,'lowest floor',selected[0][0],flush=True)
if __name__=='__main__':main()
