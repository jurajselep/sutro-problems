"""Independent integer lower bound for the cost of this specific ordered arithmetic DAG."""
from collections import defaultdict
from pathlib import Path
from time import perf_counter
from math import isqrt
import sys,json,hashlib
import numpy as np

work=Path(__file__).resolve().parent
sys.path.insert(0,str(work.parents[3]))
from matmul import _parse,score_4x4
def schedule(ir):
    inputs,ops,exits=_parse(ir)
    mem={a:i for i,a in enumerate(inputs)}
    born=[0]*32;reads=defaultdict(list);ticks=2*len(ops)+3;free=set(range(1,ticks-1))
    for index,(op,args) in enumerate(ops,1):
        t=2*index;dst,*args=args
        if op=='copy':mem[dst]=mem[args[0]];continue
        if len(args)==1:args.insert(0,dst)
        for a in args:reads[mem[a]].append(t)
        mem[dst]=len(born);born.append(t);free.remove(t)
    for a in exits:reads[mem[a]].append(ticks-1)
    return born,reads,free,ticks
def tables(scale):
    masks=range(1,128)
    cheapest=np.array([(s&-s).bit_length() for s in masks])
    transfer=np.zeros((127,127),dtype=np.int64)
    no_copy=transfer.copy()
    for i,start in enumerate(masks):
        for j,finish in enumerate(masks):
            new=finish&~start
            n=new.bit_count()
            if not n:continue
            first=(new&-new).bit_length();old=cheapest[i]
            transfer[i,j]=scale*min(old+(n-1)*min(old,first),old+n)
            no_copy[i,j]=1<<50
    return transfer,no_copy,cheapest
def evaluate(ir,rent,scale):
    birth,reads,free,T=schedule(ir)
    assert rent.shape==(T,7) and (rent>=0).all() and (rent[:,-1]==0).all()
    transfer,stay,tier=tables(scale)
    members=np.array([[(s>>k)&1 for k in range(7)] for s in range(1,128)])
    tax=rent@members.T
    floors=[]
    for v,b in enumerate(birth):
        at=np.bincount(reads[v],minlength=T);last=max(reads[v])
        value=np.where(members.sum(axis=1)==1,tax[b],1<<50)
        for t in range(b+1,last):
            value=np.min((value+at[t]*tier*scale)[:,None]+(transfer if t in free else stay),axis=0)+tax[t]
        floors.append(int(np.min(value+at[last]*tier*scale)))
    return sum(floors)-int((rent*np.arange(1,14,2)).sum())
if __name__=='__main__':
    ir=(work.parent/'candidate/best_4x4.ir').read_text()
    cert=json.loads((work/'prices.json').read_text())
    assert hashlib.sha256(ir.encode()).hexdigest()==cert['ir_sha256']
    *_,T=schedule(ir);rent=np.zeros((T,7),dtype=np.int64)
    for t,k,n in cert['nonzero']:rent[t,k]=n
    start=perf_counter();lower=evaluate(ir,rent,cert['scale']);upper=score_4x4(ir)
    assert lower==cert['scale']*upper
    print(json.dumps({'fixed_order_lower':lower//cert['scale'],'program_score':upper,'seconds':perf_counter()-start,'priced_cuts':len(set(t for t,k,n in cert['nonzero']))}))
