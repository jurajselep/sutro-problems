"""Column generation for jointly choosing copy time, read routes, and register tiers."""
from collections import Counter, defaultdict
from math import isqrt
from pathlib import Path
import itertools, json, os, sys, time
import numpy as np
from scipy.optimize._highspy._core import _Highs

w=Path(__file__).resolve().parent
sys.path.insert(0,str(w.parents[3]))
from matmul import _parse,score_4x4
source=Path(os.environ.get('SUTRO_REPLICA_INPUT',w.parent/'candidate/best_4x4.ir')).read_text()
w=Path(os.environ.get('SUTRO_REPLICA_OUTPUT',w))
inputs,ops,outs=_parse(source)
K=7
T=2*len(ops)+3
events={}
homes={i:[a] for i,a in enumerate(inputs)}
births={i:0 for i in range(32)}
copies=defaultdict(list)
uses=defaultdict(list)
memory={a:(v,0) for v,a in enumerate(inputs)}
nextval=32
for i,(op,args) in enumerate(ops,1):
    t=2*i;dest,*args=args
    if len(args)==1 and op!='copy':args.insert(0,dest)
    args=[memory[a] for a in args]
    if op=='copy':
        v,j=args[0]
        copies[v].append((t,j));memory[dest]=(v,len(copies[v]))
        homes[v].append(dest)
    else:
        dst=nextval;nextval+=1;events[t]=(op,dst,[v for v,_ in args])
        births[dst]=t;homes[dst]=[dest];memory[dest]=(dst,0)
        for k,(v,j) in enumerate(args):uses[v].append((t,k,j))
exits=[]
for k,a in enumerate(outs):
    v,j=memory[a];uses[v].append((T-1,k,j));exits.append(v)
M=nextval
slots=np.array([t for t in range(1,T-1) if t not in events],dtype=int)
S=M+K*T
plans=[]
ranges=[]
segmap={(0,0,0):0}
segments=[(0,0,0)]
initial=[]
def addplan(v,cs,routes):
    bs=[births[v]]+[t for t,_ in cs]
    reads=[[] for _ in bs]
    for (t,_,_),j in zip(uses[v],routes):reads[j].append(t)
    for t,j in cs:reads[j].append(t)
    if not all(reads):return
    parts=[]
    for b,rr in zip(bs,reads):
        assert min(rr)>b
        key=b,max(rr),len(rr)
        if key not in segmap:
            segmap[key]=len(segments);segments.append(key)
        parts.append(segmap[key])
    plans.append((v,tuple(cs),tuple(routes),tuple(parts)))
for v in range(M):
    original=tuple(copies[v]),tuple(j for t,k,j in uses[v])
    lo=len(plans)
    addplan(v,*original)
    initial.append((lo,tuple(isqrt(a-1) for a in homes[v])))
    fallback=((),(0,)*len(uses[v]))
    if fallback!=original:addplan(v,*fallback)
    for mask in range(1,1<<len(uses[v])):
        routes=tuple((mask>>j)&1 for j in range(len(uses[v])))
        before=min(t for (t,_,_),j in zip(uses[v],routes) if j)
        for t in slots[(slots>births[v])&(slots<before)]:
            cs=((int(t),0),)
            if (cs,routes)!=original:addplan(v,cs,routes)
    ranges.append((lo,len(plans)))
B,E,R=np.array(segments).T
width=max(len(p[3]) for p in plans)
segs=np.array([list(p[3])+[0]*(width-len(p[3])) for p in plans])
land=np.array([[t for t,_ in p[1]]+[0]*(width-1-len(p[1])) for p in plans])
tier=np.arange(1,K+1)
limits=[1]*M+[2*k+1 for k in range(K) for _ in range(T)]+[1]*T
highs=_Highs()
for k,v in [('output_flag',False),('threads',1),('solver','simplex')]:highs.setOptionValue(k,v)
N=len(limits)
highs.addRows(N,[1]*M+[-1e30]*(N-M),limits,0,[0]*(N+1),[],[])
columns=[];lookup={}
def addcols(batch):
    offsets=[];ids=[];weights=[];costs=[]
    for idx,kk in batch:
        col=idx,tuple(map(int,kk))
        if col in lookup:continue
        v,cs,route,parts=plans[idx];c=Counter([v]+[S+t for t,j in cs]);cost=0
        for s,k in zip(parts,kk):
            b,e,n=segments[s];cost+=n*(1+k)
            c.update(range(M+k*T+b,M+k*T+e))
        offsets.append(len(ids));ids.extend(c.keys());weights.extend(c.values());costs.append(cost)
        lookup[col]=len(columns);columns.append(col)
    n=len(costs)
    if n:highs.addCols(n,costs,[0]*n,[1e30]*n,len(ids),offsets+[len(ids)],ids,weights)
def render(selected):
    stores=defaultdict(list);reads={};writes={};stream={}
    for idx,kk in selected:
        v,cs,routes,parts=plans[idx]
        for j,(s,k) in enumerate(zip(parts,kk)):
            b,e,_=segments[s];stores[k].append((b,e,v,j))
        for (t,k,_),j in zip(uses[v],routes):reads[t,k]=(v,j)
        for j,(t,parent) in enumerate(cs,1):
            assert t not in stream and t not in events
            stream[t]=('copy',(v,j),[(v,parent)])
    loc={}
    for k,ss in stores.items():
        ends=[-1]*(2*k+1)
        for b,e,v,j in sorted(ss):
            slot=next(i for i,end in enumerate(ends) if end<=b)
            ends[slot]=e;loc[v,j]=k*k+1+slot
    for t,(op,dst,args) in events.items():stream[t]=(op,(dst,0),[reads[t,k] for k in range(len(args))])
    csv=lambda l:','.join(map(str,l))
    return '\n'.join([csv(loc[v,0] for v in range(32)),*[f'{op} '+csv([loc[dst],*[loc[a] for a in args]]) for _,(op,dst,args) in sorted(stream.items())],csv(loc[reads[T-1,k]] for k in range(16))])+'\n'
def main():
    start=time.perf_counter();baseline=score_4x4(render(initial));assert baseline==score_4x4(source)
    addcols(initial)
    obj=baseline
    for it in range(200):
        highs.run();sol=highs.getSolution();obj=highs.getObjectiveValue()
        d=np.asarray(sol.row_dual);price=-d[M:S].reshape(K,T).T
        prefix=np.vstack([np.zeros(K),np.cumsum(price,axis=0)])
        fees=-d[S:];fees[0]=0
        table=R[:,None]*tier+prefix[E]-prefix[B]
        best=np.argmin(table,axis=1);prices=np.min(table,axis=1)
        costs=prices[segs].sum(axis=1)+fees[land].sum(axis=1)
        batch=[];deficits=0
        for v,(lo,hi) in enumerate(ranges):
            portion=costs[lo:hi];red=portion.min()-d[v];deficits+=min(0,red)
            if red>=-1e-7:continue
            top=np.argpartition(portion,min(5,len(portion)-1))[:6]
            for j in top:
                if portion[j]<d[v]-1e-7:
                    p=lo+int(j);batch.append((p,tuple(best[s] for s in plans[p][3])))
        addcols(batch)
        if it%5==0 or not batch:print(it,round(obj,4),round(obj+deficits,4),len(columns),round(time.perf_counter()-start,2),flush=True)
        if not batch or time.perf_counter()-start>float(sys.argv[1] if len(sys.argv)>1 else 80):break
    highs.run();sol=highs.getSolution()
    positive=[columns[i] for i,x in enumerate(sol.col_value) if x>0.999999]
    result=dict(plans=len(plans),segments=len(segments),columns=len(columns),iterations=it+1,lp=highs.getObjectiveValue(),oracle_lower=obj+deficits,pricing_seconds=time.perf_counter()-start,control=baseline)
    selected=positive if len(positive)==M else None
    if not selected:
        highs.setOptionValue('solver','choose');highs.setOptionValue('time_limit',float(os.environ.get('SUTRO_REPLICA_MIP_SECONDS',20)))
        highs.changeColsIntegrality(len(columns),np.arange(len(columns),dtype=np.int32),np.ones(len(columns),dtype=np.uint8))
        highs.setSolution(len(initial),np.array([lookup[c] for c in initial],dtype=np.int32),np.ones(len(initial)))
        highs.run();s=highs.getSolution();selected=[columns[i] for i,x in enumerate(s.col_value) if x>.999999] if s.value_valid else None
        result['mip_status']=str(highs.getModelStatus())
    if selected and len(selected)==M:
        ir=render(selected);score=score_4x4(ir);result['score']=score
        (w/'layout.ir').write_text(ir)
        if score<baseline:(w/'winner.ir').write_text(ir)
    result['elapsed']=time.perf_counter()-start
    (w/'result.json').write_text(json.dumps(result)+'\n');print(result,flush=True)
if __name__=='__main__':main()
