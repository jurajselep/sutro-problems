"""Solve the time-grid master using exact integer shortest paths with unrestricted replicas."""
import ctypes as ct
import replicate as z
from replicate import w, np, K, T, M, S, highs
import json, time, sys
fn=ct.CDLL(str(w/'oracle.so')).route
ptr=np.ctypeslib.ndpointer
ints=ptr(np.int32,flags='C_CONTIGUOUS');longs=ptr(np.int64,flags='C_CONTIGUOUS')
fn.argtypes=[ct.c_int]*3+[ints,ints,longs,longs,ct.c_longlong,ints,ints];fn.restype=ct.c_longlong
SCALE=1000000
can=np.zeros(T,np.int32);can[z.slots]=1
r=np.zeros((M,T),np.int32);end=[]
for v in range(M):
    for t,k,j in z.uses[v]:r[v,t]+=1
    end.append(max(t for t,k,j in z.uses[v]))
records={};patterns={};initial_score=z.score_4x4(z.render(z.initial))
def priced(d,install=True):
    rent=np.maximum(0,np.rint(-d[M:S]*SCALE)).astype(np.int64).reshape(K,T).T.copy()
    fee=np.maximum(0,np.rint(-d[S:]*SCALE)).astype(np.int64)
    mins=[];add=[];details=[]
    for v in range(M):
        b=z.births[v];e=end[v];state=np.zeros(T,np.int32);new=np.full(T,-1,np.int32)
        cost=fn(T,b,e,r[v],can,rent,fee,SCALE,state,new)
        mins.append(cost)
        if not install or cost>=SCALE*d[v]-0.6:continue
        tier=(int(state[b])&-int(state[b])).bit_length()-1
        active={tier:0};cs=[];readmap={};ks=[tier]
        for t in range(b+1,e+1):
            if r[v,t]:readmap[t]=active[min(active)]
            k=new[t]
            if k>=0:
                cs.append((t,active[min(active)]));active[k]=len(cs);ks.append(int(k))
            active={k2:j for k2,j in active.items() if state[t]&(1<<int(k2))}
        routes=tuple(readmap[t] for t,_,_ in z.uses[v]);needed=set(routes)
        for j in range(len(cs),0,-1):
            if j in needed:needed.add(cs[j-1][1])
        assert 0 in needed
        use=sorted(needed);remap={old:new for new,old in enumerate(use)}
        cs=tuple((cs[j-1][0],remap[cs[j-1][1]]) for j in use if j);routes=tuple(remap[j] for j in routes)
        ks=tuple(ks[j] for j in use)
        key=(v,cs,routes)
        if key not in records:
            records[key]=len(z.plans);z.addplan(v,cs,routes)
        add.append((records[key],ks));details.append(len(cs))
    bound=sum(mins)-int((rent*np.arange(1,2*K,2)).sum())-int(fee.sum())
    return bound,add,details,rent,fee
def run():
    # Seed inexpensive one-copy columns and get the LP prices used for the new oracle.
    z.main();start=time.perf_counter();best_bound=-1
    for it in range(100):
        highs.run();d=np.asarray(highs.getSolution().row_dual);obj=highs.getObjectiveValue()
        bd,add,sizes,rent,fee=priced(d)
        if bd>best_bound:
            best_bound=bd
            np.savez_compressed(w/'grid-dual.npz',rent=rent,fees=fee,bound=bd)
        print('grid',it,round(obj,4),bd/SCALE,len(add),max(sizes,default=0),round(time.perf_counter()-start,2),flush=True)
        if bd>(initial_score-1)*SCALE or not add or time.perf_counter()-start>60:break
        z.addcols(add)
    highs.run();sol=highs.getSolution();selected=[z.columns[i] for i,x in enumerate(sol.col_value) if x>0.999999]
    ans={'rounds':it+1,'best_exact_numerator':best_bound,'scale':SCALE,'seconds':time.perf_counter()-start,'owners':M,'LP':highs.getObjectiveValue()}
    if len(selected)==M:
        ir=z.render(selected);ans['verified_score']=z.score_4x4(ir)
        if ans['verified_score']<initial_score:(w/'winner.ir').write_text(ir)
    (w/'grid.json').write_text(json.dumps(ans)+'\n')
if __name__=='__main__':run()
