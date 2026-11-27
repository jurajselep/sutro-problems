from probe import *
import probe
import math
rng=random.Random(112013)
cells=list(product(range(4),repeat=3)); rng.shuffle(cells)
cache={}; global_best=100; best_state=None
started=time.monotonic(); stop=started+95
def energy(order, staging):
    global global_best,best_state
    key=(bytes((i*16+j*4+k for i,j,k in order)),staging)
    v=cache.get(key)
    if v is not None:return v
    pr=classical(order,[i for i in range(32) if staging>>i&1])
    v=assign(pr)[0];cache[key]=v
    if v<global_best:
        global_best=v;best_state=(order[:],staging)
        if v<=13:
            run(pr,"anneal",key[0].hex()+":"+str(staging))
            print("time",round(time.monotonic()-started,2),"states",len(cache),flush=True)
    return v
for restart in range(10000):
    if time.monotonic()>stop or global_best<=10:break
    if restart%4==0:
        order=sorted(cells,key=lambda x:(x[2]//3,x[0],x[1],x[2]))
        staging=(1<<32)-1
    elif restart%4==1:
        perm=list(range(3));rng.shuffle(perm)
        sizes=[rng.choice([1,2,3,4]) for _ in perm]
        order=sorted(cells,key=lambda x:tuple(x[d]//s for d,s in zip(perm,sizes))+tuple(x[d] for d in perm))
        staging=(1<<32)-1
    else: order,staging=best_state
    e=energy(order,staging)
    for it in range(2600):
        if time.monotonic()>stop or global_best<=10:break
        tmp=order[:]; newmask=staging
        mv=rng.randrange(10)
        if mv<=5:
            i=rng.randrange(64); j=min(63,max(0,i+rng.choice([-1,1])*rng.choice([1,2,3,4,5,8,12,16,24])))
            tmp.insert(j,tmp.pop(i))
        elif mv==6:
            i=rng.randrange(60); j=rng.randrange(max(0,i-12),min(60,i+13)); n=rng.choice([2,3,4])
            chunk=tmp[i:i+n];del tmp[i:i+n];tmp[j:j]=chunk
        elif mv==7:
            i=rng.randrange(60);j=rng.randrange(i+2,min(64,i+13));tmp[i:j]=reversed(tmp[i:j])
        elif mv==8:
            a,b=sorted(rng.sample(range(64),2));tmp[a],tmp[b]=tmp[b],tmp[a]
        else:newmask ^= 1<<rng.randrange(32)
        v=energy(tmp,newmask);temp=(.85*(1-it/2600)+.023)
        if v<=e or rng.random()<math.exp((e-v)/temp):order,staging,e=tmp,newmask,v
print("done unique",len(cache),"best",global_best,"seconds",time.monotonic()-started,flush=True)
