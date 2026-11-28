from batch import *
f=ct.CDLL(str(w/'unrestricted.so')).unrestricted
f.argtypes=[ct.c_int]*3+[ints,ints,longs,ct.c_longlong,ints];f.restype=ct.c_longlong
def check(rent):
    # All true address tiers numbered seven or higher collapse into one unlimited bucket.
    assert not np.any(rent[:,K-1])
    values=[];states=np.zeros((M,T),np.int32);start=time.perf_counter()
    for v in range(M):values.append(f(T,z.births[v],end[v],r[v],can,rent,SCALE,states[v]))
    bound=sum(values)-int((rent*np.arange(1,2*K,2)).sum())
    return bound,states,values,time.perf_counter()-start
if __name__=='__main__':
    rent=np.load(w/'grid-dual.npz')['rent'];bd,_,val,sec=check(rent)
    print(json.dumps(dict(numerator=bd,scale=SCALE,seconds=sec,owners=len(val))),flush=True)
