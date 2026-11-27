"""Broader price master with any set of live tiers and an initial input-placement cut."""
import ctypes
import sys
import numpy as np
import histories as h

R,T,K = h.R,h.T,h.K+1
cap = np.tile(np.array([1,3,5,7,9,11,R]),K)
begin = np.where(h.begin,h.begin+1,0).astype(np.int32)
end = h.end+1
reads = np.pad(h.reads,((0,0),(1,0)))
lib = ctypes.CDLL(str(h.W/"liball_masks.so"))
ptr = lambda d: np.ctypeslib.ndpointer(dtype=d, flags="C_CONTIGUOUS")
lib.price_masks.argtypes = [ptr(d) for d in [np.float64,np.int32,np.int32,np.int32,np.float64,np.int32]]
lib.price_integer.argtypes = [ptr(d) for d in [np.int64,np.int32,np.int32,np.int32,np.int64]]+[ctypes.c_int64]

def price(p):
    m = np.zeros(R)
    states = np.zeros((R,K),dtype=np.int32)
    lib.price_masks(np.ascontiguousarray(p).reshape(K,T),begin,end,reads,m,states)
    return m,states

def old_prices():
    old = np.load(h.W/"master.npz")
    return np.pad(old["p"].reshape(-1,T),((1,0),(0,0)))

def frozen_paths():
    return np.pad(h.control_paths,((0,0),(1,0)),mode="edge")

def create_col(r, states):
    occupancy, cost = [], 0
    prior = 0
    for k,v in enumerate(states,int(begin[r])):
        v=int(v)
        b=v
        while b:
            i=h.tier(b)-1
            occupancy.append(k*T+i)
            b^=1<<i
        if prior and k%2:
            missing=v & ~prior
            n=missing.bit_count()
            if n:
                cheap=h.tier(prior)
                direct=cheap+(n-1)*min(cheap,h.tier(missing))
                cost+=min(direct,cheap+n)
        cost+=h.tier(v)*reads[r,k]
        prior=v
    return int(cost),occupancy

def verify(replay=False):
    if replay:
        obj = np.load(h.W/"all_masks_certificate.npz")
        p, scale = obj["prices"], int(obj["scale"])
    else:
        obj = np.load(h.W/"full_master.npz",allow_pickle=True)
        scale=1000000
        p=np.rint(obj["p"]*scale).astype(np.int64)
        np.savez_compressed(h.W/"all_masks_certificate.npz",prices=p,scale=scale)
    assert np.all(p>=0)
    m=np.zeros(R,dtype=np.int64)
    lib.price_integer(p,begin,end,reads,m,scale)
    value=int(m.sum()-p@cap)
    print("integer replay",value,"/",scale,"=>", (value+scale-1)//scale,flush=True)

if __name__=="__main__":
    if "--replay" in sys.argv:
        verify(replay=True)
        raise SystemExit
    h.control_paths=h.frozen_paths()
    for name in ["K","cap","begin","end","reads","price","old_prices","frozen_paths","create_col"]:
        setattr(h,name,globals()[name])
    h.run(tag="full_", cutoff=664)
    verify()
