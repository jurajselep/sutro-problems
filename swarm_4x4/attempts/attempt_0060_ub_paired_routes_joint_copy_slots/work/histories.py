"""Column pricing for two simultaneously live replicas on the frozen arithmetic trace."""
import ctypes
import json
import sys
import time
from pathlib import Path
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import csc_matrix
import topology as tp

W = Path(__file__).resolve().parent
SOURCE = W / "frozen.ir"
R, T, K = 144, 7, 225
cap = np.tile(np.arange(1, 2*T, 2), K)
routes = json.loads((W/"layout60.json").read_text())["routes"]
begin = np.array([0 if r < 32 else 2*(r-32)+1 for r in range(R)], dtype=np.int32)
end = np.array([2*x["leaves"][-1][0] for x in routes], dtype=np.int32)
reads = np.zeros((R,K), dtype=np.int32)
for r, route in enumerate(routes):
    for g, _, _ in route["leaves"]:
        reads[r,2*g] += 1
lib = ctypes.CDLL(str(W/"libhistories.so"))
lib.price_histories.argtypes = [np.ctypeslib.ndpointer(dtype=d, flags="C_CONTIGUOUS")
                               for d in [np.float64,np.int32,np.int32,np.int32,np.float64,np.int32]]

def old_prices():
    # Reproduce the row order of attempt 0052's stored integer dual.
    cert = next(tp.ROOT.glob("attempts/attempt_0052*/work/post-48.npz"))
    obj = np.load(cert)
    q = iter(-obj["le"]/int(obj["scale"]))
    a = np.zeros((K,T))
    for g in range(113):
        k = 2*g
        live = (begin <= k) & (end >= k)
        n = live.sum()
        for t in range(T):
            if n>2*t+1:
                v = next(q)
                if t<T-1:
                    a[k,t] = v
        for v in np.flatnonzero(live):
            if end[v]>=k+2:
                for _ in range(T):
                    next(q)
    for g in range(112):
        k = 2*g+1
        n = ((begin<=k)&(end>=k)).sum()
        for t in range(T):
            if t<T-1 and n>2*t+1:
                a[k,t] = next(q)
            next(q)
    assert next(q,None) is None
    return a

def price(p):
    m = np.zeros(R)
    states = np.zeros((R,K), dtype=np.int32)
    lib.price_histories(np.ascontiguousarray(p).reshape(K,T),begin,end,reads,m,states)
    return m,states

def tier(mask):
    return (mask&-mask).bit_length()

def gap_price(a,b):
    n=(b&~a).bit_count()
    return n*tier(a) if n<2 else tier(a)+min(tier(a),tier(b))

def create_col(r, states):
    occupancy, cost = [], 0
    prior = 0
    for k,v in enumerate(states, int(begin[r])):
        v = int(v)
        b = v
        while b:
            i = tier(b)-1
            occupancy.append(k*T+i)
            b ^= 1<<i
        if prior and k%2 == 0:
            cost += gap_price(prior,v)
        cost += tier(v)*reads[r,k]
        prior = v
    return int(cost), occupancy

def frozen_paths():
    pg, addresses = tp.ea.parse_ir_to_ssa(SOURCE.read_text())
    root = {v:v for v in range(32)}
    locations = {v: v for v in range(32)}
    states = np.zeros((R,K), dtype=np.int32)
    g = 0
    for op in pg.ops:
        if op.code == "copy":
            v = root[op.srcs[0]]
            root[op.dest] = v
            locations[v] = op.dest
            continue
        for k in (2*g,2*g+1):
            if k%2:
                v = 32+g
                root[op.dest] = v
                locations[v] = op.dest
            for v in np.flatnonzero((begin<=k)&(end>=k)):
                a = addresses[locations[v]]
                t = int(np.ceil(np.sqrt(a)))
                states[v,k]=1<<(t-1)
        g += 1
    for v in np.flatnonzero(end==224):
        a = addresses[locations[v]]
        states[v,224]=1<<(int(np.ceil(np.sqrt(a)))-1)
    return states

def run(tag="", cutoff=665):
    start = time.monotonic()
    p = old_prices()
    best,picks = price(p)
    base = frozen_paths()
    incumbent_priced = [create_col(r,base[r,begin[r]:end[r]+1]) for r in range(R)]
    print("frozen cost",sum(c for c,_ in incumbent_priced),flush=True)
    reduced = best - np.array([c+sum(p.ravel()[ix]) for c,ix in incumbent_priced])
    print("warm dual after native pricing",sum(best)-p.ravel()@cap,
          "forks",[(int(r),round(reduced[r],5)) for r in range(R)
                    if any(int(m).bit_count()==2 for m in picks[r])],flush=True)
    np.savez_compressed(W/(tag+"dp_probe.npz"), picks=picks, reduced=reduced)
    cols, keys = [], [set() for _ in range(R)]
    indices, starts, costs = [], [0], []
    def add(r, states):
        key = bytes(np.asarray(states[begin[r]:end[r]+1], dtype=np.uint8))
        if key in keys[r]:
            return False
        keys[r].add(key)
        cost, rows = create_col(r,key)
        indices.append(r)
        indices.extend(a+R for a in rows)
        starts.append(len(indices))
        costs.append(cost)
        cols.append((r,key))
        return True
    for r in range(R):
        add(r,base[r])
        add(r,picks[r])
        for t in range(T):
            add(r,np.full(K,1<<t,dtype=np.int32))
    rng = np.random.default_rng(60)
    for i in range(int(sys.argv[1]) if len(sys.argv)>1 else 200):
        mat = csc_matrix((np.ones(len(indices)),indices,starts),shape=(K*T+R,len(cols)))
        res = linprog(costs,A_eq=mat[:R],b_eq=np.ones(R),A_ub=mat[R:],b_ub=cap,
                      bounds=(0,None),method="highs-ds",options={"threads":1})
        assert res.success,res.message
        p = -res.ineqlin.marginals
        best,picks = price(p)
        bound = sum(best)-p@cap
        new = sum(add(r,picks[r]) for r in range(R) if best[r]<res.eqlin.marginals[r]-1e-7)
        if i%4==0 or not new:
            print(i,"master",round(res.fun,5),"pricing LB",round(bound,5),"columns",len(cols),"new",new,
                  "elapsed",round(time.monotonic()-start,2),flush=True)
        if i<70 and i%3==0:
            for _ in range(3):
                _, alt=price(np.maximum(0,p+rng.uniform(-.04,.04,size=len(p))))
                for r in range(R):
                    add(r,alt[r])
        if i%12==0 or not new:
            np.savez_compressed(W/(tag+"master.npz"),states=np.array(cols,dtype=object),x=res.x,
                                p=p, bound=bound, objective=res.fun)
        if not new or bound>cutoff+.0001 and i>=44:
            break
    np.savez_compressed(W/(tag+"master.npz"),states=np.array(cols,dtype=object),x=res.x,
                        p=p,bound=bound,objective=res.fun)
    if res.fun <cutoff+.9999:
        mat = csc_matrix((np.ones(len(indices)),indices,starts),shape=(K*T+R,len(cols)))
        cut = csc_matrix(np.asarray(costs)[None,:])
        from scipy.sparse import vstack
        m = milp(costs,integrality=np.ones(len(cols)),bounds=Bounds(0,1),
                 constraints=LinearConstraint(vstack((mat,cut)),np.r_[np.ones(R),np.full(K*T+1,-np.inf)],
                                              np.r_[np.ones(R),cap,cutoff]),
                 options={"time_limit":55,"threads":1})
        print("integer master",m.message,m.fun,flush=True)
        if m.x is not None:
            np.savez_compressed(W/(tag+"integer.npz"),states=np.array([x for x,b in zip(cols,m.x) if b>.5],dtype=object))
if __name__=="__main__":
    run()
