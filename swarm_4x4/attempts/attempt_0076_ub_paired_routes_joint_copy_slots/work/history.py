"""Price neighboring arithmetic orders against the incumbent's copy-tier dual."""
import ctypes
import itertools
import json
import os
from pathlib import Path
import random
import sys
import time

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import csc_matrix, vstack

W = Path(__file__).resolve().parent
A = W.parent.parent
sys.path.insert(0, str(next(A.glob("attempt_0009*/work"))))
import exact_alloc as ea

N, K, T = 144, 226, 7
CAP = np.tile([1, 3, 5, 7, 9, 11, N], K)
p0 = np.load(next(A.glob("attempt_0060*/work/all_masks_certificate.npz")))["prices"]/1e6
lib = ctypes.CDLL(str(next(A.glob("attempt_0069*/work/liball_masks.so"))))
ptr = lambda dt: np.ctypeslib.ndpointer(dt, flags="C_CONTIGUOUS")
lib.price_masks.argtypes = [ptr(t) for t in (np.float64,np.int32,np.int32,np.int32,np.float64,np.int32)]
lib.price_masks.restype = None
lib.price_integer.argtypes = [ptr(t) for t in (np.int64,np.int32,np.int32,np.int32,np.int64)]+[ctypes.c_int64]
lib.price_integer.restype = None
seed, _ = ea.parse_ir_to_ssa((W/"frozen.ir").read_text())
roots = {r:r for r in range(32)}
basis = []
for op in seed.ops:
    ss = tuple(roots[s] for s in op.srcs)
    roots[op.dest] = ss[0] if op.code=="copy" else 32+len(basis)
    if op.code!="copy":
        basis.append((op.code, ss))
outs = tuple(roots[s] for s in seed.outputs)
BASE = tuple(range(112))
master = np.load(next(A.glob("attempt_0060*/work/full_master.npz")),allow_pickle=True)
previous = [[] for _ in range(N)]
for (r, state), x in zip(master["states"],master["x"]):
    if x>1e-7:
        previous[r].append(state)

def tier(m):
    return (m&-m).bit_length()

def model(order):
    b = np.zeros(N,np.int32)
    e = b.copy()
    reads = np.zeros((N,K),np.int32)
    for g,i in enumerate(order):
        b[32+i]=2*g+2
        for r in basis[i][1]:
            reads[r,2*g+1]+=1
            e[r]=2*g+1
    for r in outs:
        reads[r,-1]+=1
        e[r]=K-1
    return b,e,reads

B0,E0,_ = model(BASE)

def legal(order):
    seen = set(range(32))
    for i in order:
        a,b = basis[i][1]
        if a not in seen or b not in seen:
            return False
        seen.add(32+i)
    return True

def priced(p,b,e,reads):
    minima=np.zeros(N)
    choices=np.zeros((N,K),np.int32)
    lib.price_masks(np.ascontiguousarray(p),b,e,reads,minima,choices)
    return minima, choices

def scan(limit):
    rng=random.Random(69)
    seqs={BASE}
    for i in range(112):
        for j in range(max(0,i-10),min(112,i+11)):
            if i==j:
                continue
            q=list(BASE)
            q.insert(j,q.pop(i))
            if legal(q):
                seqs.add(tuple(q))
    singles=sorted(seqs)
    # Apply a second independent move to locally reordered traces.
    for _ in range(limit):
        q=list(rng.choice(singles))
        i=rng.randrange(112)
        j=max(0,min(111,i+rng.randint(-8,8)))
        q.insert(j,q.pop(i))
        if legal(q):
            seqs.add(tuple(q))
    found=[]
    for q in sorted(seqs):
        b,e,reads=model(q)
        m,states=priced(p0,b,e,reads)
        forks=sum(any(int(s).bit_count()>1 for s in row) for row in states)
        found.append((float(m.sum()-p0@CAP),-forks,q))
    found.sort()
    (W/"shortlist.json").write_text(json.dumps(found))
    print("quick screens",len(found),"single/control",len(singles),"lowest",[(v,-f) for v,f,_ in found[:12]],flush=True)

def transition(old,new):
    missing=new&~old
    if not missing:
        return []
    src=tier(old)
    first=tier(missing)
    n=missing.bit_count()
    actions=[]
    if n < (n-1)*min(src,first):
        actions.append((src,1))
        src=1
        missing&=~1
    while missing:
        t=tier(missing)
        actions.append((src,t))
        src=min(src,t)
        missing^=1<<(t-1)
    return actions

def col(key, b, read):
    cost=0
    rows=[]
    prev=0
    for k,s in enumerate(key,b):
        m=s
        while m:
            t=tier(m)
            rows.append(k*T+t-1)
            m^=1<<(t-1)
        if k%2 and prev:
            cost+=sum(a for a,_ in transition(prev,s))
        cost+=int(read[k])*tier(s)
        prev=s
    return cost,rows

def transfer(state, start, stop, old):
    result=[]
    for k in range(start,stop+1):
        m=state[min(len(state)-1,max(0,k-old))]
        if k==start:
            m&=-m
        elif not k%2:
            m &= result[-1]
            if not m:
                m=result[-1]&-result[-1]
        result.append(m)
    return bytes(result)

def realize(order, selected, variant):
    rng=random.Random(76+variant)
    states=[dict(enumerate(key,b)) for _,key,b in selected]
    ops=[]
    loc={}
    idx=32
    for r in range(32):
        loc[r,tier(states[r][0])]=r
    for g in range(113):
        k=2*g+1
        groups=[]
        for r,s in enumerate(states):
            if k in s and k-1 in s:
                moves=transition(s[k-1],s[k])
                if moves:
                    groups.append((r,moves))
        if variant:
            rng.shuffle(groups)
        for r,moves in groups:
            for a,d in moves:
                ops.append(ea.SSAOp("copy",idx,(loc[r,a],)))
                loc[r,d]=idx
                idx+=1
        if g==112:
            break
        i=order[g]
        code,ss=basis[i]
        ops.append(ea.SSAOp(code,idx,tuple(loc[r,tier(states[r][k])] for r in ss)))
        loc[32+i,tier(states[32+i][k+1])]=idx
        idx+=1
    return ea.canonicalize_ssa(ea.SSAProgram(ops,tuple(loc[r,tier(states[r][K-1])] for r in outs)))

def search(order, label, iterations, cutoff=664):
    b,e,reads=model(order)
    inds,starts,costs,cols=[],[0],[],[]
    keys=[set() for _ in range(N)]
    def add(r,key):
        key=bytes(key)
        if key in keys[r]:
            return
        keys[r].add(key)
        cost,rows=col(key,int(b[r]),reads[r])
        inds.append(r)
        inds.extend(N+x for x in rows)
        starts.append(len(inds))
        costs.append(cost)
        cols.append((r,key,int(b[r])))
    def add_picks(picks):
        for r in range(N):
            add(r,bytes(picks[r,b[r]:e[r]+1].astype(np.uint8)))
    init, picks=priced(p0,b,e,reads)
    add_picks(picks)
    for r in range(N):
        for t in range(T):
            add(r,bytes([1<<t])*(e[r]-b[r]+1))
        for state in previous[r]:
            add(r,transfer(state,int(b[r]),int(e[r]),int(B0[r])))
    rng=np.random.default_rng(76+label)
    start=time.monotonic()
    bound=0
    for it in range(iterations):
        mat=csc_matrix((np.ones(len(inds)),inds,starts),shape=(N+K*T,len(cols)))
        lp=linprog(costs,A_eq=mat[:N],b_eq=np.ones(N),A_ub=mat[N:],b_ub=CAP,
                   method="highs-ds",options={"threads":1})
        assert lp.success,lp.message
        p=-lp.ineqlin.marginals
        v,picks=priced(p,b,e,reads)
        bound=max(bound,float(v.sum()-p@CAP))
        if bound>cutoff+0.00001 or lp.fun-v.sum()+p@CAP<1e-7 or it+1==iterations:
            break
        add_picks(picks)
        if it%4==0:
            _,alt=priced(np.maximum(0,p+rng.uniform(-.03,.03,len(p))),b,e,reads)
            add_picks(alt)
    if label>=40000:
        np.save(W/f"dual_{label}.npy", p)
    print("master",label,"iterations",it+1,"lower",round(bound,5),"restricted",round(lp.fun,5),
          "seconds",round(time.monotonic()-start,2),flush=True)
    if bound>cutoff+0.00001 or lp.fun>cutoff+0.00001:
        return
    integ=milp(costs,integrality=np.ones(len(cols)),bounds=Bounds(0,1),
               constraints=LinearConstraint(vstack((mat,csc_matrix([costs]))),
               np.r_[np.ones(N),np.full(K*T+1,-np.inf)], np.r_[np.ones(N),CAP,cutoff]),
               options={"time_limit":3,"threads":1})
    print("integer",label,integ.status,integ.fun,flush=True)
    if integ.x is None:
        return
    selected=sorted(c for c,x in zip(cols,integ.x) if x>.5)
    seen=set()
    for variant in range(32):
        prog=realize(order,selected,variant)
        sig=tuple(prog.ops),prog.outputs
        if sig in seen:
            continue
        seen.add(sig)
        ass,cost,opt=ea.solve_tier_exact(prog,max_tier=8,time_limit=2)
        print("allocation",label,variant,cost,opt,bool(ass),flush=True)
        if ass and cost<=cutoff:
            ir=ea.emit_ir_from_ssa(prog,ass)
            assert ea.verify_and_score_ir(ir)==cost
            (W/f"winner_{label}.ir").write_text(ir)
            print("WITNESS", label,cost,flush=True)
            return

if __name__=="__main__":
    if sys.argv[1]=="scan":
        scan(int(sys.argv[2]))
    elif sys.argv[1]=="control":
        b,e,reads=model(BASE)
        p=np.rint(p0*1e6).astype(np.int64)
        v=np.zeros(N,np.int64)
        lib.price_integer(p,b,e,reads,v,1000000)
        print("fixed-order integer bound",v.sum()-p@CAP,"/ 1000000",flush=True)
        ass,cost,opt=ea.solve_tier_exact(seed,max_tier=8,time_limit=10)
        assert opt and ea.verify_and_score_ir(ea.emit_ir_from_ssa(seed,ass))==cost
        print("control allocation",cost,opt,flush=True)
    else:
        rows=json.loads((W/"shortlist.json").read_text())
        for label in range(int(sys.argv[1]),min(len(rows),int(sys.argv[2])),int(sys.argv[3])):
            search(rows[label][2],label,int(sys.argv[4]))
