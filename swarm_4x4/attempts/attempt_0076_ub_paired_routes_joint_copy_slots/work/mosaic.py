from scan import *
import collections
import ctypes
import difflib
import itertools
import random
from scipy.sparse import coo_matrix

lib=ctypes.CDLL(str(next(A.glob('attempt_0069*/work/libinterval.so'))))
lib.bound_intervals.argtypes=[np.ctypeslib.ndpointer(np.int32,flags='C_CONTIGUOUS'),
                             ctypes.c_int,np.ctypeslib.ndpointer(np.int64,flags='C_CONTIGUOUS')]
lib.bound_intervals.restype=ctypes.c_int64
prices=[]
for line in (W/'robust.duals').read_text().splitlines()[1:]:
    slots,*pp=map(int,line.split())
    if not slots:
        a=np.array(pp,np.int64).reshape(-1,7)
        prices.append((0,np.vstack([np.zeros((1,7),np.int64),np.cumsum(a*1000,axis=0)]),int(a.sum(axis=0)@np.array([1,3,5,7,9,11,144]))*1000))
    elif slots==138:
        a=np.array(pp,np.int64).reshape(-1,7)
        prices.append((slots,np.vstack([np.zeros((1,7),np.int64),np.cumsum(a*1000,axis=0)]),int(a.sum(axis=0)@np.array([1,3,5,7,9,11,144]))*1000))

def normalized(p):
    sem=ea.decompile_semantics(p)
    seen=collections.defaultdict(int)
    labels={v:(tag,0) for v,tag in sem.items() if v<32}
    plan=[]
    for o in p.ops:
        tag=sem[o.dest]
        rank=seen[tag]
        seen[tag]+=1
        key=(tag,rank+int(o.dest>=32 and tag[0]!='C'))
        labels[o.dest]=key
        plan.append((o.code,key,tuple(sorted(labels[v] for v in o.srcs))))
    return plan,tuple(labels[v] for v in p.outputs),{labels[v]:v for v in range(32)}

base,outs,inputs=normalized(ea.parse_ir_to_ssa((W/'twin.ir').read_text())[0])
seen=set()
rng=random.Random(76)
def signature(pg):
    return tuple((o.code,tuple(sorted(o.srcs))) for o in pg.ops),pg.outputs

def build(path):
    return normalized(ea.parse_ir_to_ssa(path.read_text())[0])[0]

def price(ops):
    values=inputs.copy()
    raw=[]
    for i,(code,key,ss) in enumerate(ops,32):
        if any(v not in values for v in ss) or key in values:
            return
        values[key]=i
        raw.append(ea.SSAOp(code,i,tuple(values[v] for v in ss)))
    if any(x not in values for x in outs):
        return
    p=ea.SSAProgram(raw,tuple(values[v] for v in outs))
    sig=signature(p)
    if sig in seen:
        return
    seen.add(sig)
    b=[0]*32
    e=[1]*32
    w=[0]*(len(raw)+32)
    for i,op in enumerate(raw,1):
        b.append(i)
        e.append(i)
        for a in op.srcs:
            e[a]=i
            w[a]+=1
    for a in p.outputs:
        e[a]=len(raw)+1
        w[a]+=1
    if not all(w):
        return
    by_tag=collections.defaultdict(list)
    fork=False
    for i,(_,key,_) in enumerate(ops,32):
        if any(b[i]<e[v] for v in by_tag[key[0]]):
            fork=True
        initial=inputs.get((key[0],0))
        if initial is not None and b[i]<e[initial]:
            fork=True
        by_tag[key[0]].append(i)
    if not fork:
        return
    cuts=[0,*itertools.chain.from_iterable((i,i+1) for i,op in enumerate(raw) if op.code!='copy'),len(raw)]
    physical=np.column_stack((b,e,w)).astype(np.int32)
    coarse=np.column_stack((np.searchsorted(cuts,b),np.searchsorted(cuts,e),w)).astype(np.int32)
    lb=0
    for slots, pref, charge in prices:
        if slots and len(raw)!=slots:
            continue
        iv=physical if slots else coarse
        lb=max(lb,lib.bound_intervals(iv,len(b),pref)-charge)
        if lb>665000000:
            return
    delta=sum(a!=b for a,b in zip(base,ops))
    return lb+170000*delta,lb,rng.random(),p

def compatible(a,b):
    return a[1]<b[0] or b[1]<a[0]

def combine(patches):
    copy=base.copy()
    for lo,hi,ops in sorted(patches,reverse=True):
        copy[lo:hi]=ops
    return copy

blocks=set()
for path in sorted(W.glob('*665.ir')):
    other=build(path)
    patch=difflib.SequenceMatcher(None,base,other,autojunk=False).get_opcodes()
    for _,lo,hi,j,k in (p for p in patch if p[0]!='equal'):
        blocks.add((lo,hi,tuple(other[j:k])))
blocks=sorted(blocks)
print('edit blocks',len(blocks),flush=True)
short=[]
valid=0
for n in (2,3):
    for patches in itertools.combinations(blocks,n):
        if not all(compatible(*pair) for pair in itertools.combinations(patches,2)):
            continue
        if n==3 and rng.randrange(8):
            continue
        valid+=1
        f=price(combine(patches))
        if f is not None:
            short.append(f)
print('patch products',valid,'distinct',len(seen),'shortlist',len(short),flush=True)
for i,(_,rank,_,p) in enumerate(sorted(short)[:420]):
    sol,cost,exact=ea.solve_tier_exact(p,max_tier=8,time_limit=1)
    print('allocation',i,rank,cost,exact,bool(sol),flush=True)
    if sol and cost<=665:
        ir=ea.emit_ir_from_ssa(p,sol)
        assert ea.verify_and_score_ir(ir)==cost
        (W/f'mosaic_{i}_{cost}.ir').write_text(ir)
        if cost<665:
            break
