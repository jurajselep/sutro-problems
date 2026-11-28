from scan import *
import history as h
import random
import time

rng=random.Random(76)
args=[Path(x) for x in sys.argv[1:]]
prior=set()
for path in [*A.glob('attempt_0069*/work/window*.json'),*A.glob('attempt_0069*/work/shortlist.json')]:
    import json
    prior.update(tuple(row[-1]) for row in json.loads(path.read_text()))
semantic=h.ea.decompile_semantics(h.seed)
arith_lookup={semantic[o.dest]:i for i,o in enumerate(o for o in h.seed.ops if o.code!='copy')}
def order(p):
    sm=ea.decompile_semantics(p)
    return tuple(arith_lookup[sm[o.dest]] for o in p.ops if o.code!='copy')
import ctypes
lib=ctypes.CDLL(str(next(A.glob('attempt_0069*/work/libwindow.so'))))
lib.subset.argtypes=[h.ptr(t) for t in (np.float64,np.int32,np.int32,np.int32,np.int32,np.float64)]
lib.subset.restype=None
pricepool=[h.p0,*[np.load(path) for path in sorted(A.glob('attempt_0069*/work/dual_503*.npy'))[::3]]]
b0,e0,r0=h.model(h.BASE)
values=[h.priced(pp,b0,e0,r0)[0] for pp in pricepool]
charges=[pp@h.CAP for pp in pricepool]
def order_rank(q):
    b,e,r=h.model(q)
    active=np.ascontiguousarray((b!=b0)|(e!=e0)|np.any(r!=r0,axis=1),dtype=np.int32)
    rank=0
    for pp,initial,charge in zip(pricepool,values,charges):
        v=initial.copy()
        lib.subset(pp,b,e,r,active,v)
        rank=max(rank,float(v.sum()-charge))
        if rank>664.00001:
            return rank
    return rank
all_rows=[]
for src in args:
    lines=src.read_text().splitlines()
    rng.shuffle(lines)
    lines.sort(key=lambda x:int(x.split(' ',1)[0]))
    pg,_=ea.parse_ir_to_ssa((W/('frozen.ir' if src.name.startswith('slide0') else 'twin.ir')).read_text())
    if src.name=='wide.dat':
        pg,_=ea.parse_ir_to_ssa((W/'focus4_alloc105_665.ir').read_text())
    all_rows.extend((line,pg.outputs) for line in lines[:1400])
orders={}
for line,outs in all_rows:
    cheap,p=unpack(line,outs)
    q=order(p)
    if q not in prior:
        orders[q]=min(cheap,orders.get(q,999999))
print('new arithmetic orders',len(orders),flush=True)
start=time.monotonic()
candidates=[]
for q,cheap in orders.items():
    rank=order_rank(q)
    if rank<=664.00001:
        candidates.append((rank,cheap,rng.random(),q))
candidates.sort(key=lambda v:(sum(x!=y for x,y in zip(v[3],h.BASE)),-v[0],v[1],v[2]))
print('priced orders',len(orders),'eligible',len(candidates),'best',candidates[0][:2] if candidates else None,
      'seconds',time.monotonic()-start,flush=True)
for i,(price,cheap,_,q) in enumerate(candidates[:75]):
    print('history attempt',i,price,cheap,flush=True)
    h.search(q,76200+i,58)
    if list(W.glob('winner_76*.ir')):
        break
