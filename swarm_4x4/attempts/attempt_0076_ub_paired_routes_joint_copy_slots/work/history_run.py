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
def order_rank(q):
    b,e,r=h.model(q)
    return max(float(h.priced(pp,b,e,r)[0].sum()-pp@h.CAP) for pp in pricepool)
pricepool=[h.p0,*[np.load(path) for path in sorted(A.glob('attempt_0069*/work/dual_503*.npy'))[::4]]]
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
candidates.sort()
print('priced orders',len(orders),'eligible',len(candidates),'best',candidates[0][:2] if candidates else None,
      'seconds',time.monotonic()-start,flush=True)
for i,(price,cheap,_,q) in enumerate(candidates[:75]):
    print('history attempt',i,price,cheap,flush=True)
    h.search(q,76000+i,58)
    if list(W.glob('winner_76*.ir')):
        break
