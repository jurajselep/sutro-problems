"""Price coupled early B-column order and reassociation for two displaced outputs."""
from collections import Counter
from itertools import permutations, product
from pathlib import Path
import sys
from dual import ea
from local import order_ops

W=Path(__file__).resolve().parent

def trial(path, seed):
    pg,_=ea.parse_ir_to_ssa(path.read_text())
    sem=ea.decompile_semantics(pg)
    n=len(pg.ops)
    copies={(k,j):o.dest for o in pg.ops if o.code=='copy'
            for tag,k,j in [sem[o.dest]] if tag=='B'}
    columns={k:sorted((j for kk,j in copies if kk==k),key=lambda j:copies[k,j]) for k in [1,2]}
    result=Counter()
    best=1000
    seen=set()
    for k in (1,2):
        sequence=columns[k]
        # The first stage also prepares the other three A-input locations.
        first,*tail=sequence
        for perm in permutations(tail):
            if tuple(tail)==perm:continue
            for alternative in range(4):
                for cell in range(16):
                    other=4*(cell//4)+perm[(perm.index(cell%4)+1)%3] if cell%4 in perm else -1
                    if other<0:continue
                    ops=list(pg.ops)
                    pr={v:64*v for v in range(32+n)}
                    for j,new_j in zip(tail,perm):
                        delta=64*(copies[k,j]-copies[k,new_j])
                        start=copies[k,new_j]
                        finish=min((v for v in copies.values() if v>start),default=32+n)
                        for v in range(start,finish):
                            if ops[v-32].code=='copy' and v!=start:
                                continue
                            pr[v]+=delta
                    for c in (cell,other):
                        add=[o for o in ops if o.code=='add' and sem[o.dest][1]==c]
                        # Rotate an early completed partial into the tail, or start
                        # its original tree on the two earliest available products.
                        products=[o.dest for o in ops if o.code=='mul' and sem[o.dest][1]==c]
                        products.sort(key=pr.__getitem__)
                        pair=products[:2] if alternative<=1 else [products[0],products[2]]
                        remaining=[v for v in products if v not in pair]
                        v,w,z=(o.dest for o in add)
                        if alternative%2:
                            remaining.reverse()
                        for dest,src in [(v,pair),(w,[v,remaining[0]]),(z,[w,remaining[1]])]:
                            ops[dest-32]=ea.SSAOp('add',dest,tuple(src))
                            pr[dest]=max(pr[u] for u in src)+1
                    q=ea.canonicalize_ssa(ea.SSAProgram(order_ops(ops,pr,pg.outputs),pg.outputs))
                    key=tuple((o.code,*sorted(o.srcs)) for o in q.ops),q.outputs
                    if key in seen:continue
                    seen.add(key)
                    a,score,exact=ea.solve_tier_exact(q,max_tier=8,cutoff=668,time_limit=.25)
                    result[score]+=1
                    if a and score<best:
                        best=score
                        ir=ea.emit_ir_from_ssa(q,a)
                        assert ea.verify_and_score_ir(ir)==score
                        (W/f'columns{seed}.ir').write_text(ir)
                        print('best',score,k,perm,cell,other,alternative,flush=True)
                        if score<665:break
                    if len(seen)%100==0:print('progress',k,len(seen),min(result),flush=True)
                if best<665:break
            if best<665:break
        if best<665:break
    print('final',len(seen),best,dict(result),flush=True)
if __name__=='__main__':
    trial(Path(sys.argv[1]),int(sys.argv[2]))
