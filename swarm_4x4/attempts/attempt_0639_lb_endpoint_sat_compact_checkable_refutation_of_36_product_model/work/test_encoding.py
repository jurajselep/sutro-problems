from random import Random
from itertools import product
from pysat.solvers import Solver
from adder import Adder,w
from encode import Encoder
import json,time
rng=Random(639);checks=0;systems=500;t=time.perf_counter()
for i in range(systems):
    box=[]
    for j in range(rng.randint(1,4)):
        low=rng.randint(-2,1);box.append((low,rng.randint(low,3)))
    rows=[]
    for k in range(rng.randint(1,5)):
        coeff={j:a for j in range(len(box)) if (a:=rng.randint(-3,3))}
        lo=rng.randint(-7,5);hi=rng.randint(lo,8);kind=rng.randrange(4)
        rows.append((None if kind==0 else lo,None if kind==1 else lo if kind==2 else hi,coeff))
    for cls in (Encoder,Adder):
        enc=cls(box)
        for lo,hi,co in rows:enc.row(lo,hi,co)
        with Solver(name='g3',bootstrap_with=enc.clauses) as sat:
            for vs in product(*(range(l,h+1) for l,h in box)):
                expect=all((lo is None or lo<=s) and (hi is None or s<=hi) for lo,hi,co in rows for s in [sum(vs[j]*a for j,a in co.items())])
                assumps=[]
                for v,(l,h),bits in zip(vs,box,enc.bits):
                    for k,b in enumerate(bits):
                        truth=(v-l>k) if cls is Encoder else ((v-l)>>k)&1
                        assumps.append(b if truth else -b)
                assert sat.solve(assumptions=assumps)==expect,(i,cls.__name__,rows,box,vs)
                checks+=1
result=dict(random_systems=systems,assignment_encoder_checks=checks,seconds=time.perf_counter()-t)
(w/'encoder-tests.json').write_text(json.dumps(result)+'\n');print(result)
