"""Exact order encoding of bounded integer linear inequalities using shared Boolean decision diagrams."""
from functools import lru_cache
from pathlib import Path
import json,sys,time
w=Path(__file__).resolve().parent
attempts=w.parents[1]
sys.path.insert(0,str(next(attempts.glob('attempt_0633*/work'))))
from propagate import model,inventory,propagate,sparse
class Encoder:
    def __init__(self,box):
        self.clauses=[[1]];self.top=1;self.gates={};self.bits=[];self.box=box
        for lo,hi in box:
            levels=[]
            for _ in range(lo,hi):
                self.top+=1;levels.append(self.top)
                if len(levels)>1:self.clauses.append([-levels[-1],levels[-2]])
            self.bits.append(levels)
    def select(self,x,yes,no):
        if yes==no:return yes
        if (yes,no)==(1,-1):return x
        if (yes,no)==(-1,1):return -x
        if x<0:return self.select(-x,no,yes)
        if yes<0:return -self.select(x,-yes,-no)
        key=x,yes,no
        if key in self.gates:return self.gates[key]
        self.top+=1;g=self.top;self.gates[key]=g
        for c in [[-x,-yes,g],[-x,yes,-g],[x,-no,g],[x,no,-g]]:
            if 1 in c or any(-a in c for a in c):continue
            self.clauses.append([a for a in c if a!=-1])
        return g
    def row(self,lo,hi,terms):
        base=0;coeffs=[]
        for j,a in terms.items():
            low,high=self.box[j];bits=self.bits[j]
            if a>0:
                base+=a*low;coeffs.extend((a,b) for b in bits)
            else:
                base+=a*high;coeffs.extend((-a,-b) for b in reversed(bits))
        coeffs.sort(key=lambda t:(-t[0],abs(t[1])));total=sum(a for a,_ in coeffs)
        def bound(limit,negate):
            if limit<0:self.clauses.append([]);return
            if limit>=total:return
            complement=limit>total//2
            if complement:limit=total-limit-1;negate=not negate
            data=[(a,-v if negate else v) for a,v in coeffs]
            level=[1]*(limit+1);remaining=0
            for weight,x in reversed(data):
                remaining+=weight
                level=[self.select(x,-1 if left<weight else level[left-weight],level[left])
                       if left<remaining else 1 for left in range(limit+1)]
            bit=-level[limit] if complement else level[limit]
            if bit!=1:self.clauses.append([] if bit==-1 else [bit])
        if lo is not None:bound(total-(lo-base),True)
        if hi is not None:bound(hi-base,False)
def main(tag):
    case=[36,51,0,1738,0,0,30,21,[]]
    rows,box,_=model(case,inventory(case),False)
    if tag=='parity':rows,box,_=propagate(sparse(rows),box,True)
    elif tag=='project':
        data=json.loads(next(attempts.glob('attempt_0638*/work/projection-0-0.json')).read_text())
        rows=[(l,h,dict(c)) for l,h,c in data['rows']];box=data['box']
    start=time.perf_counter();enc=Encoder(box)
    for lo,hi,r in rows:enc.row(lo,hi,r)
    target=w/f'{tag}.cnf'
    with target.open('w') as f:
        print('p cnf',enc.top,len(enc.clauses),file=f)
        for clause in enc.clauses:print(*clause,0,file=f)
    print(json.dumps(dict(tag=tag,variables=enc.top,clauses=len(enc.clauses),elapsed=time.perf_counter()-start,bytes=target.stat().st_size)),flush=True)
if __name__=='__main__':main(sys.argv[1])
