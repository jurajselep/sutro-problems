"""Use proof-trimmed input clauses to remove unnecessary endpoint row assertions."""
from adder import Adder,model,inventory,w
from pysat.solvers import Solver
import json,time
class Marked(Adder):
    def __init__(self,box):
        self.in_gate=False;self.marks=[];super().__init__(box)
    def gate(self,*args):
        old=self.in_gate;self.in_gate=True
        try:return super().gate(*args)
        finally:self.in_gate=old
    def clause(self,*args):
        n=len(self.clauses);super().clause(*args)
        if not self.in_gate and len(self.clauses)>n:self.marks.append(n+1)
def inputs(path,limit):
    data=path.read_bytes();at=0;used=set()
    def varint():
        nonlocal at
        total=0;shift=0
        while True:
            b=data[at];at+=1;total|=(b&127)<<shift
            if b<128:return total
            shift+=7
    while at<len(data):
        tag=data[at];at+=1
        if tag==100:
            while varint():pass
            continue
        assert tag==97
        _=varint()
        while varint():pass
        while (v:=varint()):
            if v>>1<=limit:used.add(v>>1)
    return used
def write(name,rows,box,indices):
    e=Adder(box)
    for k in indices:e.row(*rows[k])
    with (w/f'{name}.cnf').open('w') as f:
        print('p cnf',e.top,len(e.clauses),file=f)
        for c in e.clauses:print(*c,0,file=f)
    (w/f'{name}-rows.json').write_text(json.dumps(indices)+'\n')
    print(name,len(indices),len(e.clauses),flush=True)
def main():
    case=[36,51,0,1738,0,0,30,21,[]];rows,box,_=model(case,inventory(case),False)
    e=Marked(box);units=[]
    for row in rows:e.marks=[];e.row(*row);units.append(e.marks[:])
    used=inputs(w/'add-raw-trim.lrat',len(e.clauses))
    selected=[k for k,m in enumerate(units) if any(id in used for id in m)]
    write('core',rows,box,selected)
    # Rows have activation literals on their assertions; all adder gates still represent total functions.
    for k,m in enumerate(units):
        for cid in m:e.clauses[cid-1].append(-(e.top+1+k))
    with Solver(name='cadical195',bootstrap_with=e.clauses) as sat:
        def solve(ks):
            sat.conf_budget(4500)
            return sat.solve_limited(assumptions=[e.top+1+k for k in ks])
        t=time.perf_counter();tried=0;retired=0
        for step in [12,5,2,1]:
            for i in range(len(selected)-1,-1,-step):
                if time.perf_counter()-t>75:break
                test=selected[:max(0,i-step+1)]+selected[i+1:]
                if solve(test) is False:
                    retired+=len(selected)-len(test);selected=test
                tried+=1
        write('reduced',rows,box,selected)
        print('probes',tried,'removed',retired,'seconds',time.perf_counter()-t,flush=True)
if __name__=='__main__':main()
