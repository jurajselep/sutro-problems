"""Certify endpoint integer models by weighted inequalities and exhaustive integer splits."""
from collections import Counter,defaultdict
from fractions import Fraction
from functools import reduce
from pathlib import Path
from math import gcd,lcm,floor
from time import monotonic
import inspect,json,sys
import numpy as np
from scipy.optimize._highspy._core import _Highs, HighsModelStatus
work=Path(__file__).resolve().parent
prior=next(work.parents[1].glob('attempt_0609*/work'))
sys.path.insert(0,str(prior))
import general
base=inspect.getsource(general.solve).split('    solver=cp_model.CpSolver()')[0]
# NearEdgeBudget.on_actual_rows applies to every failed selected leaf,
# including a degree-two vertex with exactly one selected incident end.
base=base.replace('m.add(rank>=16+lf)','m.add(rank>=16+lf+pf)')
base=base.replace('    for f in F:', '    exc_indices={}\n    for f in F:').replace('        total=res[f]', '        if extra:exc_indices[f]=[z.index for z in extra]\n        total=res[f]')
base+='    return m.proto, {name:list(x.index for x in group.values()) for name,group in [("L",ls),("Y",ys),("E",es),("N",ns)]} | {"br":[{a:z.index for a,z in r.items()} for r in br],"exc":exc_indices}\n'
scope=dict(vars(general));exec(base,scope);build=scope['solve']
INF=2**60

def data(case,spectrum):
    proto,roles=build(case,*spectrum)
    box=[list(map(int,v.domain)) for v in proto.variables]
    rows=[]
    for c in proto.constraints:
        assert not c.enforcement_literal
        if c.has_linear():
            q=c.linear
            lo,hi=map(int,q.domain)
            rows.append([None if lo < -INF else lo,None if hi>INF else hi,dict(zip(map(int,q.vars),map(int,q.coeffs)))])
        else:
            assert c.has_lin_max()
            # Convex envelope of y=max(0,x-2), for the exact declared x box.
            q=c.lin_max
            assert len(q.target.vars)==1 and list(q.target.coeffs)==[1] and q.target.offset==0
            nz,=[a for a in q.exprs if len(a.vars)]
            assert len(q.exprs)==2 and not next(a for a in q.exprs if not len(a.vars)).offset
            assert list(nz.coeffs)==[1] and nz.offset==-2
            y=q.target.vars[0];x=nz.vars[0];lo,hi=box[x]
            assert lo<=2<=hi
            rows.append([-2,None,{y:1,x:-1}])
            rows.append([None,-lo*(hi-2),{y:hi-lo,x:-(hi-2)}])
    from basis_hull import append
    append(case,roles,rows,box)
    return rows,box,roles

def checked(rows,box,weights):
    coeff=defaultdict(int);rhs=0
    for i,w in weights:
        lo,hi,row=rows[i];b=lo if w>0 else hi
        if b is None:return False
        rhs+=b*w
        for j,v in row.items():coeff[j]+=w*v
    upper=sum(v*box[j][int(v>0)] for j,v in coeff.items())
    return rhs>upper

class Proof:
    def __init__(self,rows,box,roles):
        self.rows=rows;self.box=[a[:] for a in box];self.roles=roles
        s=self.solver=_Highs()
        s.setOptionValue('output_flag',False);s.setOptionValue('threads',1)
        s.setOptionValue('presolve','off')
        s.addVars(len(box),[x[0] for x in box],[x[1] for x in box])
        for lo,hi,a in rows:s.addRow(-1e30 if lo is None else lo,1e30 if hi is None else hi,len(a),list(a.keys()),list(a.values()))
        self.nodes=0
    def cut(self,ray):
        terms=[(i,float(x)) for i,x in enumerate(ray) if abs(x)>1e-10]
        assert terms
        norm=max(abs(x) for i,x in terms)
        fs=[(i,Fraction(x/norm).limit_denominator(20000)) for i,x in terms]
        den=lcm(*(r.denominator for i,r in fs))
        choices=[[(i,int(den*r)) for i,r in fs]] if den.bit_length()<300 else []
        choices.extend([[(i,round(x/norm*k)) for i,x in terms] for k in (10**5,10**8,10**12)])
        for ws in choices:
            ws=[(i,z) for i,z in ws if z];g=reduce(gcd,(abs(x) for _,x in ws))
            ws=[[i,z//g] for i,z in ws]
            if checked(self.rows,self.box,ws):return ws
        raise ValueError('Could not reconstruct separating ray')
    def node(self,limit):
        self.nodes+=1
        if self.nodes>limit:return None
        s=self.solver
        s.run();st=s.getModelStatus()
        if st==HighsModelStatus.kInfeasible:
            _,valid,ray=s.getDualRay()
            assert valid
            return dict(cut=self.cut(ray))
        assert st==HighsModelStatus.kOptimal,st
        vals=s.getSolution().col_value
        fractional=[j for j,v in enumerate(vals) if abs(v-round(v))>1e-6]
        if not fractional:return None
        def key(j):
            lo,hi=self.box[j]
            return (int(hi-lo==1),int(j in self.roles['L']),int(j in self.roles['N']),-abs(vals[j]-floor(vals[j])-0.5))
        j=max(fractional,key=key);u=floor(vals[j]);lo,hi=self.box[j];subs=[]
        for v,w in ((lo,u),(u+1,hi)):
            self.box[j]=[v,w];s.changeColBounds(j,v,w)
            sub=self.node(limit)
            self.box[j]=[lo,hi];s.changeColBounds(j,lo,hi)
            if sub is None:return None
            subs.append(sub)
        return dict(split=[j,u],children=subs)

def verify(rows,box,proof):
    if 'cut' in proof:
        assert checked(rows,box,proof['cut'])
        return
    j,u=proof['split'];lo,hi=box[j];assert lo<=u<hi
    assert len(proof['children'])==2
    for (v,w),child in zip(((lo,u),(u+1,hi)),proof['children']):
        box[j]=[v,w];verify(rows,box,child)
    box[j]=[lo,hi]

def run(budget,tag):
    source=prior/'near-survive.jsonl'
    seen=set()
    for f in work.glob('proofs-*.jsonl'):
        if f.name=='proofs-'+tag+'.jsonl':continue
        for y in map(json.loads,f.read_text().splitlines()):seen.add(tuple(y['case'][:-1])+tuple(y['case'][-1]))
    for case,spectra in map(json.loads,source.read_text().splitlines()):
        if not case[-1] or tuple(case[:-1])+tuple(case[-1]) in seen:continue
        assert len(spectra)==1
        st=monotonic();rows,box,roles=data(case,spectra[0]);solver=Proof(rows,box,roles)
        proof=solver.node(budget)
        if proof:
            verify(rows,box,proof)
            with (work/('proofs-'+tag+'.jsonl')).open('a') as fh:fh.write(json.dumps(dict(case=case,proof=proof),separators=(',',':'))+'\n')
        with (work/('stats-'+tag+'.jsonl')).open('a') as fh:
            fh.write(json.dumps(dict(case=case,proved=bool(proof),nodes=solver.nodes,seconds=round(monotonic()-st,3)))+'\n')
        print(case[3:6],bool(proof),solver.nodes,flush=True)
if __name__=='__main__':run(int(sys.argv[1]),sys.argv[2])
