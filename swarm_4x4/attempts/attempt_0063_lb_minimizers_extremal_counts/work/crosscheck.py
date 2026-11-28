from collections import Counter
from itertools import product
from pathlib import Path
from subprocess import check_output
from ortools.sat.python import cp_model

class Counts:
    def __init__(self, cap):
        self.cap = cap
        self.model = cp_model.CpModel()
    def var(self, name, lo=0, hi=None):
        return self.model.new_int_var(lo, self.cap if hi is None else hi, name)
    def add(self, *constraints):
        for constraint in constraints:
            self.model.add(constraint)
    def either(self, first, second):
        branch = self.model.new_bool_var('')
        self.model.add(first).only_enforce_if(branch)
        self.model.add(second).only_enforce_if(~branch)
    def rows(self, projection):
        solver = cp_model.CpSolver()
        solver.parameters.num_workers = 1
        solver.parameters.random_seed = 63
        result = []
        while True:
            status = solver.solve(self.model)
            if status == cp_model.INFEASIBLE:
                return sorted(result)
            assert status == cp_model.OPTIMAL, solver.status_name(status)
            row = tuple(solver.value(v) for v in projection)
            result.append(row)
            self.model.add_forbidden_assignments(projection, [row])

def rust_projection(cap, level):
    x = Counts(cap)
    c,p,n4,m4,t = row = [x.var(s, hi=32 if s=='c' else None) for s in ('c','p','n4','m4','t')]
    n0 = x.var("n0")
    x.add(n0>=32-c)
    n1,q1,q4,e4,r9,r16,r25 = [x.var(s) for s in 'n1 q1 q4 e4 r9 r16 r25'.split()]
    x.add(n1>=31-c,n4>=28-c,2*q1>=p+32,q1>=32,
          t>=n0+2*p+64,t>=n0+3*p+32,2*t+2*m4+4*p>=536+5*c,
          3*n4+m4+4*q4>=95,3*n4+m4+3*q4>=93,e4>=12,e4+q4>=13,
          r9>=34,r16>=20,r25>=7,
          t+n1+p+q1+n4+m4+q4+e4+r9+r16+r25+31<=cap)
    x.either(q4>=3,3*n4+m4+2*q4>=96)
    x.either(2*t+2*m4+4*p>=538+5*c,2*n0+2*m4+8*p>=408+5*c)
    if level:
        m9,n9,e9 = [x.var(s) for s in 'm9 n9 e9'.split()]
        x.add(m9<=m4,n9>=23-c,e9>=7,r9>=m9+n9+e9,
              2*t+2*m9+4*p>=526+5*c,t+m9>=191,t+m4>=196)
        x.either(2*t+2*m9+4*p>=528+5*c,2*n0+2*m9+8*p>=398+5*c)
        if level==2:
            x.add(2*(t+m4+4)>=368+p,2*(t+m9+9)>=368+p)
    return x.rows(row)

def frozen(cap, extra=()):
    x = Counts(cap)
    c = x.var('c',hi=32)
    n0,n1,n4,m4,q4,t,p,q1,e4,r9,r16,r25 = [x.var(s) for s in
        'n0 n1 n4 m4 q4 t p q1 e4 r9 r16 r25'.split()]
    x.add(32<=c+n0,31<=c+n1,28<=c+n4,n0+2*p+64<=t,n0+3*p+32<=t,
          536+5*c<=2*t+2*m4+4*p,p+32<=2*q1,93<=3*n4+m4+3*q4,
          12<=e4,13<=e4+q4,196<=t+m4,34<=r9,20<=r16,7<=r25,
          656+3*c<=2*t+2*n0+4*m4+4*p,756<=2*t+2*n0+4*r9+c+4*p,
          t+n1+p+q1+n4+m4+q4+e4+r9+r16+r25+31<=cap)
    x.either(q4>=3,96<=3*n4+m4+2*q4)
    x.either(538+5*c<=2*t+2*m4+4*p,408+5*c<=2*n0+2*m4+8*p)
    x.either(588+3*c<=2*t+2*r9+4*p,522+3*c<=2*t+2*r9+2*p)
    if 'firstspill' in extra:
        x.add(r25>=8)
    if 'copylink' in extra:
        # Retain the same non-multiplication read budget at all thresholds.
        d,k = x.var('clean'),x.var('addsub')
        x.add(d>=c,d+k>=32,k<=n0)
        for s,ms in [(4,m4),(9,r9+c-30),(16,r16+c-16),(25,r25+c-7)]:
            x.add(608+5*d+2*k<=2*(t+n0)+4*(ms+s)+4*p)
    if 'full' in extra:
        from refined import refine
        refine(x,locals())
    return x.rows([c,n0,n1,n4,m4,q4,t,p,q1,e4,r9,r16,r25])

if __name__ == '__main__':
    caps = range(431,434)
    queries = [*product(caps, range(3)), (434, 2)]
    common = '--exact-tier-one --arrival --operand-charge'
    batch = '\n'.join(f'{cap} {common} {["","--joint-tiers","--copy-charge"][level]}' for cap,level in queries)+'\n'
    counts = list(map(int,check_output(['../../scripts/extremal-scan','batch'],input=batch,text=True).split()))
    for (cap,level),expected in zip(queries,counts,strict=True):
        rows = rust_projection(cap,level)
        print('Rust projection',cap,level,len(rows),expected,flush=True)
        assert len(rows)==expected
        if cap==433:
            Path(f'work/rust_projection_{level}.tsv').write_text('c\tp\tn4\tm4\tt\n'+'\n'.join('\t'.join(map(str,row)) for row in rows)+'\n')
    for cap in (432,433):
        rows=frozen(cap)
        print('Frozen scalar',cap,len(rows),flush=True)
        print(Counter((row[0],row[7],row[5]) for row in rows),flush=True)
        if cap==433:
            Path('work/frozen.tsv').write_text('c\tn0\tn1\tn4\tm4\tq4\tt\tp\tq1\te4\tr9\tr16\tr25\n'+'\n'.join('\t'.join(map(str,row)) for row in rows)+'\n')

    first_spill = frozen(433, ('firstspill',))
    print('Frozen scalar with first spill',433,len(first_spill),flush=True)
    assert not first_spill
    print('Frozen scalar with first spill',434,len(frozen(434, ('firstspill',))),flush=True)
