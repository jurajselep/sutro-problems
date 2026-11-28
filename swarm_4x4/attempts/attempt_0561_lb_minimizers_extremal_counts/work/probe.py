from pathlib import Path
import runpy
from z3 import *

WORK = Path(__file__).resolve().parent
ATTEMPTS = WORK.parents[1]
prior = runpy.run_path(str(next(ATTEMPTS.glob("attempt_0530_*/work/join_probe.py"))))
globals().update({k: prior[k] for k in ('c','n0','n1','n4','m','q','t','p','q1','e','r','d','distinct','clean','mixed','add_slots','r16','r25')})
D=distinct
base = prior['base']
pins = prior['profile_constraints']
H,g = prior['counts']['H'], prior['counts']['g']
read = {s: Int(f'r{s}') for s in (9,16,25)}
read.update({9:r,16:r16,25:r25})
rows = {}
raw=[]
ns, ms, qs, es = ({s: Int(f'{label}{s}') for s in read} for label in 'nmqe')
def add(name, lo, hi):
    rows[name] = (simplify(hi-lo, arith_lhs=True), hi >= lo)
for s, R in read.items():
    N,M,Q,E = ns[s],ms[s],qs[s],es[s]
    add(f'split{s}', R, N+M+Q+E)
    add(f'sum{s}', N+M+Q+E, R)
    add(f'touch{s}', 32-s, c+N)
    add(f'nonq{s}', 0, Q)
    add(f'none{s}', max(16-s,0), E)
    add(f'nonm{s}', 0, M)
    if s<=16:
        add(f'exitspill{s}', 17-s, Q+E)
    raw.append(Or(M+t+s+2*p >= 2*H+33, n0+M+32+s+4*p>=2*H))
    add(f'paired{s}', H, s+M+n1+d+2*p)
    add(f'combined{s}', 2*H, n0+M+32+s+2*d+4*p)
    add(f'hall{s}', 32+2*H, c+2*(s+M+n0+d)+4*p)
    add(f'createHall{s}', 96+2*H, c+t+n0+2*(M+s)+2*p)
    add(f'create{s}', 2*H+64, t+M+32+s+2*p)
    add(f'mixing{s}', 200, t+M+s)
    add(f'cover{s}', D, s+M+n1+d)
    add(f'twoCover{s}', 2*D, n0+M+32+s+2*d)
    add(f'monoM{s}', M, m if s==9 else ms[9 if s==16 else 16])
    add(f'monoN{s}', N, n4 if s==9 else ns[9 if s==16 else 16])
    add(f'monoQ{s}', Q, q if s==9 else qs[9 if s==16 else 16])
    add(f'monoE{s}', E, e if s==9 else es[9 if s==16 else 16])
def min_dim_lw(required):
    return [0, 8, 12, 16, 16, 20, 20, 24, 24, 24, 28, 28, 28, 32, 32, 32, 32][required]


def two_segment_floor(S, quadratic):
    floors = []
    for k in range(17):
        first = max(0, min_dim_lw(k)-S)
        second = min(max(0, min_dim_lw(max(0, 16-k-effective))+effective-S-quadratic)
                     for effective in range(S+quadratic+1))
        floors.append(first+second+2*(32-S))
    return max(floors)


two_seg = []
for S, N, M, Q in ((4, n4, m, q), *((s, ns[s], ms[s], qs[s]) for s in read)):
    two_seg += [Implies(Q==k, 3*N+M >= two_segment_floor(S,k)) for k in range(8)]

# Exact incidence on the four branches being tested.
base = [b for b in base if not eq(b, r25==10)]
raw += [H==122, g==0, r25>=10]
def solver(prof, cap, full):
    slv = Solver()
    slv.add(*base,pins(prof)[0],*pins(prof)[1:],16+15+n1+n4+m+q+t+p+q1+e+r+r16+r25<=cap)
    slv.add(r25>=10)
    if full:
        slv.add(*raw,*(a for _,a in rows.values()))
    return slv

if __name__=='__main__':
    for full in (False,True):
        for cap in (447,448):
            print('raw tier inequalities', full, 'cap', cap,flush=True)
            for prof in prior['profiles']:
                slv = solver(prof,cap,full)
                result=slv.check()
                print(prof,result,flush=True)
                if result==sat:
                    print([(str(v),slv.model().eval(v)) for v in (c,n0,n1,n4,m,q,t,p,q1,e,r,r16,r25,d,H,g,D,clean,mixed,add_slots,*ms.values(),*ns.values(),*qs.values(),*es.values())],flush=True)
