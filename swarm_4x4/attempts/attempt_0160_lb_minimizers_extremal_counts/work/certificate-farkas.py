from pathlib import Path
from z3 import *
from itertools import product

old = next(Path('../../attempts').glob('attempt_0137_*/work/cores.py'))
exec(old.read_text().split('cores=[]')[0])
k = Int('k')
for name in ['hrnd4','hrndHall','hread']:
    base.pop(name)
base.update(
    cap=t0+n1+p+q1+n4+m4+q4+e4+r9<=383,
    hfloor=480+5*c<=4*k,
    hcombined4=2*k<=n0+m4+36+2*d+4*p,
    hpaired4=k<=4+m4+n1+d+2*p,
    hclean4=32+2*k<=c+2*(4+m4+n0+d)+4*p,
    hcreate4=28+2*k<=t0+m4+2*p,
    hreserve4=88+2*k<=c+t0+n0+2*m4+2*p,
    hcombined9=2*k<=n0+r9+c+10+2*d+4*p,
    hpaired9=k+22<=r9+c+n1+d+2*p,
    hclean9=76+2*k<=3*c+2*(r9+n0+d)+4*p,
    hcreate9=54+2*k<=t0+r9+c+2*p,
    hreserve9=140+2*k<=3*c+t0+n0+2*r9+2*p,
)
branches = [
    ('hcharge','ha',538+5*c<=2*t0+2*m4+4*p,408+5*c<=2*n0+2*m4+8*p),
    ('hcharge₉','hb',590+3*c<=2*t0+2*r9+4*p,524+3*c<=2*t0+2*r9+2*p),
    ('hcharge4','hd',29+2*k<=t0+m4+2*p,2*k<=n0+m4+36+4*p),
    ('hcreationCharge9','hf',55+2*k<=t0+r9+c+2*p,2*k<=n0+r9+c+10+4*p),
]
nonnegative = [x>=0 for x in [c,n0,n1,n4,m4,q4,t0,p,q1,e4,r9,d,k]]

exec(Path("work/farkas.py").read_text())

def probe(facts):
    s=Solver()
    s.set('core.minimize',True)
    s.add(*nonnegative)
    for name,expr in facts.items():
        s.assert_and_track(expr,name)
    if s.check()==unsat:
        return sorted(map(str,s.unsat_core()))
    return None

def derive(facts, indent, remaining):
    core = probe(facts)
    if core:
        return [indent+'clear * - '+' '.join(core), *farkas({n:facts[n] for n in core}, indent)]
    if not remaining:
        raise RuntimeError(facts)
    hyp,name,a,b = remaining[0]
    lines = [indent+f'rcases {hyp} with {name} | {name}']
    for expr in (a,b):
        chunk=derive(facts|{name:expr},indent+'  ',remaining[1:])
        lines += [indent+'· '+chunk[0].lstrip(),*chunk[1:]]
    return lines

lines=['  apply Classical.byContradiction', '  intro hcap',
       '  have cap : t₀ + (n₁ + prod + q₁) + (n₄ + m₄ + q₄ + e₄) + r₉ ≤ 383 := by omega',
       '  by_cases hp : prod < 40']
for small in (True,False):
    lines += ['  · ' + ('have hs := hstrict hp' if small else 'skip'),
              '    have hq : q₄ = 0 ∨ q₄ = 1 ∨ q₄ = 2 ∨ 3 ≤ q₄ := by omega',
              '    rcases hq with hq | hq | hq | hq']
    for q in range(4):
        facts=base|{'hp':p<40 if small else p>=40,'hq':q4==q if q<3 else q4>=3}
        if small:
            facts['hs']=k>=121
        if q<3:
            lines += ['    · have ho := hoverlap (show q₄ ≤ 2 by omega)',
                      '      have hnew := htwo (show q₄ ≤ 2 by omega)',
                      '      simp [hq, TwoFinalCuts.loss] at ho hnew']
            facts |= {'ho':96<=3*n4+m4+q+2*max(0,q-1),'hnew':[43,42,39][q]<=n4+m4}
        else:
            lines += ['    · skip']
        lines += derive(facts,'      ',branches)
template=Path('work/LowerBound.template').read_text()
template=template.replace('  have hread : 1800 + 13*c ≤ 8*(t₀ + prod) + 6*m₄ := by omega\n','')
Path('work/FarkasLowerBound.lean').write_text(template.replace('  -- INTEGER CERTIFICATE\n  sorry','\n'.join(lines)))
print('All integer branches unsatisfiable. Certificate has',len(lines),'lines.')
