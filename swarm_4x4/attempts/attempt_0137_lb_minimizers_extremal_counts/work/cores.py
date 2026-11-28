from itertools import product
from z3 import *
c,n0,n1,n4,m4,q4,t0,p,q1,e4,r9,d = Ints('c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d')
I=120+c+(c+3)/4
base={
'hc₀':32<=c+n0,'hc₁':31<=c+n1,'hc₄':28<=c+n4,
'ht':n0+2*p+64<=t0,'hproduct':n0+3*p+32<=t0,
'hcheap':536+5*c<=2*t0+2*m4+4*p,'hq₁':p+32<=2*q1,
'hpaired':528+5*c<=4*(n1+m4+q1)+6*p,'hcut3':93<=3*n4+m4+3*q4,
'he':12<=e4,'hspill':13<=e4+q4,'hmix':196<=t0+m4,'hr₉':34<=r9,
'hcopy₄':656+3*c<=2*t0+2*n0+4*m4+4*p,'hcopy₉':760<=2*t0+2*n0+4*r9+c+4*p,
'hreserve₀':n0+3*p+32+d<=t0,'hreserve₁':p+32+2*d<=2*q1,
'hdual':960+10*c<=4*(n0+m4+36)+16*p+8*d,
'hpair₉':568+c<=4*(r9+n1+d)+8*p,'hhall':264<=2*(m4+n0+d)+4*p,
'hhall₉':316<=2*(r9+c+n0+d)+4*p,'hrnd4':2*I<=n0+m4+36+2*d+4*p,
'hrndHall':32+2*I<=c+2*(4+m4+n0+d)+4*p,
'hread':1800+13*c<=8*(t0+p)+6*m4,
'cap':t0+n1+p+q1+n4+m4+q4+e4+r9<=382,
}
cores=[]
for small,Q,A,B in product((True,False),range(4),range(2),range(2)):
    s=Solver()
    s.set('core.minimize',True)
    s.add(*(x>=0 for x in [c,n0,n1,n4,m4,q4,t0,p,q1,e4,r9,d]))
    s.add(q4==Q if Q<3 else q4>=3, p<40 if small else p>=40)
    facts=base|{'h': [538+5*c<=2*t0+2*m4+4*p,408+5*c<=2*n0+2*m4+8*p][A],
                'h9':[590+3*c<=2*t0+2*r9+4*p,524+3*c<=2*t0+2*r9+2*p][B]}
    if small:
        facts|={'hs₁':242<=n0+m4+36+2*d+4*p,'hs₂':121<=4+m4+n1+d+2*p}
    if Q<3:
        facts|={'ho':96<=3*n4+m4+Q+2*max(0,Q-1),'hnew':[43,42,39][Q]<=n4+m4}
    for k,v in facts.items(): s.assert_and_track(v,k)
    res=s.check()
    if res != unsat:
        print('FAILED',small,Q,A,B,res,s.model())
        continue
    core={str(k) for k in s.unsat_core()}
    cores.append((small,Q,A,B,core,set(facts)-core))
    print(small,Q,A,B,' '.join(sorted(core)),flush=True)
if __name__ == '__main__':
    from pathlib import Path
    source = Path('candidate/lean/Matmul4x4/LowerBound.lean').read_text()
    start = source.index('  by_cases hp : prod < 40')
    stop = source.index('\n/-- Essential products', start)
    tactics = [
        '  apply Classical.byContradiction',
        '  intro hcap',
        '  have cap : t₀ + (n₁ + prod + q₁) + (n₄ + m₄ + q₄ + e₄) + r₉ ≤ 382 := by omega',
        '  by_cases hp : prod < 40',
    ]
    for small in (True, False):
        tactics.append('  · ' + ('obtain ⟨hs₁, hs₂⟩ := hstrict hp' if small else 'skip'))
        tactics += [
            '    have hq : q₄ = 0 ∨ q₄ = 1 ∨ q₄ = 2 ∨ 3 ≤ q₄ := by omega',
            '    rcases hq with hq | hq | hq | hq',
        ]
        for q in range(4):
            if q < 3:
                tactics += ['    · have ho := hoverlap (show q₄ ≤ 2 by omega)',
                            '      have hnew := htwo (show q₄ ≤ 2 by omega)',
                            '      simp [hq, TwoFinalCuts.loss] at ho hnew',
                            '      rcases hcharge with h | h <;> rcases hcharge₉ with h9 | h9']
            else:
                tactics.append('    · rcases hcharge with h | h <;> rcases hcharge₉ with h9 | h9')
            for _,_,_,_,core,_ in [x for x in cores if x[:2] == (small,q)]:
                names = ' '.join(sorted(core - {'cap'}))
                tactics.append(f'      · clear * - hp hq cap {names}; omega')
    fast = source[:start]+'\n'.join(tactics)+'\n'+source[stop:]
    Path('work/fast/Matmul4x4/LowerBound.lean').write_text(fast)
