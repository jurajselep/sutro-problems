"""Emit kernel-checkable integer proofs for the 32 disjunctive cases."""
from generate import base,groups,result
import lp
from itertools import product
from pathlib import Path
root=Path('candidate/lean/Matmul4x4/Proofs')
names=lp.names
prefix='import Matmul4x4.Proofs.TwoFinalCuts\n\nset_option linter.unusedVariables false\nset_option maxHeartbeats 8000000\nnamespace Matmul4x4.Proofs.SurplusCounts\n\n'
con=lambda v:'0 ≤ '+lp.expr(v)
blocks=[]
heads=[]
def emit(t,keys,depth,used):
    if t[0]==0:
        terms=[(keys[i],k) for i,k in t[1]]
        used.update(k for k,_ in terms)
        return ['have neg := '+lp.cert_term(terms),'omega']
    _,j,v,low,high=t
    x=lp.variables[j]
    out=[f'by_cases split : {names[j]} ≤ {v}']
    for val,sub in [(v-x,low),(x-v-1,high)]:
        n='branch'+str(depth)
        out.append(f'· have {n} : {con(val)} := by omega')
        out.extend('  '+l for l in emit(sub,[n]+keys,depth+1,used))
    return out
for ix in product(*[range(len(opts)) for opts in groups]):
    row=base.copy()
    index=''.join(map(str,ix))
    for opts,i in zip(groups,ix): row.update(opts[i])
    used=set()
    body=emit(result[index],list(row),0,used)
    req=[k for k in row if k in used]
    n='case'+index
    heads.append((n,req))
    binds=' '.join(f'({k} : {con(row[k])})' for k in req)
    blocks.append(f'private theorem {n} ({" ".join(names)} : Int)\n    {binds} : False := by\n  '+'\n  '.join(body)+'\n')
used=set(k for _,rs in heads for k in rs)
initial={k:r for k,r in base.items() if k in used}
print('used initial',list(initial))
def alternatives(opts):
    return ' ∨ '.join('('+' ∧ '.join(con(e) for e in d.values())+')' for d in opts)
ref='private theorem refute ('+' '.join(names)+' : Int)\n'+''.join(f'    ({k} : {con(r)})\n' for k,r in initial.items())
ref+=''.join(f'    (alt{i} : {alternatives(opts)})\n' for i,opts in enumerate(groups))+'    : False := by\n'
for i,opts in enumerate(groups):
    ref+=('  ' if i==0 else '  all_goals ')+f'rcases alt{i} with '+' | '.join('⟨'+','.join(d)+'⟩' if len(d)>1 else next(iter(d)) for d in opts)+'\n'
for n,req in heads:ref+='  · exact '+n+' '+' '.join(names+req)+'\n'
natnames='c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ r₉ d H G'.split()
def natcon(row):
    sides=[]
    for sign in [-1,1]:
        terms=[]
        for v,a in zip(natnames+[''],row):
            a*=sign
            if a>0:terms.append(v if v and a==1 else str(a)+('*'+v if v else ''))
        sides.append(' + '.join(terms) or '0')
    return ' ≤ '.join(sides)
# Show the easier natural inequalities at the program proof boundary.
natural='theorem counts ('+' '.join(natnames)+' : Nat)\n'
for k,r in initial.items():
    if k.startswith('z'):continue
    natural+=f'    ({k} : {natcon(r)})\n'
natural+='    (overlap : q₄ ≤ 2 → 96 ≤ 3*n₄+m₄+q₄+2*(q₄-1))\n    (finals : q₄ ≤ 2 → TwoFinalCuts.loss q₄ ≤ n₄+m₄)\n'
for i,opts in enumerate(groups[1:]):
    natural+=f'    (alt{i+1} : '+' ∨ '.join('('+natcon(next(iter(d.values())))+')' for d in opts)+')\n'
natural+='    : False := by\n  apply refute '+' '.join(f'({n} : Int)' for n in natnames)+'\n'
premises=[k for k in initial if not k.startswith('z')]+['overlap','finals','alt1','alt2','alt3','alt4']
def drop(*keep):
    return 'clear '+' '.join(k for k in premises if k not in keep)
for k in initial:natural+='  · '+drop(k)+'\n    omega -splitDisjunctions\n'
natural+='''  · by_cases hq : q₄ ≤ 2
    · have hv := overlap hq
      have hf := finals hq
      have hc : q₄ = 0 ∨ q₄ = 1 ∨ q₄ = 2 := by omega
      rcases hc with rfl | rfl | rfl
      · apply Or.inl
        simp [TwoFinalCuts.loss] at hf
        exact ⟨by omega, by omega, by omega, by omega⟩
      · apply Or.inr ∘ Or.inl
        simp [TwoFinalCuts.loss] at hf
        exact ⟨by omega, by omega, by omega, by omega⟩
      · apply Or.inr ∘ Or.inr ∘ Or.inl
        simp [TwoFinalCuts.loss] at hf
        exact ⟨by omega, by omega, by omega, by omega⟩
    · exact Or.inr (Or.inr (Or.inr (by omega)))
'''
for i in range(1,len(groups)):
    natural+=f'  · rcases alt{i} with h | h\n    · exact Or.inl (by omega -splitDisjunctions)\n    · exact Or.inr (by omega -splitDisjunctions)\n'
natural=natural.replace('  · by_cases hq :', '  · '+drop('overlap','finals')+'\n    by_cases hq :')
for i in range(1,len(groups)):
    natural=natural.replace(f'  · rcases alt{i} with', '  · '+drop(f'alt{i}')+f'\n    rcases alt{i} with')
(root/'SurplusCounts.lean').write_text(prefix+'\n'.join(blocks)+ref+'\n'+natural+'\nend Matmul4x4.Proofs.SurplusCounts\n')
Path('work/natural_signature.txt').write_text(natural.split('    : False := by')[0])
