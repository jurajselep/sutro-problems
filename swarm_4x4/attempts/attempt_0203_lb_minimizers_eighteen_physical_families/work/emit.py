"""Write exact integer traces and a natural-number corollary for the five groups."""
from itertools import product
from pathlib import Path
import json
import lp
from model import base, groups, families

P=Path('candidate/lean/Matmul4x4/Proofs')
proofs=json.loads(Path('work/proofs.json').read_text())
names=lp.names
natnames='c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ r₉ d H G vertices'.split()
ns='Matmul4x4.Proofs.Cap448FamilyCounts'
header='set_option linter.unusedVariables false\nset_option maxHeartbeats 6000000\nnamespace '+ns+'\n'
def family(var):
    p,c,d=var
    return ' ∨ '.join(f'({p}={ap} ∧ {c}={ac} ∧ {d}={ad})' for ap,ac,ad in families)
(P/'Cap448FamilyTypes.lean').write_text('import Matmul4x4.Proofs.TwoFinalCuts\n'+header+
    'def Family (p c vertices : Nat) : Prop := '+family(('p','c','vertices'))+'\n'+
    'def FamilyInt (p c vertices : Int) : Prop := '+family(('p','c','vertices'))+'\nend '+ns+'\n')
def con(row):return '0 ≤ '+lp.expr(row)
def natcon(row):
    sides=[]
    for sign in [-1,1]:
        terms=[]
        for v,a in zip(natnames+[''],row):
            a*=sign
            if a>0:terms.append(v if v and a==1 else str(a)+('*'+v if v else ''))
        sides.append(' + '.join(terms) or '0')
    return ' ≤ '.join(sides)

def emit(tree,keys,depth,used):
    if tree[0]=='farkas':
        terms=[(keys[i],v) for i,v in tree[1]]
        used.update(k for k,v in terms)
        return ['have neg := '+lp.cert_term(terms),'omega -splitDisjunctions']
    if tree[0]=='family':
        i=tree[1]; used.add('excluded')
        lines=['apply excluded','unfold FamilyInt']+['apply Or.inr']*i
        if i<len(families)-1:lines.append('apply Or.inl')
        return lines+['clear excluded','exact ⟨by omega, by omega, by omega⟩']
    _,j,value,lo,hi=tree;x=lp.variables[j]
    out=[f'by_cases split : {names[j]} ≤ {value}']
    for expr,sub in [(value-x,lo),(x-value-1,hi)]:
        key=f'branch{depth}'
        out.append(f'· have {key} : {con(expr)} := by omega -splitDisjunctions')
        out.extend('  '+line for line in emit(sub,[key]+keys,depth+1,used))
    return out
heads=[];files={}
for ix in product(*[range(len(opts)) for opts in groups]):
    rows=base.copy();number=''.join(map(str,ix)); name='case'+number
    for opts,i in zip(groups,ix):rows.update(opts[i])
    used=set(); body=emit(proofs[number],list(rows),0,used)
    req=[k for k in rows if k in used]
    args=' '.join(f'({k} : {con(rows[k])})' for k in req)
    if 'excluded' in used:
        req+=['excluded'];args+=' (excluded : ¬FamilyInt p c vertices)'
    heads.append((name,req))
    files.setdefault(number[:2],[]).append(f'theorem {name} ({" ".join(names)} : Int)\n    {args} : False := by\n  '+'\n  '.join(body)+'\n')
for key,blocks in files.items():
    (P/f'Cap448FamilyCase{key}.lean').write_text('import Matmul4x4.Proofs.Cap448FamilyTypes\n'+header+'\n'.join(blocks)+'\nend '+ns+'\n')
used={k for _,ks in heads for k in ks}
initial={k:r for k,r in base.items() if k in used}
def alternatives(opts,render):
    return ' ∨ '.join('('+' ∧ '.join('('+render(e)+')' for e in d.values())+')' for d in opts)
ref='private theorem refute ('+' '.join(names)+' : Int)\n'+''.join(f'    ({k} : {con(r)})\n' for k,r in initial.items())
ref+=''.join(f'    (alt{i} : {alternatives(opts,con)})\n' for i,opts in enumerate(groups))+'    (excluded : ¬FamilyInt p c vertices) : False := by\n'
for i,opts in enumerate(groups):
    ref+=('  ' if i==0 else '  all_goals ')+f'rcases alt{i} with '+' | '.join('⟨'+','.join(d)+'⟩' if len(d)>1 else next(iter(d)) for d in opts)+'\n'
for name,req in heads:ref+='  · exact '+name+' '+' '.join(names+req)+'\n'
natural='theorem classify ('+' '.join(natnames)+' : Nat)\n'
for k,r in initial.items():
    if not k.startswith('z'):natural+=f'    ({k} : {natcon(r)})\n'
natural+='    (overlap : q₄ ≤ 2 → 96 ≤ 3*n₄+m₄+q₄+2*(q₄-1))\n    (finals : q₄ ≤ 2 → TwoFinalCuts.loss q₄ ≤ n₄+m₄)\n'
for i,opts in enumerate(groups[1:]):natural+=f'    (alt{i+1} : {alternatives(opts,natcon)})\n'
Path('work/signature.txt').write_text(natural)
natural+='    : Family prod c vertices := by\n  apply Classical.byContradiction\n  intro hex\n  apply refute '+' '.join(f'({n} : Int)' for n in natnames)+'\n'
premises=[k for k in initial if not k.startswith('z')]+['overlap','finals','alt1','alt2','alt3','alt4','hex']
def drop(*keep):return 'clear '+' '.join(k for k in premises if k not in keep)
for k in initial:natural+='  · '+drop(k)+'\n    omega -splitDisjunctions\n'
natural+='  · '+drop('overlap','finals')+'''
    by_cases hq : q₄ ≤ 2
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
    natural+=f'  · '+drop(f'alt{i}')+f'\n    rcases alt{i} with h | h\n'
    natural+='    · exact Or.inl '+('(by omega -splitDisjunctions)' if i!=4 else '⟨by omega -splitDisjunctions, by omega -splitDisjunctions⟩')+'\n    · exact Or.inr (by omega -splitDisjunctions)\n'
natural += '  · '+drop('hex')+'\n    intro h\n    apply hex\n    rcases h with '+' | '.join(['⟨hp,hc,hd⟩']*len(families))+'\n'
for i in range(len(families)):
    inside=['apply Or.inr']*i + (['apply Or.inl'] if i<len(families)-1 else []) + ['exact ⟨Int.ofNat.inj hp, Int.ofNat.inj hc, Int.ofNat.inj hd⟩']
    natural+='    · '+'\n      '.join(inside)+'\n'
(P/'Cap448FamilyCounts.lean').write_text(''.join(f'import Matmul4x4.Proofs.Cap448FamilyCase{k}\n' for k in files)+header+ref+'\n'+natural+'\nend '+ns+'\n')
