from pathlib import Path
import sys
import numpy as np
from scipy.optimize import linprog
from itertools import product
from math import floor
W = Path(__file__).resolve().parent
sys.path.insert(0,str(next(W.parents[1].glob('attempt_0203*/work'))))
import lp
from model import base, groups, D
from lp import p,n0,m4,d,constant
names='c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ r₉ d H G vertices'.split()
fields='hc1 hc4 hcut3 he hspill hr9 hreserve0 hreserve1 hhall hhall9 hcap hgl hgu hI hf4 hf9 hm4 hm9 hl4 hl9 hcopyR4 hcopyR9 hphys hv4 hv9 hvc4 hvc9'.split()
rows={k:base[k] for k in fields}
rows['hcap']+=3
rows.update({'z'+n:v for n,v in zip(names,lp.variables)})
code=20*(4+m4+n0+d)+18*p-1280-16*D
rows['code']=code
component=30*(4+m4+n0+d)+26*p-1920-22*D
rows['component']=component
cases=groups+[[{'psmall':38-p,'codeStrong':code-5,'strong':component-10},{'pbig':p-39}]]
choices=['qsplit','h.alt1','h.alt2','h.alt3','h.alt4','psplit']
patterns=['⟨hqa,hqb,hqov,hqfinal⟩|⟨hqa,hqb,hqov,hqfinal⟩|⟨hqa,hqb,hqov,hqfinal⟩|hqa','hp0|hp1','hca|hcb','hcc|hcd','⟨outside,large⟩|surplus','⟨psmall,codeStrong,strong⟩|pbig']

def rhs(row):
    plus=[];minus=[]
    for n,k in zip(names+[''],row):
        if k:
            term=(n if abs(k)==1 else f'{abs(k)}*{n}') if n else str(abs(k))
            (plus if k>0 else minus).append(term)
    return ' + '.join(minus or ['0'])+' ≤ '+' + '.join(plus or ['0'])

def combine(items):
    if len(items)==1:
        k,w=items[0]
        term='cap390' if k=='hcap' else 'h.'+k if k in fields else ('(Nat.zero_le '+k[1:]+')' if k.startswith('z') else k)
        return term if w==1 else f'(Nat.mul_le_mul_left {w} {term})'
    mid=len(items)//2
    return '(Nat.add_le_add '+combine(items[:mid])+' '+combine(items[mid:])+')'

def solve(env,depth=0):
    M=np.array(list(env.values()))
    x=linprog(np.zeros(lp.N),A_ub=-M[:,:-1],b_ub=M[:,-1],bounds=(None,None),method='highs')
    if x.status==2:
        return ['have impossible := '+combine(lp.subset_certificate(env)), 'omega']
    assert x.success
    pool=[i for i,v in enumerate(x.x) if abs(v-round(v))>1e-7]
    if depth>60:raise RuntimeError((depth,x.x))
    if not pool:
        triple=tuple(round(x.x[i]) for i in (7,14,0))
        allowed=[(39,44,1),(40,43,2)]
        if triple not in allowed:raise RuntimeError(('new_integer_witness',dict(zip(names,x.x))))
        selected=allowed.index(triple)
        for i,target in zip((7,14,0),triple):
            v=lp.variables[i]
            if 'eqL'+str(i) in env:continue
            below='awayLo'+str(depth);above='awayHi'+str(depth);le='eqU'+str(i);ge='eqL'+str(i)
            low=solve(env|{below:target-1-v},depth+1)
            high=solve(env|{above:v-target-1},depth+1)
            equal=solve(env|{le:target-v,ge:v-target},depth+1)
            return [f'by_cases {below} : {names[i]} ≤ {target-1}',*['  '+a if j else '· '+a for j,a in enumerate(low)],
                    f'· by_cases {above} : {target+1} ≤ {names[i]}',*['    '+a if j else '  · '+a for j,a in enumerate(high)],
                    f'  · have {le} : {names[i]} ≤ {target} := by omega',f'    have {ge} : {target} ≤ {names[i]} := by omega',*['    '+a for a in equal]]
        side='inl' if selected==0 else 'inr'
        return [f'exact forbidden (Or.{side} ⟨by omega, by omega, by omega⟩)']
    i=max(pool,key=lambda i:(i in (7,14,0,13),abs(x.x[i]-round(x.x[i]))))
    v=lp.variables[i]; q=floor(x.x[i]); lo='cutLo'+str(depth);hi='cutHi'+str(depth)
    return [f'by_cases {lo} : {names[i]} ≤ {q}', *['  '+s if j else '· '+s for j,s in enumerate(solve(env|{lo:q-v},depth+1))],
            f'· have {hi} : {q+1} ≤ {names[i]} := by omega', *['  '+s for s in solve(env|{hi:v-q-1},depth+1)]]

body=[]
for select in product(*cases):
    env=rows.copy()
    for opts in select:env.update(opts)
    body.extend(['  '+('· ' if j==0 else '  ')+s for j,s in enumerate(solve(env))])
print('generated',len(body))
hdr='''import Matmul4x4.Proofs.Floor449Census
import Matmul4x4.Proofs.ComponentSupply
import Matmul4x4.Proofs.ComponentLeafExclusion
namespace Matmul4x4.Proofs.Component451
open Classical Matmul4x4.Spec Pigeonhole TierDecomp Algebra SpaceTime FourUse
set_option maxHeartbeats 30000000 in
private theorem impossible {limit '''+ ' '.join(names)+''' clean mix : Nat}
    (h : Floor449Census.Counts limit '''+' '.join(names)+''' clean mix)
    (hlimit : limit ≤ 390)
    (code : '''+rhs(code)+''')
    (codeSmall : prod ≤ 38 → '''+rhs(code-5)+''')
    (component : '''+rhs(component)+''')
    (compSmall : prod ≤ 38 → '''+rhs(component-10)+''')
    (forbidden : ¬ ((prod=39 ∧ vertices=44 ∧ c=1) ∨ (prod=40 ∧ vertices=43 ∧ c=2))) : False := by
  have cap390 := Nat.le_trans h.hcap hlimit
  have qsplit : (q₄≤0 ∧ 0≤q₄ ∧ 96≤3*n₄+m₄ ∧ 43≤n₄+m₄) ∨
      (q₄≤1 ∧ 1≤q₄ ∧ 95≤3*n₄+m₄ ∧ 42≤n₄+m₄) ∨
      (q₄≤2 ∧ 2≤q₄ ∧ 92≤3*n₄+m₄ ∧ 39≤n₄+m₄) ∨ 3≤q₄ := by
    by_cases many : 3≤q₄
    · exact Or.inr (Or.inr (Or.inr many))
    have ov := h.overlap (by omega)
    have fin := h.finals (by omega)
    rcases (show q₄=0 ∨ q₄=1 ∨ q₄=2 by omega) with rfl|rfl|rfl <;>
      simp [TwoFinalCuts.loss] at fin <;> omega
  have psplit : (prod ≤ 38 ∧ '''+rhs(code-5)+''' ∧ '''+rhs(component-10)+''') ∨ 39 ≤ prod := by
    by_cases small : prod ≤ 38
    · exact Or.inl ⟨small,codeSmall small,compSmall small⟩
    · exact Or.inr (by omega)
  have a2 : (2*H + 29 ≤ m₄ + t₀ + 2*prod) ∨ (2*H ≤ n₀ + m₄ + 4*prod + 36) := h.alt2
  have a3 : (2*H + 55 ≤ c + t₀ + 2*prod + r₉) ∨ (2*H ≤ c + n₀ + 4*prod + r₉ + 10) := h.alt3
'''
# The third choice uses the exact syntactic order of the certified premises.
choices[2]='a2';choices[3]='a3'
hdr+=f'  rcases {choices[0]} with {patterns[0]}\n'
for c,pat in zip(choices[1:],patterns[1:]):hdr+=f'  all_goals rcases {c} with {pat}\n'
target=W/'exhaustive.lean'
target.write_text(hdr+'\n'.join(body)+'''
private theorem shallow451 (p : Program) (hv : ValidMatmul4x4 p) (cap : p.cost ≤ 451) :
    Floor449Tiers.shallow p ≤ 390 := by
  obtain ⟨hlen,_,hnd,_,_,run,col⟩ := unpack_valid p hv
  obtain ⟨_,out,nd⟩ := noDup_outputs_of_valid col
  have t16 := CutwidthM1.cutwidth_tier16_ge_20 p hlen hnd run col
  have t25 := RankLossResult.rank_loss_reads p hv 25
  have e0 := countGt_ge_sub 0 p.outputs out nd
  have e1 := countGt_ge_sub 1 p.outputs out nd
  have total := cost_ge_tier_sum p (runOps_srcs_pos p.ops run) out
  unfold Floor449Tiers.shallow exitReadsAbove at *
  omega

theorem cost_ge_452 (p : Program) (hv : ValidMatmul4x4 p) : 452 ≤ p.cost := by
  by_cases h : p.cost ≤ 451
  · obtain ⟨freq,nd,degree,clean,counts⟩ := Floor449Census.program_counts p hv
    have hlimit := shallow451 p hv h
    obtain ⟨code,codeSmall⟩ := ComponentSupply.program_code_budget p hv
    obtain ⟨comp,compSmall⟩ := ComponentSupply.program_budget p hv
    exfalso
    exact impossible counts hlimit (by omega) (fun hs => by have b := codeSmall hs; omega)
      (by omega) (fun hs => by have b := compSmall hs; omega)
      (ComponentLeafExclusion.forbidden p hv freq nd degree)
  · omega

#print axioms cost_ge_452
end Matmul4x4.Proofs.Component451
''')
