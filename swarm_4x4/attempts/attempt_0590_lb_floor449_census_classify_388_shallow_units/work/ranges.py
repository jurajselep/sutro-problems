"""Produce exact Farkas certificates bounding physical program dimensions."""
import sys,re
from pathlib import Path
from math import floor,ceil
from itertools import product
import numpy as np
from scipy.optimize import linprog
work=Path(__file__).resolve().parent
sys.path.insert(0,str(next(work.parents[1].glob('attempt_0203*/work'))))
import lp
from model import base
p,c,v=lp.p,lp.c,lp.vertices
fields=set('hc1 hc4 hcut3 he hspill hr9 hreserve0 hreserve1 hhall hhall9 hcap hgl hgu hI hf4 hf9 hm4 hm9 hl4 hl9 hcopyR4 hcopyR9 hphys hv4 hv9 hvc4 hvc9'.split())
rows={k:r for k,r in base.items() if k in fields}
assert fields==rows.keys()
rows['hcap']+=1
names='c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ r₉ d H G vertices'.split()
terms={k:'h.'+k for k in rows}
for n,x in zip(names,lp.variables):
    rows['z'+n]=x
    terms['z'+n]='(Nat.zero_le '+n+')'
goals=[]
def combined(items):
    if len(items)==1:
        k,a=items[0];term=terms[k]
        return term if a==1 else f'(Nat.mul_le_mul_left {a} {term})'
    j=len(items)//2
    return '(Nat.add_le_add '+combined(items[:j])+' '+combined(items[j:])+')'
for label,var,index,sgn in [('product_min',p,7,1),('product_max',p,7,-1),('direction_min',v,14,1),('direction_max',v,14,-1),('frequent_max',c,0,-1)]:
    M=np.array(list(rows.values())); obj=np.zeros(lp.N);obj[index]=sgn
    opt=linprog(obj,A_ub=-M[:,:-1],b_ub=M[:,-1],bounds=(None,None),method='highs')
    target=ceil(opt.fun-1e-7) if sgn==1 else floor(-opt.fun+1e-7)
    con=(target-1-var) if sgn==1 else (var-target-1)
    terms['neg']='bad'
    cert=lp.subset_certificate(rows|{'neg':con})
    n=names[index]
    goal=f'{target} ≤ {n}' if sgn==1 else f'{n} ≤ {target}'
    bad=f'{n} ≤ {target-1}' if sgn==1 else f'{target+1} ≤ {n}'
    proof=f'  · apply Classical.byContradiction\n    intro opposite\n    have bad : {bad} := by omega\n    have sum := {combined(cert)}\n    omega'
    goals.append((goal,proof));print(label,target,flush=True)
s='''/-- Fixed integer combinations of the universally proved tier inequalities
bound the range of physical multiplicative and directional counts at 449. -/
theorem coarse_ranges {'''+ ' '.join(names)+''' clean mix : Nat}
    (h : Counts 388 '''+' '.join(names)+''' clean mix) :
    '''+' ∧ '.join(k for k,_ in goals)+''' := by
  refine ⟨?_,?_,?_,?_,?_⟩
'''+ '\n'.join(t for _,t in goals)+'\n'
f=work.parent/'candidate/lean/Matmul4x4/Proofs/Floor449Census.lean'
src=f.read_text().split('/-- Fixed integer combinations')[0].split('#print axioms program_counts')[0]
f.write_text(src+s+'\n#print axioms coarse_ranges\n#print axioms program_counts\n#print axioms exclude_old\nend Matmul4x4.Proofs.Floor449Census\n')
