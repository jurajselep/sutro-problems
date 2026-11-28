from ranges import *
from model import groups
from itertools import product
rawrows=rows.copy()
branches=[]
for ix in product(range(4),range(2),range(2)):
    a,b,k=ix
    current=rawrows|groups[0][a]|groups[1][b]|groups[4][k]
    M=np.array(list(current.values()))
    branches.append((ix,current,M))
targets=[]
for var,index,sign in [(p,7,1),(p,7,-1),(v,14,1),(v,14,-1),(c,0,-1)]:
    opts=[]
    objective=np.zeros(lp.N);objective[index]=sign
    for ix,rr,M in branches:
        opt=linprog(objective,A_ub=-M[:,:-1],b_ub=M[:,-1],bounds=(None,None),method='highs')
        if opt.success:opts.append(opt.fun)
    b=ceil(min(opts)-1e-7)*sign
    targets.append((var,index,sign,b))
print('split bounds',[v[-1] for v in targets],flush=True)
for k in ('hqa','hqb','hqov','hqfinal','hp0','hp1','outside','large','surplus'):terms[k]=k
s='''theorem split_ranges {'''+ ' '.join(names)+''' clean mix : Nat}
    (h : Counts 388 '''+' '.join(names)+''' clean mix) :
    '''
s+=' ∧ '.join(f'{b} ≤ {names[i]}' if sg==1 else f'{names[i]} ≤ {b}' for _,i,sg,b in targets)
s+=''' := by
  have qsplit : (q₄≤0 ∧ 0≤q₄ ∧ 96≤3*n₄+m₄ ∧ 43≤n₄+m₄) ∨
      (q₄≤1 ∧ 1≤q₄ ∧ 95≤3*n₄+m₄ ∧ 42≤n₄+m₄) ∨
      (q₄≤2 ∧ 2≤q₄ ∧ 92≤3*n₄+m₄ ∧ 39≤n₄+m₄) ∨ 3≤q₄ := by
    by_cases many : 3≤q₄
    · exact Or.inr (Or.inr (Or.inr many))
    have ov := h.overlap (by omega)
    have fin := h.finals (by omega)
    have cases : q₄=0 ∨ q₄=1 ∨ q₄=2 := by omega
    rcases cases with rfl|rfl|rfl <;> simp [TwoFinalCuts.loss] at fin <;> omega
  rcases qsplit with ⟨hqa,hqb,hqov,hqfinal⟩ | ⟨hqa,hqb,hqov,hqfinal⟩ | ⟨hqa,hqb,hqov,hqfinal⟩ | hqa
  all_goals rcases h.alt1 with hp0|hp1
  all_goals rcases h.alt4 with ⟨outside,large⟩|surplus
'''
for ix,rr,M in branches:
    if linprog(np.zeros(lp.N),A_ub=-M[:,:-1],b_ub=M[:,-1],bounds=(None,None),method='highs').status==2:
        s+='  · have sum := '+combined(lp.subset_certificate(rr))+'\n    omega\n'
        continue
    s+='  · refine ⟨?_,?_,?_,?_,?_⟩\n'
    for var,i,sg,b in targets:
        bad=(b-1-var) if sg==1 else (var-b-1)
        claim=f'{names[i]} ≤ {b-1}' if sg==1 else f'{b+1} ≤ {names[i]}'
        s+='    · apply Classical.byContradiction\n      intro hn\n      have bad : '+claim+' := by omega\n      have sum := '+combined(lp.subset_certificate(rr|{'neg':bad}))+'\n      omega\n'
f=work.parent/'candidate/lean/Matmul4x4/Proofs/Floor449Census.lean'
base=f.read_text().split('/-- Fixed integer combinations')[0]
f.write_text(base+'set_option maxHeartbeats 4000000 in\n'+s+'\n'+(work/'program_ranges.lean.frag').read_text()+'\n#print axioms program_ranges\n#print axioms program_counts\n#print axioms exclude_old\nend Matmul4x4.Proofs.Floor449Census\n')
