from certify import *
import json
root=Path('candidate/lean/Matmul4x4/Proofs')
p=root/'PairCounts.lean'
s=p.read_text()
head=s[s.index('theorem pair_counts'):s.index(' := by\n  have hread')] if ' := by\n  have hread' in s else Path('work/natural_signature.txt').read_text()
Path('work/natural_signature.txt').write_text(head)
imports=''.join(f'import Matmul4x4.Proofs.PairBranch{i}\n' for i in range(4))
headnames=json.loads(Path('work/branches.json').read_text())
# Exclude unused premises from the generated dispatcher.
used=set(k for _,ks in headnames for k in ks)
initial={k:v for k,v in base.items() if k in used}
con=lambda e:'0 ≤ '+expr(e)
conj=lambda opts:'('+' ∧ '.join(con(e) for e in opts.values())+')'
opts=lambda opts:' ∨ '.join(conj(d) for d in opts)
sig='private theorem refute ('+' '.join(names)+' : Int)\n'
sig+=''.join(f'    ({k} : {con(v)})\n' for k,v in initial.items())
sig+=f'    (finals : {opts(qoptions)})\n    (left : {con(charges[0])} ∨ {con(charges[1])})\n    (right : {con(charges9[0])} ∨ {con(charges9[1])})\n    (bad : {opts(outcomes)}) : False := by\n'
sig+='  rcases finals with ⟨hqa,hqb,hqov,hqfinal⟩ | ⟨hqa,hqb,hqov,hqfinal⟩ | ⟨hqa,hqb,hqov,hqfinal⟩ | hqa\n'
sig+='  all_goals rcases left with hch | hch\n  all_goals rcases right with hch9 | hch9\n'
sig+='  all_goals rcases bad with hpbad | hpbad | ⟨hpbad,hdbad,hpexact⟩ | ⟨hpbad,hdbad,hpexact⟩ | ⟨hpbad,hdbad,hpexact⟩ | ⟨hpbad,hdbad,hpexact⟩\n'
for n,ks in headnames:
    sig+='  · exact Numeric.'+n+' '+' '.join(names+ks)+'\n'
binds='c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ r₉ d distinct ((c+3)/4)'.split()
proof=''' := by
  apply Classical.byContradiction
  intro hbad
  apply refute '''+' '.join('('+n+' : Int)' for n in binds)+'\n'
import re
premises=re.findall(r"\((h[^ ]+) :",head)+['hbad']
oldnames={'hc0':'hc₀','hc1':'hc₁','hc4':'hc₄','hr9':'hr₉','hcopy4':'hcopy₄','hcopy9':'hcopy₉','hreserve0':'hreserve₀','hreserve1':'hreserve₁','hpair9':'hpair₉','hhall9':'hhall₉'}
def drop(keep):return 'clear '+' '.join(n for n in premises if n not in keep)
for k in initial:
    proof+='  · '+drop([oldnames.get(k,k)])+'\n    omega -splitDisjunctions\n'

proof+='''  · by_cases hq : q₄ ≤ 2
    · have hv := hoverlap hq
      have hf := htwo hq
      have hcases : q₄ = 0 ∨ q₄ = 1 ∨ q₄ = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · apply Or.inl
        simp only [TwoFinalCuts.loss, reduceIte] at hf
        exact ⟨by omega, by omega, by omega, by omega⟩
      · apply Or.inr ∘ Or.inl
        simp [TwoFinalCuts.loss] at hf
        exact ⟨by omega, by omega, by omega, by omega⟩
      · apply Or.inr ∘ Or.inr ∘ Or.inl
        simp [TwoFinalCuts.loss] at hf
        exact ⟨by omega, by omega, by omega, by omega⟩
    · exact Or.inr (Or.inr (Or.inr (by omega)))
  · rcases hcharge with h | h
    · exact Or.inl (by omega -splitDisjunctions)
    · exact Or.inr (by omega -splitDisjunctions)
  · rcases hcharge₉ with h | h
    · exact Or.inl (by omega -splitDisjunctions)
    · exact Or.inr (by omega -splitDisjunctions)
  · omega
'''
proof=proof.replace('  · by_cases hq :', '  · '+drop(['htwo','hoverlap'])+'\n    by_cases hq :')
proof=proof.replace('  · rcases hcharge with', '  · '+drop(['hcharge'])+'\n    rcases hcharge with').replace('  · rcases hcharge₉ with', '  · '+drop(['hcharge₉'])+'\n    rcases hcharge₉ with')
proof=proof.replace('  · omega\n','  · '+drop(['hbad'])+'\n    omega\n').replace('(((c+3)/4) : Int)','(((c+3)/4 : Nat) : Int)')
p.write_text(imports+'\nnamespace Matmul4x4.Proofs.PairIntegration\n\nset_option linter.unusedVariables false\nset_option maxHeartbeats 8000000\n'+sig+'\n'+head+proof+'\nend Matmul4x4.Proofs.PairIntegration\n')
