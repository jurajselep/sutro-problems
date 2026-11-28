"""Emit a finite necessary screen, its small exhaustive certificates, and an all-program bridge."""
from pathlib import Path
from itertools import product
import json
w=Path(__file__).resolve().parent
dest=w.parent/'candidate/lean/Matmul4x4/Proofs'
raw=next(w.parent.parent.glob('attempt_0175_*/work/frontier.json'))
cap=next(r for r in json.loads(raw.read_text())['caps'] if r['cap']==448)
groups=sorted({(x['products'],x['frequent'],d) for x in cap['groups'] for d in range(x['distinct_min'],1+x['distinct_max'])})
rows=[]
for p,c,d in groups:
    for b,z,h,u in product(range(11),range(3),range(9),range(17)):
        n=2*p-d-b
        slack=4*d+8*p-480-2*h-u-2*b-c-8*z
        f=(2+b)*u-(c*max(0,u-1) if slack==0 else 0)
        if n<0 or 2*c>b or slack<0 or f<(max(0,d-n-z)*max(0,2-h)): continue
        if h==2 and 224>7*n+4*f:continue
        if h==3 and 32>n+f:continue
        if h==4 and b==u==0 and n<32 and 320>4*max(0,d-n)+9*n:continue
        rows.append((p,c,d,b,z,h,u))
(w/'profiles.json').write_text(json.dumps(rows)+'\n')
header='namespace Matmul4x4.Proofs.Cap448Profiles\n'
s='''import Matmul4x4.Proofs.FiveFamilyCuts
import Matmul4x4.Proofs.Cap448FamilyTypes

'''+header+'''
private def capacity (p c d b z h u : Nat) :=
  let spent := 480+2*h+u+2*b+c+8*z
  (2+b)*u - (if spent=4*d+8*p then c*(u-1) else 0)

private def necessary (p c d b z h u : Nat) : Bool :=
  let n := 2*p-d-b
  let f := capacity p c d b z h u
  decide (d+b≤2*p ∧ 2*c≤b ∧ 480+2*h+u+2*b+c+8*z≤4*d+8*p ∧
    (d-n-z)*(2-h)≤f ∧ (h=2 → 224≤7*n+4*f) ∧
    (h=3 → 32≤n+f) ∧ (h=4 → u=0 → b=0 → 32≤n ∨ 320≤4*(d-n)+9*n))

private theorem project (p c d n b z h u f : Nat) (data : FiveFamilyCuts.Counts p c d n b z h u f) :
    necessary p c d b z h u = true := by
  obtain ⟨inc,freq,vis,upper,tight,low,two,three,four⟩ := data
  have bound : f ≤ capacity p c d b z h u := by
    dsimp only [capacity]
    split
    · rename_i eq
      by_cases pos : 0<u
      · have extra := tight eq pos
        omega
      · have zero : u=0 := by omega
        simp [zero] at upper ⊢
        exact upper
    · simpa using upper
  have hn : 2*p-d-b=n := by omega
  unfold necessary
  rw [hn]
  apply decide_eq_true
  exact ⟨by omega, freq, vis, Nat.le_trans low bound, fun hh => by have := two hh; omega,
    fun hh => by have := three hh; omega, four⟩

abbrev Profile := Nat × Nat × Nat × Nat × Nat × Nat × Nat

/-- Multiplications, frequent operands, distinct endpoints, branch excess,
zero-tag leaves, major characters and near characters, respectively. -/
def possibilities : List Profile := [
'''
s+=',\n'.join('  ('+','.join(map(str,r))+')' for r in rows)+']\n\n'
s+='''open Pigeonhole
private def test (p c d : Nat) := (finList 11).all fun b => (finList 3).all fun z =>
  (finList 9).all fun h => (finList 17).all fun u =>
    decide (necessary p c d b z h u=true → (p,c,d,b.val,z.val,h.val,u.val)∈possibilities)
private theorem recover (p c d : Nat) (pass : test p c d=true)
    (b : Fin 11) (z : Fin 3) (h : Fin 9) (u : Fin 17) :
    necessary p c d b z h u=true → (p,c,d,b.val,z.val,h.val,u.val)∈possibilities :=
  of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ (forall_fin_of_all _
    (forall_fin_of_all _ pass b) z) h) u)
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
'''
for i,(p,c,d) in enumerate(groups):
    s+=f'private theorem sweep{i} : test {p} {c} {d}=true := by decide +kernel\n'
s+='''theorem classify (p c d n b z h u f : Nat) (family : Cap448FamilyCounts.Family p c d)
    (data : FiveFamilyCuts.Counts p c d n b z h u f) : (p,c,d,b,z,h,u)∈possibilities := by
  have nec := project _ _ _ _ _ _ _ _ _ data
  have vis := data.visibility
  have freq := data.frequent
  rcases family with '''+' | '.join(['⟨rfl,rfl,rfl⟩']*len(groups))+'\n'
for i,_ in enumerate(groups):
    s+=f'  · exact recover _ _ _ sweep{i} ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec\n'
s+='end Matmul4x4.Proofs.Cap448Profiles\n'
(dest/'Cap448Profiles.lean').write_text(s)
print(len(rows),'profiles in',len(set(r[:3] for r in rows)),'families',flush=True)
