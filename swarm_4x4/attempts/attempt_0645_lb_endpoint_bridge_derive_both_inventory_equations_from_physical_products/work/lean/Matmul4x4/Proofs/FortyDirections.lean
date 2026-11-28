import Matmul4x4.Proofs.FourMaskSound
import Matmul4x4.Proofs.ClosedPairClass
namespace Matmul4x4.Proofs.FortyDirections
set_option maxHeartbeats 900000
open Pigeonhole Algebra CharacterRows CharacterIntersection TaggedAdjacency GlobalEndpointBudget
open EndpointStarBudget MatchingEndpoints FourMaskSound ClosedPairClass

private theorem numeric (d : Nat) : cap d ≤ 4+4*d ∧ (4+4*d ≤ cap d → d≤2) := by
  match d with
  | 0 | 1 | 2 | 3 => decide
  | k+4 => simp [cap]; omega

private theorem scale {V : Type} (xs : List V) (w : V → Nat) :
    sumList (fun x => 4*w x) xs = 4*sumList w xs := by
  induction xs <;> simp [sumList,Nat.mul_add, *]

private theorem independence : ∀ (t u : Fin 16), weight [t,u]=12 →
    t.val≠0 ∧ u.val≠0 ∧ t≠u := by decide +kernel

private theorem single_miss : ∀ t l : Fin 16, EndpointStarBudget.weight [t]=8 →
    ∃ f : Fin 16, 0<f.val ∧ bit f (t,l)=false ∧ visible f (t,l)=true := by decide +kernel

/-- A tight incidence count fixes both dimensions of the physical operand graph. -/
theorem tight [DecidableEq LinVec] (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (forms : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (cover : ∀ r∈rs,r.u∈ks ∧ r.v∈ks)
    (budget : ks.length+2*rs.length≤120) :
    rs.length=40 ∧ ks.length=40 ∧
    (∀ f : Fin 16, 0<f.val → (active rs f ks).length=32) ∧
    ∀ x∈ks, ∃ a b : Label, ends rs x=[a,b] ∧ a.1.val≠0 ∧ b.1.val≠0 ∧ a.1≠b.1 := by
  let size := fun f => (active rs f ks).length
  let base := fun f : Fin 16 => if f.val=0 then 0 else 32
  have bound (f : Fin 16) : base f ≤ size f := by
    by_cases hz : f.val=0
    · simp only [base,hz,ite_true,Nat.zero_le]
    · simp only [base,hz,ite_false,size]
      obtain ⟨_,ab,ba⟩ := f16Mat_invertible f (Nat.pos_of_ne_zero hz)
      apply invertible_mat4_imDim_32 ab ba
      intro i
      rw [←forms]
      exact InverseLeaf.selected_iota _ _ _ (active_cover rs f ks cover) i
  have bsum : sumList base (finList 16)=480 := by dsimp only [base]; decide
  let d := fun x => (tags rs x).length
  let w := fun x => weight (tags rs x)
  have upper (x : LinVec) : w x ≤ 4+4*d x := Nat.le_trans (weight_le _) (numeric _).1
  have ds : sumList d ks=2*rs.length := degree_total ks rs nd cover
  have tot : sumList (fun x => 4+4*d x) ks=4*ks.length+8*rs.length := by
    rw [sumList_add,sumList_const,scale,ds]; omega
  have same : sumList size (finList 16)=sumList w ks := incidence_total ks rs nd
  have lo := sumList_le base size (finList 16) (fun f _ => bound f)
  have hi := sumList_le w (fun x => 4+4*d x) ks (fun x _ => upper x)
  have full (x) (hx : x∈ks) : w x=4+4*d x :=
    point_eq ks w _ (fun y _ => upper y) (by omega) x hx
  have small (x) (hx : x∈ks) : d x ≤ 2 :=
    (numeric _).2 (Nat.le_trans (Nat.le_of_eq (full x hx).symm) (weight_le _))
  have sat (f : Fin 16) (hf : 0<f.val) : (active rs f ks).length=32 := by
    have e := point_eq (finList 16) base size (fun t _ => bound t) (by omega) f (mem_finList f)
    simpa only [base,Nat.ne_of_gt hf,ite_false,size] using e.symm
  have twos (x) (hx : x∈ks) : d x=2 := by
    have hsmall := small x hx
    have eq := full x hx
    have upperW := weight_le (tags rs x)
    have deg : (ends rs x).length=d x := length_eq rs x
    have wei : EndpointStarBudget.weight ((ends rs x).map Prod.fst)=w x := by rw [tags_eq]
    have obs := fun f (hf : 0<f.val) => local_match rs ks nd cover forms f hf (sat f hf) x hx
    generalize H : ends rs x = ts at deg wei obs
    match ts with
    | [] =>
      have zero : EndpointStarBudget.weight []=0 := by decide
      simp only [List.map_nil,zero,List.length_nil] at wei deg
      omega
    | [a] =>
      have one : d x=1 := deg.symm
      have eight : EndpointStarBudget.weight [a.1]=8 := by
        change EndpointStarBudget.weight [a.1]=w x at wei
        rw [wei,eq,one]
      obtain ⟨f,hf,failed,hit⟩ := single_miss a.1 a.2 eight
      have e := obs f hf
      simp only [parity_cons,parity_nil,bxor_false,List.any_cons,List.any_nil,Bool.or_false] at e
      rw [←e,failed] at hit
      cases hit
    | [a,b] => exact deg.symm
    | _::_::_::_ => simp at deg; omega
  have ds' : sumList d ks = sumList (fun _ => 2) ks := Nat.le_antisymm
    (sumList_le _ _ ks (fun x hx => Nat.le_of_eq (twos x hx)))
    (sumList_le _ _ ks (fun x hx => Nat.le_of_eq (twos x hx).symm))
  rw [ds,sumList_const] at ds'
  have nr : rs.length=40 := by omega
  have nk : ks.length=40 := by omega
  refine ⟨nr,nk,sat,?_⟩
  intro x hx
  have two : (ends rs x).length=2 := by rw [length_eq]; exact twos x hx
  have twelve : weight ((ends rs x).map Prod.fst)=12 := by
    rw [tags_eq]; change w x=12; rw [full x hx,twos x hx]
  generalize eq : ends rs x = xs at two twelve ⊢
  match xs with
  | [a,b] => exact ⟨a,b,rfl,independence a.1 b.1 twelve⟩
  | [] | [_] | _::_::_::_ => simp at two


/-- Forty products and forty distinct covered operands saturate all fifteen
selectors. Each operand occurs twice with independent nonzero tags. -/
theorem shape [DecidableEq LinVec] (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (forms : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (cover : ∀ r∈rs,r.u∈ks ∧ r.v∈ks)
    (nr : rs.length=40) (nk : ks.length=40) :
    (∀ f : Fin 16, 0<f.val → (active rs f ks).length=32) ∧
    ∀ x∈ks, ∃ a b : Label, ends rs x=[a,b] ∧ a.1.val≠0 ∧ b.1.val≠0 ∧ a.1≠b.1 := by
  exact (tight rs ks nd forms cover (by omega)).2.2

#print axioms tight
#print axioms shape
end Matmul4x4.Proofs.FortyDirections
