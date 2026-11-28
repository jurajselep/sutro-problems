import Matmul4x4.Proofs.ConnectedLeafBudget
import Matmul4x4.Proofs.NullConfinement

namespace Matmul4x4.Proofs.MatrixLeafBudget
open Pigeonhole Algebra CharacterIntersection InverseLeaf SharedImageLeaf ConnectedLeafBudget

private theorem parity_filter {V : Type} (vs : List V) (z keep : V → Bool) :
    parityOn z (vs.filter keep) = parity vs (fun i => keep i && z i) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    cases hm : keep v with
    | false => simp [hm,ih,false_bxor]
    | true =>
      simp only [List.filter, hm, parityOn, parity_cons, Bool.true_and, ih]
      cases z v <;> cases parity vs (fun i => keep i && z i) <;> rfl

/-- A 33-vertex compressed character with a supplied nonzero null vector.
The matrix may have been formed by canceling parallel occurrences in es. -/
theorem budget (M : Matrix 33 33) (X : Matrix 32 33) (inv : QuadForm)
    (w : Cube 33) (pivot : Fin 33) (hw : w pivot=true)
    (hz : act (transpose M) w=fun _ => false)
    (right : ∀ v, act X (act M (act (transpose X) (applyForm inv v)))=v)
    (es : List (Fin 33 × Fin 33))
    (hedge : ∀ i j, M i j=true → (i,j) ∈ es ∨ (j,i) ∈ es)
    (failed : List (Fin 33)) (nd : failed.Nodup)
    (hf : ∀ i ∈ failed, degree es i=1 ∧ ∃ j, (∀ k, M i k = (j==k)) ∧
      pairing (fun k => X k j) (applyForm inv (fun k => X k i))=false)
    (d : Fin 33 → Nat) (hd : ∀ v, degree es v ≤ d v) :
    failed.length ≤ 2 + sumList (fun v => d v-2) (finList 33) := by
  let ns := fun a => (finList 33).filter (fun j => M j a)
  have acteq (z : Cube 33) (a : Fin 33) :
      parityOn z (ns a) = act (transpose M) z a := parity_filter _ _ _
  apply kernel_leaf_budget (finList 33) es (by decide)
    (fun e _ => ⟨mem_finList _,mem_finList _⟩) ns
    (fun a b h => (hedge b a (List.mem_filter.mp h).2).symm) pivot w hw
  · intro a
    rw [acteq,hz]
  · intro y hy hp
    have hny : act (transpose M) y = fun _ => false := funext fun a => (acteq y a).symm.trans (hy a)
    funext i
    simpa [hp] using NullConfinement.null_unique M X inv w pivot hw hz right y hny i
  · exact nd
  · intro i hi
    obtain ⟨hd1,j,hj,hfailed⟩ := hf i hi
    refine ⟨mem_finList _,hd1,?_⟩
    cases hb : w i with
    | true => rfl
    | false =>
      have ht := leaf_of_zero_kernel_bit M X inv w pivot i j hw hz right hj hb
      rw [hfailed] at ht
      contradiction
  · exact fun v _ => hd v
end Matmul4x4.Proofs.MatrixLeafBudget
