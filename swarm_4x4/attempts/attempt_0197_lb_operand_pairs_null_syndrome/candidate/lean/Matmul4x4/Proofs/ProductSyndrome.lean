import Matmul4x4.Proofs.InversePairingCharacter
import Matmul4x4.Proofs.ExactProducts

namespace Matmul4x4.Proofs.ProductSyndrome
open Matmul4x4.Spec Pigeonhole Algebra CharacterRows CharacterIntersection InverseLeaf InversePairingCharacter
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

/-- Upper off-diagonal block of the inverse form on the two input halves. -/
def upper (f : F) (i j : Fin 32) := decide (i.val < 16) && invForm f i j

private theorem blocks : ∀ (f : F) (i j : Fin 32),
    invForm f i j = bxor (upper f i j) (upper f j i) := by decide

def integrate (f : F) (q : QuadForm) :=
  parity (finList 32) fun i => parity (finList 32) fun j => upper f i j && q i j

private theorem integ_add (f : F) (q r : QuadForm) :
    integrate f (qAdd q r) = bxor (integrate f q) (integrate f r) := by
  simp only [integrate,qAdd,and_bxor_distrib_left,parity_xor]

private theorem integ_wedge (f : F) (u v : LinVec) :
    integrate f (wedge u v) = pairing v (applyForm (invForm f) u) := by
  let fold := fun (M : QuadForm) (x y : LinVec) =>
    parity (finList 32) fun i => parity (finList 32) fun j => (M i j && x i) && y j
  have triangle : integrate f (wedge u v) = bxor (fold (upper f) u v) (fold (upper f) v u) := by
    unfold integrate wedge fold
    simp only [and_bxor_distrib_left,parity_xor]
    congr 1 <;> apply parity_congr <;> intro i _ <;> apply parity_congr <;> intro j _
    · cases upper f i j <;> rfl
    · cases upper f i j <;> cases u j <;> cases v i <;> rfl
  have flipped : fold (upper f) u v = fold (fun i j => upper f j i) v u := by
    unfold fold
    rw [parity_swap]
    apply parity_congr
    intro i _
    apply parity_congr
    intro j _
    dsimp only
    cases upper f j i <;> cases u j <;> cases v i <;> rfl
  rw [triangle,flipped]
  unfold fold pairing applyForm
  rw [← parity_xor]
  apply parity_congr
  intro i _
  rw [← parity_xor,Bool.and_comm (v i),← parity_and]
  apply parity_congr
  intro j _
  dsimp only
  rw [blocks f i j]
  cases upper f i j <;> cases upper f j i <;> cases u j <;> cases v i <;> rfl

private theorem tag_row_xor (rs : List Row) (g f : F) :
    parity rs (fun r => charBit g r.tag && charBit (functional r.u r.v) (inverseCode f)) =
      integrate f (selected g rs) := by
  induction rs with
  | nil => simp [integrate,selected,qZero]
  | cons r rs ih =>
    cases h : charBit g r.tag <;> simp [h,selected,ih,integ_add,integ_wedge,pairing_as_character,false_bxor]

/-- Finite evaluation of the binary contractions of the target and inverse trace forms. -/
private theorem target_zero : ∀ (g f : F), integrate f (form g) = false := by decide

/-- The upper-block contraction for every pair of characters. This constrains the
same physical product (tag, functional) list even at characters with 34+ endpoints. -/
theorem all_products (rs : List Row) (he : ∀ g, selected g rs = omegaMat4 (f16Mat g)) (g f : F) :
    parity rs (fun r => charBit g r.tag && charBit (functional r.u r.v) (inverseCode f)) = false := by
  rw [tag_row_xor,he,← form_eq,target_zero]

/-- All four binary tag rows times all four binary functional columns have even parity. -/
theorem tensor_zero (rs : List Row) (he : ∀ g, selected g rs = omegaMat4 (f16Mat g)) (g l : F) :
    parity rs (fun r => charBit g r.tag && charBit (functional r.u r.v) l) = false := by
  have perm : ∀ l : F, inverseCode (inverseCode l) = l := by decide
  simpa only [perm] using all_products rs he g (inverseCode l)

theorem program_tensor_zero (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ rs : List Row, rs.map (fun r => (r.u,r.v)) =
      FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
      ∀ g l : F, parity rs (fun r => charBit g r.tag && charBit (functional r.u r.v) l) = false := by
  obtain ⟨_,_,_,_,_,hr,hc⟩ := TierDecomp.unpack_valid p hv
  obtain ⟨rs,hp,he⟩ := expansion_exists _ (ExactProducts.spans_outputs p hr hc)
  exact ⟨rs,hp,tensor_zero rs he⟩
end Matmul4x4.Proofs.ProductSyndrome
