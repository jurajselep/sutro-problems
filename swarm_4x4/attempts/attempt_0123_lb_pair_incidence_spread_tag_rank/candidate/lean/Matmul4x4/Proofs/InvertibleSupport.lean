import Matmul4x4.Proofs.ParitySupport

namespace Matmul4x4.Proofs.InvertibleSupport
open Pigeonhole Algebra ParitySupport

private theorem selected_span (rows : List Tagged) (select : Coeff → Bool) (ks : List LinVec)
    (hcover : ∀ r ∈ rows, select r.tag = true → r.u ∈ ks ∧ r.v ∈ ks) (i : Fin 32) :
    InSpan linXorMod ks (iota (expand select rows) i) := by
  induction rows with
  | nil => exact inSpan_zero linXorMod ks
  | cons r rest ih =>
    change InSpan linXorMod ks (vAdd (iota (qScale (select r.tag) (wedge r.u r.v)) i)
      (iota (expand select rest) i))
    apply inSpan_add linXorMod ks _ (ih (fun s hs => hcover s (.tail _ hs)))
    cases he : select r.tag with
    | false => exact inSpan_zero linXorMod ks
    | true =>
      obtain ⟨hu,hv⟩ := hcover r (.head _) he
      change InSpan linXorMod ks (iota (wedge r.u r.v) i)
      rw [iota_wedge]
      exact inSpan_add linXorMod ks (inSpan_vScale ks _ (inSpan_mem linXorMod ks hv))
        (inSpan_vScale ks _ (inSpan_mem linXorMod ks hu))

/-- Every invertible coefficient needs at least 32 selected operand directions
in the same full tag assignment from ParitySupport.exact_tags. -/
theorem support_ge_32 (rows : List Tagged)
    (hout : ∀ i j, expand (fun t => t i j) rows = cOut i j)
    {A B : Coeff} (hab : ∀ i j, matMul4 A B i j = idMat4 i j)
    (hba : ∀ i j, matMul4 B A i j = idMat4 i j) (ks : List LinVec)
    (hcover : ∀ r ∈ rows, selected A r.tag = true → r.u ∈ ks ∧ r.v ∈ ks) : 32 ≤ ks.length := by
  apply invertible_mat4_imDim_32 hab hba ks
  rw [← exact_combination rows A hout]
  exact selected_span rows (selected A) ks hcover

end Matmul4x4.Proofs.InvertibleSupport
