import Matmul4x4.Proofs.CutwidthM1

namespace Matmul4x4.Proofs.SuffixSeparator

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.Algebra
open Matmul4x4.Proofs.LoomisWhitney Matmul4x4.Proofs.CutwidthM1

private theorem proj_add (ps : List Nat) (bs : List NatVec) (x y : NatVec) :
    projBasis ps bs (nvAdd x y) = nvAdd (projBasis ps bs x) (projBasis ps bs y) := by
  induction ps generalizing bs with
  | nil => rfl
  | cons p ps ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      funext i
      simp only [projBasis, ih]
      cases hx : x p <;> cases hy : y p <;>
        simp [nvAdd, hx, hy, bxor] <;>
        cases b i <;> cases projBasis ps bs x i <;> cases projBasis ps bs y i <;> rfl

private theorem linToNat_add (x y : LinVec) :
    linToNat (vAdd x y) = nvAdd (linToNat x) (linToNat y) := by
  funext i
  by_cases hi : i < 32 <;> simp [linToNat, nvAdd, vAdd, hi, bxor]

/-- A missing unit can be detected by one Boolean linear functional that
vanishes on the entire list of suffix operands. -/
theorem separate_unit (gs : List LinVec) (u : Fin 32)
    (hu : ¬ InSpan linXorMod gs (unitVec u)) :
    ∃ f : LinVec → Bool, f vZero = false ∧
      (∀ x y, f (vAdd x y) = bxor (f x) (f y)) ∧
      (∀ g ∈ gs, f g = false) ∧ f (unitVec u) = true := by
  let P (v : NatVec) := ∃ g ∈ gs, v = linToNat g
  have hsupp : ∀ v, P v → SuppLt 32 v := by
    rintro _ ⟨g, _, rfl⟩
    exact suppLt_linToNat g
  obtain ⟨_, hsub, hfix⟩ := buildEchelon_props 32 P hsupp
  let basis := extendEchelon 32 P 32 [] []
  let proj := projBasis basis.1 basis.2
  have hq : ∀ v, InSpan linXorMod gs (natToLin (proj v)) := by
    intro v
    apply projBasis_subspace (Q := fun b => InSpan linXorMod gs (natToLin b))
    · exact inSpan_zero linXorMod gs
    · intro x y hx hy
      exact inSpan_add linXorMod gs hx hy
    · apply hsub
      · exact inSpan_zero linXorMod gs
      · intro x y hx hy
        exact inSpan_add linXorMod gs hx hy
      · rintro _ ⟨g, hg, rfl⟩
        simpa only [natToLin_linToNat] using inSpan_mem linXorMod gs hg
  let residual (v : LinVec) := vAdd v (natToLin (proj (linToNat v)))
  have hne : ∃ i, unitVec u i ≠ natToLin (proj (linToNat (unitVec u))) i := by
    apply Classical.byContradiction
    intro h
    apply hu
    have he : unitVec u = natToLin (proj (linToNat (unitVec u))) := by
      funext i
      exact Classical.byContradiction (fun hn => h ⟨i, hn⟩)
    exact he ▸ hq (linToNat (unitVec u))
  obtain ⟨i, hi⟩ := hne
  let f (v : LinVec) := residual v i
  have hadd : ∀ x y, f (vAdd x y) = bxor (f x) (f y) := by
    intro x y
    simp only [f, residual, linToNat_add, proj, proj_add, natToLin_add, vAdd]
    cases x i <;> cases y i <;> cases natToLin (projBasis basis.1 basis.2 (linToNat x)) i <;>
      cases natToLin (projBasis basis.1 basis.2 (linToNat y)) i <;> rfl
  refine ⟨f, ?_, hadd, ?_, ?_⟩
  · have h := hadd vZero vZero
    change f vZero = bxor (f vZero) (f vZero) at h
    rw [bxor_self] at h
    exact h
  · intro g hg
    have he : linToNat g = proj (linToNat g) := hfix _ ⟨g, hg, rfl⟩
    change bxor (g i) (natToLin (proj (linToNat g)) i) = false
    rw [← he, natToLin_linToNat, bxor_self]
  · change bxor (unitVec u i) (natToLin (proj (linToNat (unitVec u))) i) = true
    exact (by decide : ∀ b c : Bool, b ≠ c → bxor b c = true) _ _ hi

end Matmul4x4.Proofs.SuffixSeparator
