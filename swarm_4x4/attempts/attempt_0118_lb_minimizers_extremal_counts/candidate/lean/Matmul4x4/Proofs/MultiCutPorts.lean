import Matmul4x4.Proofs.DependencyPaths

namespace Matmul4x4.Proofs.MultiCutPorts
open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.Algebra
open Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.TierDecomp Matmul4x4.Proofs.FourUse
open Matmul4x4.Proofs.LoomisWhitney Matmul4x4.Proofs.CutwidthM1 Matmul4x4.Proofs.DependencyPaths

/-- The first 32 coordinates are linear coefficients. Each remaining coordinate
    can select its own functional and contraction column. -/
def stacked (dual : Nat → LinVec → Bool) (column : Nat → Fin 32) (v : Poly) (j : Nat) :=
  if hj : j < 32 then lOfPoly v ⟨j,hj⟩ else dual j (iota (qOfPoly v) (column j))

theorem stacked_add (dual : Nat → LinVec → Bool) (column : Nat → Fin 32)
    (ha : ∀ j x y, dual j (vAdd x y) = bxor (dual j x) (dual j y)) (x y : Poly) :
    stacked dual column (polyAdd x y) = portSpace.add (stacked dual column x) (stacked dual column y) := by
  funext j; change stacked _ _ _ j = bxor (stacked _ _ _ j) (stacked _ _ _ j)
  unfold stacked; split
  · rw [lOfPoly_polyAdd]; rfl
  · rw [qOfPoly_polyAdd, ← ha]; rfl

theorem stacked_sub (dual : Nat → LinVec → Bool) (column : Nat → Fin 32)
    (ha : ∀ j x y, dual j (vAdd x y) = bxor (dual j x) (dual j y)) (x y : Poly) :
    stacked dual column (polySub x y) = portSpace.add (stacked dual column x) (stacked dual column y) := by
  funext j; change stacked _ _ _ j = bxor (stacked _ _ _ j) (stacked _ _ _ j)
  unfold stacked; split
  · rw [lOfPoly_polySub]; rfl
  · rw [qOfPoly_polySub, ← ha]; rfl

/-- A nonzero product whose operand forms are annihilated by every functional
    contributes zero in the joint projected space. -/
theorem product_zero (dual : Nat → LinVec → Bool) (column : Nat → Fin 32)
    (hz : ∀ j, dual j vZero = false)
    (ha : ∀ j x y, dual j (vAdd x y) = bxor (dual j x) (dual j y))
    {x y z : Poly} (hl : lOfPoly z = vZero) (hq : qOfPoly z = wedge (lOfPoly x) (lOfPoly y))
    (hk : qOfPoly z ≠ qZero → ∀ j, dual j (lOfPoly x) = false ∧ dual j (lOfPoly y) = false) :
    stacked dual column z = portSpace.zero := by
  have hscale (j : Nat) (v : LinVec) (hv : dual j v = false) (b : Bool) : dual j (vScale b v) = false := by
    cases b
    · exact hz j
    · have he : vScale true v = v := by funext t; simp [vScale]
      rw [he]; exact hv
  funext j; change stacked _ _ _ j = false; unfold stacked; split
  · rw [hl]; rfl
  · by_cases h : qOfPoly z = qZero
    · rw [h]; exact hz j
    · rw [hq,iota_wedge,ha,hscale j _ (hk h j).2,hscale j _ (hk h j).1]; rfl

/-- A port certificate for the middle interval and one for the suffix charge
    disjoint reads. No assumption on the overlap of their live addresses is needed. -/
theorem disjoint_cut_charges (p : Program) (pre middle tail : List Inst) (S a b : Nat)
    (hs : p.ops = pre ++ middle ++ tail)
    (ha : a ≤ countGt S (allSrcs middle)) (hb : b ≤ countGt S (allSrcs tail) + exitReadsAbove S p) :
    countGt S (allSrcs pre) + a + b ≤ opsReadsAbove S p + exitReadsAbove S p := by
  unfold opsReadsAbove
  rw [hs,sumList_append,sumList_append,sumList_ops_eq_countGt_allSrcs,sumList_ops_eq_countGt_allSrcs,
    sumList_ops_eq_countGt_allSrcs]
  omega

end Matmul4x4.Proofs.MultiCutPorts
