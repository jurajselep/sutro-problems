import Matmul4x4.Proofs.RankLossResult

namespace Matmul4x4.Proofs.NestedKernel

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.DependencyPaths
open Matmul4x4.Proofs.RankLossPivots

def linearPart (v : Nat → Bool) : Nat → Bool :=
  fun j => if j < 32 then v j else false

theorem linearPart_comb (gs : List (Nat → Bool)) (mask : Nat) :
    comb portSpace (gs.map linearPart) mask = linearPart (comb portSpace gs mask) := by
  induction gs generalizing mask with
  | nil => funext j; simp [comb, linearPart, portSpace]
  | cons x xs ih =>
    simp only [List.map_cons, comb, ih]
    split
    · funext j
      by_cases h : j < 32 <;> simp [linearPart, portSpace, h] <;> rfl
    · rfl

def unitPort (i : Nat) : Nat → Bool := fun j => i == j

/-- One pure quadratic port adds a register beyond the full linear span,
even when the linear basis is recovered from mixed carriers. -/
theorem linear_and_quadratic_slots (gs : List (Nat → Bool))
    (bounded : ∀ g ∈ gs, ∀ j, 32 < j → g j = false)
    (linear : ∀ i, i < 32 → InSpan portSpace (gs.map linearPart) (unitPort i))
    (quadratic : InSpan portSpace gs (unitPort 32)) :
    33 ≤ gs.length := by
  let ws := (finList 33).map (fun i => unitPort i.val)
  have hw : ws.length = 33 := by simp [ws, length_finList]
  rw [← hw]
  apply pivots_le_length portSpace gs ws (fun j v => v j) (fun _ => rfl) (fun _ _ _ => rfl)
  · intro i j hi _
    have hi' : i < 33 := by omega
    rw [show nthDef portSpace.zero ws i = unitPort i from
      nthDef_finList_map portSpace.zero (fun i : Fin 33 => unitPort i.val) ⟨i,hi'⟩]
    rfl
  · intro w hwmem
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hwmem
    by_cases hi : i.val < 32
    · obtain ⟨m, hm, he⟩ := linear i.val hi
      rw [List.length_map] at hm
      rw [linearPart_comb] at he
      let v := comb portSpace gs m
      have hv : InSpan portSpace gs v := ⟨m,hm,rfl⟩
      have hz (j : Nat) (hj : 32 < j) : v j = false := by
        dsimp [v]
        exact eval_comb_false_of_all_false portSpace gs (fun g => g j)
          rfl (fun _ _ => rfl) (fun g hg => bounded g hg j hj) m
      have eq (t : Bool) (h : v 32 = t) :
          (if t then portSpace.add v (unitPort 32) else v) = unitPort i.val := by
        funext j
        by_cases hj : j < 32
        · have hh := congrFun he j
          have hh' : v j = unitPort i.val j := by simpa [linearPart, hj, v] using hh
          cases t <;> simpa [portSpace, unitPort, bxor_false, beq_false_of_ne' (show 32 ≠ j by omega)] using hh'
        · by_cases hje : j = 32
          · subst j
            cases t <;> simp [portSpace, unitPort, h, show i.val ≠ 32 by omega, bxor]
          · have hj' : 32 < j := by omega
            cases t <;> simp [portSpace, unitPort, bxor_false, hz j hj', beq_false_of_ne' (show 32 ≠ j by omega),
              beq_false_of_ne' (show i.val ≠ j by omega)]
      cases ht : v 32
      · rw [← eq false ht]
        exact hv
      · rw [← eq true ht]
        exact inSpan_add portSpace gs hv quadratic
    · have hie : i.val = 32 := by omega
      simpa only [hie] using quadratic

end Matmul4x4.Proofs.NestedKernel
