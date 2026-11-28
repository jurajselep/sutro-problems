import Matmul4x4.Proofs.DependencyPaths

namespace Matmul4x4.Proofs.RankLossPivots

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.DependencyPaths

/-- Embed the 32 linear coordinates in the first 32 ports. -/
def linearPorts (v : LinVec) (j : Nat) : Bool :=
  if h : j < 32 then v ⟨j,h⟩ else false

private theorem linearPorts_zero : linearPorts vZero = portSpace.zero := by
  funext j
  simp [linearPorts, vZero, portSpace]

private theorem linearPorts_add (x y : LinVec) :
    linearPorts (vAdd x y) = portSpace.add (linearPorts x) (linearPorts y) := by
  funext j
  by_cases hj : j < 32 <;> simp [linearPorts, portSpace, vAdd, hj] <;> rfl

private theorem linearPorts_comb_span (gs : List (Nat → Bool)) (xs : List LinVec)
    (hread : ∀ v ∈ xs, InSpan portSpace gs (linearPorts v)) (mask : Nat) :
    InSpan portSpace gs (linearPorts (comb linXorMod xs mask)) := by
  induction xs generalizing mask with
  | nil => exact linearPorts_zero ▸ inSpan_zero portSpace gs
  | cons x tail ih =>
    have hr := ih (fun y hy => hread y (List.Mem.tail _ hy)) (mask / 2)
    simp only [comb]
    split
    · change InSpan portSpace gs (linearPorts (vAdd x _))
      rw [linearPorts_add]
      exact inSpan_add portSpace gs (hread x (List.Mem.head _)) hr
    · exact hr

private def portUnit (i : Fin 36) : Nat → Bool := fun j => i.val == j

def witnesses : List (Nat → Bool) := (finList 36).map portUnit

theorem witnesses_len : witnesses.length = 36 := by simp [witnesses, length_finList]

theorem witnesses_pivot (i j : Nat) (hi : i < 36) (_hj : j < 36) :
    nthDef portSpace.zero witnesses i j = (i == j) := by
  rw [show nthDef portSpace.zero witnesses i = portUnit ⟨i,hi⟩ from
    nthDef_finList_map portSpace.zero portUnit ⟨i,hi⟩]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem expected_linear_zero :
    ∀ (i j : Fin 4) (x : Fin 32), lOfPoly (nthDef [] (expectedMatmulOutputs 4)
      (4*i.val+j.val)) x = false := by decide

private theorem lower_unit (i : Fin 36) (hi : i.val < 32) :
    linearPorts (unitVec ⟨i.val,hi⟩) = portUnit i := by
  funext j
  by_cases hj : j < 32
  · simp only [linearPorts, hj, dite_true, unitVec, portUnit]
    change (j == i.val) = (i.val == j)
    exact BEq.comm
  · simp [linearPorts, portUnit, hj, show i.val ≠ j by omega]

private theorem upper_unit (dual : LinVec → Bool) (coord : Fin 4 → Fin 32)
    (row col : Fin 4 → Fin 4)
    (hp : ∀ j t : Fin 4, dual (iota (cOut (row j) (col j)) (coord t)) = (j == t))
    (i : Fin 36) (hi : 32 ≤ i.val) (t : Fin 4) (ht : t.val = i.val - 32) :
    rankLossProjection dual coord (nthDef [] (expectedMatmulOutputs 4)
      (4*(row t).val + (col t).val)) = portUnit i := by
  funext j
  by_cases hj : j < 32
  · simp [rankLossProjection, portUnit, hj, expected_linear_zero, show i.val ≠ j by omega]
  · by_cases hk : j - 32 < 4
    · simp only [rankLossProjection, hj, dite_false, hk, dite_true, qOfPoly_expected, hp, portUnit]
      change (t.val == j - 32) = (i.val == j)
      by_cases hij : i.val = j
      · simp [ht, hij]
      · have hdiff : t.val ≠ j-32 := by omega
        rw [beq_false_of_ne' hdiff, beq_false_of_ne' hij]
    · simp [rankLossProjection, portUnit, hj, hk, show i.val ≠ j by omega]

/-- A linear pivot uses its corresponding pure direction. A quadratic pivot
uses only the final outputs. -/
theorem witness_at_span (p : Program) {f : Mem} {cf : Nat}
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (dual : LinVec → Bool) (coord : Fin 4 → Fin 32) (row col : Fin 4 → Fin 4)
    (hp : ∀ j t : Fin 4, dual (iota (cOut (row j) (col j)) (coord t)) = (j == t))
    (ops : List LinVec) (i : Fin 36)
    (hunit : ∀ hi : i.val < 32, InSpan linXorMod ops (unitVec ⟨i.val,hi⟩))
    (gs : List (Nat → Bool)) (hreads : ∀ v ∈ ops, InSpan portSpace gs (linearPorts v))
    (hfinal : ∀ a ∈ p.outputs, ∀ v, memGet f a = some v →
      InSpan portSpace gs (rankLossProjection dual coord v)) :
    InSpan portSpace gs (nthDef portSpace.zero witnesses i.val) := by
  rw [show nthDef portSpace.zero witnesses i.val = portUnit i from
    nthDef_finList_map portSpace.zero portUnit i]
  by_cases hi : i.val < 32
  · rw [← lower_unit i hi]
    obtain ⟨mask, _, hm⟩ := hunit hi
    rw [← hm]
    exact linearPorts_comb_span gs ops hreads mask
  · let t : Fin 4 := ⟨i.val-32, by omega⟩
    rw [← upper_unit dual coord row col hp i (by omega) t rfl]
    let idx := 4*(row t).val + (col t).val
    obtain ⟨hlen, _, hout⟩ := collectOutputs_props p.outputs hc
    rw [expectedMatmulOutputs4_len] at hlen
    have hidx : idx < p.outputs.length := by
      change 4*(row t).val + (col t).val < p.outputs.length
      omega
    exact hfinal _ (nthDef_mem 0 p.outputs idx hidx) _ (hout idx hidx)

/-- The pure directions and four contracted outputs span all 36 pivots. -/
theorem witnesses_span (p : Program) {f : Mem} {cf : Nat}
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (dual : LinVec → Bool) (coord : Fin 4 → Fin 32) (row col : Fin 4 → Fin 4)
    (hp : ∀ j t : Fin 4, dual (iota (cOut (row j) (col j)) (coord t)) = (j == t))
    (ops : List LinVec) (hunits : ∀ i : Fin 32, InSpan linXorMod ops (unitVec i))
    (gs : List (Nat → Bool)) (hreads : ∀ v ∈ ops, InSpan portSpace gs (linearPorts v))
    (hfinal : ∀ a ∈ p.outputs, ∀ v, memGet f a = some v →
      InSpan portSpace gs (rankLossProjection dual coord v)) :
    ∀ w ∈ witnesses, InSpan portSpace gs w := by
  intro w hw
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
  have h := witness_at_span p hc dual coord row col hp ops i
    (fun hi => hunits ⟨i.val,hi⟩) gs hreads hfinal
  simpa only [witnesses, nthDef_finList_map portSpace.zero portUnit i] using h

end Matmul4x4.Proofs.RankLossPivots
