import Matmul4x4.Proofs.CharacterCount

namespace WeightedProjection
open Matmul4x4.Proofs.Pigeonhole

private def characters : List Nat := (List.range 15).map (· + 1)

/-- Integer numerators of a nonuniform rational distribution of mass one. -/
private def weight (f : Nat) : Nat :=
  if f = 1 then 11 else if f = 2 then 9 else 10

private theorem weighted_sum (a b : Nat → Nat) (xs : List Nat)
    (h : ∀ f ∈ xs, a f ≤ b f) :
    sumList (fun f => weight f * a f) xs ≤ sumList (fun f => weight f * b f) xs := by
  apply sumList_le
  intro f hf
  exact Nat.mul_le_mul_left _ (h f hf)

private theorem sum_mul (a b : Nat → Nat) (xs : List Nat) (k : Nat) :
    sumList (fun f => a f * (k * b f)) xs = k * sumList (fun f => a f * b f) xs := by
  induction xs with
  | nil => simp [sumList]
  | cons f xs ih =>
    simp only [sumList_cons, ih, Nat.mul_add]
    rw [Nat.mul_left_comm]

private theorem constant_term (xs : List Nat) (k : Nat) :
    sumList (fun f => weight f * k) xs = k * sumList weight xs := by
  induction xs with
  | nil => simp [sumList]
  | cons f xs ih =>
    simp only [sumList_cons, ih, Nat.mul_add, Nat.mul_comm (weight f) k]

private theorem weight_ge (f : Nat) : 9 ≤ weight f := by
  unfold weight
  split <;> (first | omega | split <;> omega)

/-- Conditional dual replay for the weighted GF(16) adjacencies. The
    graph-side hypotheses give the defect bound and positive inactive loss. -/
theorem exclude_cap (P D defect bad : Nat) (loss : Nat → Nat)
    (hproj : ∀ f ∈ characters, 56 + 2 * loss f ≤ D + defect)
    (hdefect : 3 * defect + D ≤ 2 * P + 2 * bad)
    (hinactive : 6 * bad ≤ sumList loss characters)
    (hpositive : 1 ≤ sumList loss characters) :
    85 ≤ P + D := by
  have hsum := weighted_sum _ _ characters hproj
  simp only [Nat.mul_add, sumList_add, constant_term, sum_mul] at hsum
  have h150 : sumList weight characters = 150 := by decide
  rw [h150] at hsum
  have hlower := sumList_le (fun f => 9 * loss f) (fun f => weight f * loss f)
    characters (fun f _ => Nat.mul_le_mul_right _ (weight_ge f))
  have hfactor (xs : List Nat) :
      sumList (fun f => 9 * loss f) xs = 9 * sumList loss xs := by
    induction xs with
    | nil => simp [sumList]
    | cons f xs ih => simp only [sumList_cons, ih, Nat.mul_add]
  rw [hfactor] at hlower
  by_cases hb : bad = 0
  · omega
  · omega

#print axioms exclude_cap
end WeightedProjection
