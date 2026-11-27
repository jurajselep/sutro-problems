import Matmul4x4.Proofs.Algebra

namespace Matmul4x4.Proofs.MixedProductCode

open Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.Algebra

private theorem wedge_comb_rank (ws : List (LinVec × LinVec)) (mask : Nat) :
    ImDimLe (comb quadXorMod (ws.map fun uv => wedge uv.1 uv.2) mask)
      (2 * maskWt ws.length mask) := by
  induction ws generalizing mask with
  | nil => exact imDimLe_zero
  | cons uv ws ih =>
    simp only [List.length_cons, List.map_cons, comb, maskWt_succ]
    by_cases bit : mask % 2 = 1
    · have bit' : (mask % 2 == 1) = true := by simp [bit]
      simp only [bit', ite_true]
      exact imDimLe_mono (by omega)
        (imDimLe_add (imDimLe_wedge uv.1 uv.2) (ih (mask / 2)))
    · have bit' : ¬ (mask % 2 == 1) = true := by simp [bit]
      simp only [bit']
      simpa using ih (mask / 2)

abbrev BinaryMatrix := Fin 4 → Fin 4 → Bool
abbrev Column := Fin 4 → Bool

/-- The polarization bound behind Shpilka's Lemma 8, applied to a span of
    mixed products with any binary output mask. -/
theorem output_mask_rank_bound (ws : List (LinVec × LinVec))
    (hspan : ∀ i j : Fin 4, InSpan quadXorMod (ws.map fun uv => wedge uv.1 uv.2) (cOut i j))
    (a : BinaryMatrix) :
    ∃ mask < pow2 ws.length,
      comb quadXorMod (ws.map fun uv => wedge uv.1 uv.2) mask = omegaMat4 a ∧
      ImDimLe (omegaMat4 a) (2 * maskWt ws.length mask) := by
  have h : InSpan quadXorMod (ws.map fun uv => wedge uv.1 uv.2) (omegaMat4 a) := by
    unfold omegaMat4
    generalize finList 16 = indices
    induction indices with
    | nil => exact inSpan_zero quadXorMod _
    | cons idx indices ih =>
      apply inSpan_add quadXorMod _ _ ih
      let i : Fin 4 := ⟨idx.val / 4, by omega⟩
      let j : Fin 4 := ⟨idx.val % 4, by omega⟩
      change InSpan quadXorMod _ (qScale (a i j) (cOut i j))
      cases a i j
      · rw [show qScale false (cOut i j) = qZero by rfl]
        exact inSpan_zero quadXorMod _
      · rw [show qScale true (cOut i j) = cOut i j by
          funext x y; simp [qScale]]
        exact hspan i j
  obtain ⟨mask, hmask, hcomb⟩ := h
  rw [List.length_map] at hmask
  exact ⟨mask, hmask, hcomb, hcomb ▸ wedge_comb_rank ws mask⟩

def columnSpace : XorMod Column where
  zero := fun _ => false
  add a b := fun i => bxor (a i) (b i)
  add_zero a := by funext i; exact bxor_false (a i)
  zero_add a := by funext i; exact false_bxor (a i)
  add_comm a b := by funext i; exact bxor_comm (a i) (b i)
  add_assoc a b c := by funext i; exact bxor_assoc (a i) (b i) (c i)
  add_self a := by funext i; exact bxor_self (a i)

/-- The standard column rank is at most `r` if `r` generators span the columns. -/
def ColumnRankLe (a : BinaryMatrix) (r : Nat) : Prop :=
  ∃ gs : List Column, gs.length ≤ r ∧ ∀ j, InSpan columnSpace gs (fun i => a i j)

private def affineBit (a b c d : Bool) (x : Fin 8) : Bool :=
  bxor a (bxor (b && (x.val % 2 == 1))
    (bxor (c && (x.val / 2 % 2 == 1)) (d && (x.val / 4 % 2 == 1))))

private theorem affineBit_add (a b c d a' b' c' d' : Bool) (x : Fin 8) :
    affineBit (bxor a a') (bxor b b') (bxor c c') (bxor d d') x =
    bxor (affineBit a b c d x) (affineBit a' b' c' d' x) := by
  unfold affineBit
  cases (x.val % 2 == 1) <;> cases (x.val / 2 % 2 == 1) <;>
    cases (x.val / 4 % 2 == 1) <;>
    cases a <;> cases b <;> cases c <;> cases d <;>
    cases a' <;> cases b' <;> cases c' <;> cases d' <;> rfl

private def columnWeight (a b c d : Bool) : Nat :=
  ((finList 8).filter (affineBit a b c d)).length

private theorem columnWeight_lower (a b c d : Bool) :
    4 * (a || b || c || d).toNat ≤ columnWeight a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Four copies of the length-eight affine-function code, one per matrix column. -/
def code (a : BinaryMatrix) : List Bool :=
  (finList 4).flatMap fun j => (finList 8).map (affineBit (a 0 j) (a 1 j) (a 2 j) (a 3 j))

def weight (bits : List Bool) : Nat := (bits.filter id).length

private theorem columns4 : finList 4 = [0, 1, 2, 3] := by decide

theorem code_length (a : BinaryMatrix) : (code a).length = 32 := by
  simp [code, columns4, List.length_map]
  decide

/-- Coordinatewise linearity over GF(2). -/
theorem code_add (a b : BinaryMatrix) :
    code (fun i j => bxor (a i j) (b i j)) = List.zipWith bxor (code a) (code b) := by
  simp only [code, columns4, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have points : finList 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  simp only [points, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.zipWith_cons_cons, List.zipWith_nil_left, affineBit_add]

private def nonzeroColumn (a : BinaryMatrix) (j : Fin 4) : Bool :=
  a 0 j || a 1 j || a 2 j || a 3 j

private theorem nonzeroColumn_false (a : BinaryMatrix) (j : Fin 4)
    (h : nonzeroColumn a j = false) : (fun i => a i j) = columnSpace.zero := by
  simp only [nonzeroColumn, Bool.or_eq_false_iff] at h
  funext i
  have hi : i ∈ ([0, 1, 2, 3] : List (Fin 4)) := columns4 ▸ mem_finList i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

private theorem support_rank (a : BinaryMatrix) :
    ColumnRankLe a ((finList 4).filter (nonzeroColumn a)).length := by
  let support := (finList 4).filter (nonzeroColumn a)
  let gs := support.map (fun j i => a i j)
  refine ⟨gs, by simp [gs, support], fun j => ?_⟩
  cases h : nonzeroColumn a j
  · rw [nonzeroColumn_false a j h]
    exact inSpan_zero columnSpace gs
  · exact inSpan_mem columnSpace gs (List.mem_map.mpr
      ⟨j, List.mem_filter.mpr ⟨mem_finList j, h⟩, rfl⟩)

/-- The witness meets Shpilka's rank-weight requirement: its weight divided by four
    bounds the column rank of every mask. -/
theorem code_rank_bound (a : BinaryMatrix) : ColumnRankLe a (weight (code a) / 4) := by
  obtain ⟨gs, hlen, hspan⟩ := support_rank a
  have hsum : 4 * ((finList 4).filter (nonzeroColumn a)).length ≤ weight (code a) := by
    have aux (js : List (Fin 4)) :
        4 * (js.filter (nonzeroColumn a)).length ≤
          weight (js.flatMap fun j => (finList 8).map (affineBit (a 0 j) (a 1 j) (a 2 j) (a 3 j))) := by
      induction js with
      | nil => simp [weight]
      | cons j js ih =>
        have h := columnWeight_lower (a 0 j) (a 1 j) (a 2 j) (a 3 j)
        change 4 * (nonzeroColumn a j).toNat ≤ _ at h
        simp only [List.flatMap_cons, weight, List.filter_append, List.length_append,
          List.filter_map, Function.comp_def, id_eq, List.length_map] at *
        change 4 * ((j :: js).filter (nonzeroColumn a)).length ≤
          columnWeight (a 0 j) (a 1 j) (a 2 j) (a 3 j) + _
        cases hb : nonzeroColumn a j <;> simp [hb] at h ⊢ <;> omega
    exact aux (finList 4)
  exact ⟨gs, by omega, hspan⟩

end Matmul4x4.Proofs.MixedProductCode
