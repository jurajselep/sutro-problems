/-
  Wave 4 Creation-Hierarchy Clustering & Dual-Threshold Plotkin Lower Bounds (`LB ≥ 366`):
  1. `buildCreations_lowCost_bound`: every creation record in `buildCreations` comes from a distinct
     `.add`/`.sub` step with `s1 ≠ s2` and `q1 ≠ qZero, q2 ≠ qZero`, paying `recLowCost r` in
     `traceCount isLowQ 0` in addition to `recHighCost r` in `traceCount isHighQ 0`, so
     `traceCount isLowQ 0 + traceCount isHighQ 0 ≥ 2 * recs.length`.
  2. `cOut_noncollinear_not_imDimLe_15` & `cOut_pair15_clique_le_4`: any two outputs `cOut i1 j1`,
     `cOut i2 j2` in different rows and columns (`i1 ≠ i2 ∧ j1 ≠ j2`) have a `16 × 16` identity
     submatrix (`ImDim ≥ 16`), hence any subset of `cOutList` with pairwise `ImDimLe (q1 + q2) 15`
     has size `≤ 4` (4-per-Base Clique Lemma).
  3. `weighted_plotkin_f16`, `plotkin_d4_bound`, & `plotkin_d6_bound`: parametric `F_{16}` Plotkin
     bound yielding both `4 * |B34| + 2 * TypeS_{≥5} ≥ 60` (`d = 4`) and
     `6 * |M56| + 8 * BB_{≥7} + 4 * BM_BH_{≥7} + 2 * LM_LH_{≥7} ≥ 60` (`d = 6`).
  4. `creation_cluster_bounds`: combining `R_ext` linear independence (`|B34| + |H5_non| + m_in ≥ 16`),
     `extParent` disjointness (`|H5_non| ≥ o_S + m_in`), and `d = 4` Plotkin (`2 * |B34| + h_S + o_S ≥ 30`)
     gives `3 * (|B34| + |H5_non|) ≥ 46`, hence `|B34| + |H5_non| ≥ 16`, `recs.length ≥ 32`,
     `LowQ_0 + HighQ_0 ≥ 64`, `QNZ_1 ≥ 32`, `QNZ_0 + QNZ_1 ≥ 96`, and `p.cost ≥ 366`.
-/
import Matmul4x4.Locked.Spec
import Matmul4x4.Proofs.Pigeonhole
import Matmul4x4.Proofs.TierDecomp
import Matmul4x4.Proofs.Algebra
import Matmul4x4.Proofs.SpaceTime
import Matmul4x4.Proofs.FourUse

namespace Matmul4x4.Proofs.CreationCluster

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse

/-! ### Part 0: Computable Finite Pivot & Plotkin Checks (Before `open Classical`) -/

def row16Nat (i1 j1 i2 j2 s : Nat) : Nat :=
  if s < 8 then row8Nat i1 j1 s else row8Nat i2 j2 (s - 8)

def col16Nat (i1 j1 i2 j2 t : Nat) : Nat :=
  if t < 8 then col8Nat i1 j1 t else col8Nat i2 j2 (t - 8)

private theorem cOutNat_diag8_all :
    (finList 16).all (fun id0 =>
      (finList 8).all (fun sf =>
        (finList 8).all (fun tf =>
          let i0 := id0.val / 4
          let j0 := id0.val % 4
          cOutNat i0 j0 (row8Nat i0 j0 sf.val) (col8Nat i0 j0 tf.val) == (sf.val == tf.val)))) = true := by
  decide

private theorem plotkin_col_le_8_all' :
    [false, true].all (fun x0 =>
      [false, true].all (fun x1 =>
        [false, true].all (fun x2 =>
          [false, true].all (fun x3 =>
            decide (sumList (fun (f : Fin 16) =>
              let b0 := (f.val % 2 == 1)
              let b1 := ((f.val / 2) % 2 == 1)
              let b2 := ((f.val / 4) % 2 == 1)
              let b3 := ((f.val / 8) % 2 == 1)
              if bxor (bxor (b0 && x0) (b1 && x1)) (bxor (b2 && x2) (b3 && x3)) then 1 else 0)
              (finList 16) ≤ 8))))) = true := by
  decide

private theorem plotkin_col_le_8' (x0 x1 x2 x3 : Bool) :
    sumList (fun (f : Fin 16) =>
      let b0 := (f.val % 2 == 1)
      let b1 := ((f.val / 2) % 2 == 1)
      let b2 := ((f.val / 4) % 2 == 1)
      let b3 := ((f.val / 8) % 2 == 1)
      if bxor (bxor (b0 && x0) (b1 && x1)) (bxor (b2 && x2) (b3 && x3)) then 1 else 0)
      (finList 16) ≤ 8 := by
  have hall := plotkin_col_le_8_all'
  rw [List.all_eq_true] at hall
  have hx0 : x0 ∈ [false, true] := by cases x0 <;> simp
  have hx1 : x1 ∈ [false, true] := by cases x1 <;> simp
  have hx2 : x2 ∈ [false, true] := by cases x2 <;> simp
  have hx3 : x3 ∈ [false, true] := by cases x3 <;> simp
  have h1 := hall x0 hx0; rw [List.all_eq_true] at h1
  have h2 := h1 x1 hx1; rw [List.all_eq_true] at h2
  have h3 := h2 x2 hx2; rw [List.all_eq_true] at h3
  exact of_decide_eq_true (h3 x3 hx3)

/-! ### Part 1: Non-Collinear Output Pairs (`ImDim ≥ 16`) & 4-per-Base Clique Lemma -/

open Classical

private theorem qAdd_zero_cc (x : QuadForm) : qAdd x qZero = x := by funext a b; exact bxor_false (x a b)
private theorem zero_qAdd_cc (x : QuadForm) : qAdd qZero x = x := by funext a b; exact false_bxor (x a b)
private theorem qAdd_comm_cc (x y : QuadForm) : qAdd x y = qAdd y x := by funext a b; exact bxor_comm (x a b) (y a b)
private theorem qAdd_assoc_cc (x y z : QuadForm) : qAdd (qAdd x y) z = qAdd x (qAdd y z) := by
  funext a b; exact bxor_assoc (x a b) (y a b) (z a b)
private theorem qAdd_self_cc (x : QuadForm) : qAdd x x = qZero := by funext a b; exact bxor_self (x a b)

private theorem row8_col8_lt_32 {i0 j0 : Nat} (hi : i0 < 4) (hj : j0 < 4) (s : Nat) :
    row8Nat i0 j0 s < 32 ∧ col8Nat i0 j0 s < 32 := by
  cases s with
  | zero => simp only [row8Nat, col8Nat]; omega
  | succ s1 => cases s1 with
    | zero => simp only [row8Nat, col8Nat]; omega
    | succ s2 => cases s2 with
      | zero => simp only [row8Nat, col8Nat]; omega
      | succ s3 => cases s3 with
        | zero => simp only [row8Nat, col8Nat]; omega
        | succ s4 => cases s4 with
          | zero => simp only [row8Nat, col8Nat]; omega
          | succ s5 => cases s5 with
            | zero => simp only [row8Nat, col8Nat]; omega
            | succ s6 => cases s6 with
              | zero => simp only [row8Nat, col8Nat]; omega
              | succ _ => simp only [row8Nat, col8Nat]; omega

theorem row16_col16_lt_32 (i1 j1 i2 j2 : Fin 4) (sf : Fin 16) :
    row16Nat i1.val j1.val i2.val j2.val sf.val < 32 ∧
    col16Nat i1.val j1.val i2.val j2.val sf.val < 32 := by
  unfold row16Nat col16Nat
  by_cases hs : sf.val < 8
  · rw [if_pos hs, if_pos hs]
    exact row8_col8_lt_32 i1.isLt j1.isLt sf.val
  · rw [if_neg hs, if_neg hs]
    exact row8_col8_lt_32 i2.isLt j2.isLt (sf.val - 8)

private theorem cOutNat_diag8 (id0 : Fin 16) {s t : Nat} (hs : s < 8) (ht : t < 8) :
    cOutNat (id0.val / 4) (id0.val % 4)
      (row8Nat (id0.val / 4) (id0.val % 4) s)
      (col8Nat (id0.val / 4) (id0.val % 4) t) = (s == t) := by
  have h := forall_fin_of_all _ (forall_fin_of_all _
    (forall_fin_of_all _ cOutNat_diag8_all id0) ⟨s, hs⟩) ⟨t, ht⟩
  exact eq_of_beq h

private theorem cOutNat_eq_false_of_miss_row {qi qj r : Nat} ( c : Nat )
    (hmiss : ∀ k < 4, r ≠ 4 * qi + k ∧ r ≠ 16 + 4 * k + qj) :
    cOutNat qi qj r c = false := by
  obtain ⟨h0a, h0b⟩ := hmiss 0 (by omega)
  obtain ⟨h1a, h1b⟩ := hmiss 1 (by omega)
  obtain ⟨h2a, h2b⟩ := hmiss 2 (by omega)
  obtain ⟨h3a, h3b⟩ := hmiss 3 (by omega)
  unfold cOutNat
  simp only [beq_false_of_ne' h0a, beq_false_of_ne' h0b,
             beq_false_of_ne' h1a, beq_false_of_ne' h1b,
             beq_false_of_ne' h2a, beq_false_of_ne' h2b,
             beq_false_of_ne' h3a, beq_false_of_ne' h3b,
             Bool.false_and, Bool.and_false, Bool.or_false]
  rfl

private theorem cOutNat_eq_false_of_miss_col {qi qj c : Nat} (r : Nat)
    (hmiss : ∀ k < 4, c ≠ 4 * qi + k ∧ c ≠ 16 + 4 * k + qj) :
    cOutNat qi qj r c = false := by
  obtain ⟨h0a, h0b⟩ := hmiss 0 (by omega)
  obtain ⟨h1a, h1b⟩ := hmiss 1 (by omega)
  obtain ⟨h2a, h2b⟩ := hmiss 2 (by omega)
  obtain ⟨h3a, h3b⟩ := hmiss 3 (by omega)
  unfold cOutNat
  simp only [beq_false_of_ne' h0a, beq_false_of_ne' h0b,
             beq_false_of_ne' h1a, beq_false_of_ne' h1b,
             beq_false_of_ne' h2a, beq_false_of_ne' h2b,
             beq_false_of_ne' h3a, beq_false_of_ne' h3b,
             Bool.false_and, Bool.and_false, Bool.or_false]
  rfl

private theorem row8_miss_other {qi qj ir jr s : Nat}
    (hqi : qi < 4) (hqj : qj < 4) (hir : ir < 4) (hjr : jr < 4)
    (hrow : qi ≠ ir) (hcol : qj ≠ jr) (hs : s < 8) :
    ∀ k < 4, row8Nat ir jr s ≠ 4 * qi + k ∧ row8Nat ir jr s ≠ 16 + 4 * k + qj := by
  intro k hk
  have hs8 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 := by omega
  rcases hs8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [row8Nat]; omega)

private theorem col8_miss_other {qi qj ic jc t : Nat}
    (hqi : qi < 4) (hqj : qj < 4) (hic : ic < 4) (hjc : jc < 4)
    (hrow : qi ≠ ic) (hcol : qj ≠ jc) (ht : t < 8) :
    ∀ k < 4, col8Nat ic jc t ≠ 4 * qi + k ∧ col8Nat ic jc t ≠ 16 + 4 * k + qj := by
  intro k hk
  have ht8 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases ht8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [col8Nat]; omega)

/-- Any two outputs `cOutIdx id1`, `cOutIdx id2` in different rows and different columns
    have `16 × 16` full rank, i.e. `¬ ImDimLe (qAdd (cOutIdx id1) (cOutIdx id2)) 15`. -/
theorem cOut_noncollinear_not_imDimLe_15 {id1 id2 : Fin 16}
    (hrow : id1.val / 4 ≠ id2.val / 4) (hcol : id1.val % 4 ≠ id2.val % 4) :
    ¬ ImDimLe (qAdd (cOutIdx id1) (cOutIdx id2)) 15 := by
  intro ⟨gs, hlen, hspan⟩
  let fi1 : Fin 4 := ⟨id1.val / 4, by omega⟩
  let fj1 : Fin 4 := ⟨id1.val % 4, by omega⟩
  let fi2 : Fin 4 := ⟨id2.val / 4, by omega⟩
  let fj2 : Fin 4 := ⟨id2.val % 4, by omega⟩
  let qSum := qAdd (cOutIdx id1) (cOutIdx id2)
  let rFin (sf : Fin 16) : Fin 32 :=
    ⟨row16Nat fi1.val fj1.val fi2.val fj2.val sf.val, (row16_col16_lt_32 fi1 fj1 fi2 fj2 sf).1⟩
  let cFin (tf : Fin 16) : Fin 32 :=
    ⟨col16Nat fi1.val fj1.val fi2.val fj2.val tf.val, (row16_col16_lt_32 fi1 fj1 fi2 fj2 tf).2⟩
  let vs : List LinVec := (finList 16).map (fun sf => iota qSum (rFin sf))
  let evalCol : Nat → LinVec → Bool := fun t v =>
    if ht : t < 16 then v (cFin ⟨t, ht⟩) else false
  have hvslen : vs.length = 16 := by simp [vs, length_finList]
  have hpiv16 : ∀ s t, s < 16 → t < 16 → evalCol t (nthDef vZero vs s) = (s == t) := by
    intro s t hs ht
    let sf : Fin 16 := ⟨s, hs⟩
    let tf : Fin 16 := ⟨t, ht⟩
    change evalCol tf.val (nthDef vZero ((finList 16).map (fun x => iota qSum (rFin x))) sf.val) = (sf.val == tf.val)
    rw [nthDef_finList_map vZero (fun x => iota qSum (rFin x)) sf]
    dsimp only [evalCol]
    rw [dif_pos tf.isLt]
    dsimp only [iota, qSum, qAdd, cOutIdx]
    rw [cOut_eq_cOutNat, cOut_eq_cOutNat]
    dsimp only [rFin, cFin, fi1, fj1, fi2, fj2, row16Nat, col16Nat]
    by_cases hs8 : s < 8 <;> by_cases ht8 : t < 8
    · rw [if_pos hs8, if_pos ht8]
      rw [cOutNat_diag8 id1 hs8 ht8,
          cOutNat_eq_false_of_miss_row _ (row8_miss_other fi2.isLt fj2.isLt fi1.isLt fj1.isLt (Ne.symm hrow) (Ne.symm hcol) hs8),
          bxor_false]
    · rw [if_pos hs8, if_neg ht8]
      have ht_sub : t - 8 < 8 := by omega
      have hst_ne : s ≠ t := by omega
      rw [cOutNat_eq_false_of_miss_col _ (col8_miss_other fi1.isLt fj1.isLt fi2.isLt fj2.isLt hrow hcol ht_sub),
          cOutNat_eq_false_of_miss_row _ (row8_miss_other fi2.isLt fj2.isLt fi1.isLt fj1.isLt (Ne.symm hrow) (Ne.symm hcol) hs8),
          beq_false_of_ne' hst_ne]; rfl
    · rw [if_neg hs8, if_pos ht8]
      have hs_sub : s - 8 < 8 := by omega
      have hst_ne : s ≠ t := by omega
      rw [cOutNat_eq_false_of_miss_row _ (row8_miss_other fi1.isLt fj1.isLt fi2.isLt fj2.isLt hrow hcol hs_sub),
          cOutNat_eq_false_of_miss_col _ (col8_miss_other fi2.isLt fj2.isLt fi1.isLt fj1.isLt (Ne.symm hrow) (Ne.symm hcol) ht8),
          beq_false_of_ne' hst_ne]; rfl
    · rw [if_neg hs8, if_neg ht8]
      have hs_sub : s - 8 < 8 := by omega
      have ht_sub : t - 8 < 8 := by omega
      rw [cOutNat_eq_false_of_miss_row _ (row8_miss_other fi1.isLt fj1.isLt fi2.isLt fj2.isLt hrow hcol hs_sub),
          cOutNat_diag8 id2 hs_sub ht_sub, false_bxor]
      by_cases hst : s = t
      · dsimp [sf, tf]
        rw [beq_true_of_eq' (congrArg (· - 8) hst), beq_true_of_eq' hst]
      · dsimp [sf, tf]
        have hsub_ne : s - 8 ≠ t - 8 := by omega
        rw [beq_false_of_ne' hsub_ne, beq_false_of_ne' hst]
  have h16_le : vs.length ≤ gs.length := by
    apply pivots_le_length linXorMod gs vs evalCol
    · intro t; dsimp only [evalCol]; by_cases ht : t < 16; { rw [dif_pos ht]; rfl }; { rw [dif_neg ht] }
    · intro t x y; dsimp only [evalCol]; by_cases ht : t < 16; { rw [dif_pos ht, dif_pos ht, dif_pos ht]; rfl }; { rw [dif_neg ht, dif_neg ht, dif_neg ht]; rfl }
    · intro s t hs ht; rw [hvslen] at hs ht; exact hpiv16 s t hs ht
    · intro v hv
      simp only [vs, List.mem_map] at hv
      obtain ⟨sf, _, rfl⟩ := hv
      exact hspan (rFin sf)
  omega

/-- Any `NoDup` subset of `Fin 16` in which every pair shares a row or column has size `≤ 4`. -/
theorem collinear_fin16_le_4 (idxs : List (Fin 16))
    (hnd : NoDup idxs)
    (hrc : ∀ a ∈ idxs, ∀ b ∈ idxs, a.val / 4 = b.val / 4 ∨ a.val % 4 = b.val % 4) :
    idxs.length ≤ 4 := by
  let d0 : Fin 16 := ⟨0, by omega⟩
  by_cases hall_row : ∀ a ∈ idxs, ∀ b ∈ idxs, a.val / 4 = b.val / 4
  · apply inj_le 4 idxs.length (fun i => (nthDef d0 idxs i).val % 4)
    · intro _ _; omega
    · intro i j hi hj hmod
      have hmi := nthDef_mem d0 idxs i hi
      have hmj := nthDef_mem d0 idxs j hj
      have hdiv := hall_row _ hmi _ hmj
      have hfeq : nthDef d0 idxs i = nthDef d0 idxs j := Fin.ext (by omega)
      exact nthDef_inj_of_noDup d0 idxs hnd i j hi hj hfeq
  · have hex_diff : ∃ a ∈ idxs, ∃ b ∈ idxs, a.val / 4 ≠ b.val / 4 := by
      by_cases hex : ∃ a ∈ idxs, ∃ b ∈ idxs, a.val / 4 ≠ b.val / 4
      · exact hex
      · exfalso; apply hall_row
        intro a ha b hb
        exact Classical.byContradiction (fun hne => hex ⟨a, ha, b, hb, hne⟩)
    obtain ⟨a0, ha0, b0, hb0, hrow_ne⟩ := hex_diff
    have hcol0 : a0.val % 4 = b0.val % 4 := by
      rcases hrc a0 ha0 b0 hb0 with hr | hc
      · exact False.elim (hrow_ne hr)
      · exact hc
    have hall_col : ∀ x ∈ idxs, x.val % 4 = a0.val % 4 := by
      intro x hx
      by_cases hxc : x.val % 4 = a0.val % 4
      · exact hxc
      · have hxa : x.val / 4 = a0.val / 4 := by
          rcases hrc x hx a0 ha0 with hr | hc
          · exact hr
          · exact False.elim (hxc hc)
        have hxb : x.val / 4 = b0.val / 4 := by
          rcases hrc x hx b0 hb0 with hr | hc
          · exact hr
          · exact False.elim (hxc (by omega))
        exact False.elim (hrow_ne (by omega))
    apply inj_le 4 idxs.length (fun i => (nthDef d0 idxs i).val / 4)
    · intro i _
      have := (nthDef d0 idxs i).isLt
      omega
    · intro i j hi hj hdiv
      have hci := hall_col _ (nthDef_mem d0 idxs i hi)
      have hcj := hall_col _ (nthDef_mem d0 idxs j hj)
      have hfeq : nthDef d0 idxs i = nthDef d0 idxs j := Fin.ext (by omega)
      exact nthDef_inj_of_noDup d0 idxs hnd i j hi hj hfeq

/-- **4-per-Base Clique Lemma**: Any `NoDup` list of outputs `qs` (`∀ q ∈ qs, q ∈ cOutList`)
    with pairwise `ImDimLe (qAdd q1 q2) 15` has `qs.length ≤ 4`. -/
theorem cOut_pair15_clique_le_4 (qs : List QuadForm)
    (hnd : NoDup qs)
    (hcout : ∀ q ∈ qs, q ∈ cOutList)
    (hpair : ∀ q1 ∈ qs, ∀ q2 ∈ qs, ImDimLe (qAdd q1 q2) 15) :
    qs.length ≤ 4 := by
  let z16 : Fin 16 := ⟨0, by omega⟩
  have hex_idx : ∀ q ∈ qs, ∃ idx : Fin 16, cOutIdx idx = q := by
    intro q hq
    have hm := hcout q hq
    simp only [cOutList, List.mem_map] at hm
    obtain ⟨idx, _, heq⟩ := hm
    exact ⟨idx, heq⟩
  let toIdx (i : Nat) : Fin 16 :=
    if hi : i < qs.length then
      Classical.choose (hex_idx (nthDef qZero qs i) (nthDef_mem qZero qs i hi))
    else z16
  let idxs : List (Fin 16) := (finList qs.length).map (fun k => toIdx k.val)
  have hid_len : idxs.length = qs.length := by simp [idxs, length_finList]
  have hnth_idx : ∀ k : Fin qs.length, cOutIdx (toIdx k.val) = nthDef qZero qs k.val := by
    intro k
    dsimp [toIdx]
    rw [dif_pos k.isLt]
    exact Classical.choose_spec (hex_idx (nthDef qZero qs k.val) (nthDef_mem qZero qs k.val k.isLt))
  have hnd_idxs : NoDup idxs := by
    apply noDup_of_nthDef_inj z16 idxs
    intro i j hi hj heq
    rw [hid_len] at hi hj
    let fi : Fin qs.length := ⟨i, hi⟩
    let fj : Fin qs.length := ⟨j, hj⟩
    have h1 := nthDef_finList_map z16 (fun k : Fin qs.length => toIdx k.val) fi
    have h2 := nthDef_finList_map z16 (fun k : Fin qs.length => toIdx k.val) fj
    change nthDef z16 ((finList qs.length).map (fun k => toIdx k.val)) fi.val =
           nthDef z16 ((finList qs.length).map (fun k => toIdx k.val)) fj.val at heq
    rw [h1, h2] at heq
    have hq_eq : nthDef qZero qs i = nthDef qZero qs j := by
      rw [← hnth_idx fi, ← hnth_idx fj, heq]
    exact nthDef_inj_of_noDup qZero qs hnd i j hi hj hq_eq
  have hrc : ∀ a ∈ idxs, ∀ b ∈ idxs, a.val / 4 = b.val / 4 ∨ a.val % 4 = b.val % 4 := by
    intro a ha b hb
    simp only [idxs, List.mem_map] at ha hb
    obtain ⟨ka, _, rfl⟩ := ha
    obtain ⟨kb, _, rfl⟩ := hb
    by_cases hr : (toIdx ka.val).val / 4 = (toIdx kb.val).val / 4
    · exact Or.inl hr
    · by_cases hc : (toIdx ka.val).val % 4 = (toIdx kb.val).val % 4
      · exact Or.inr hc
      · exfalso
        have hp := hpair (nthDef qZero qs ka.val) (nthDef_mem qZero qs ka.val ka.isLt)
                         (nthDef qZero qs kb.val) (nthDef_mem qZero qs kb.val kb.isLt)
        rw [← hnth_idx ka, ← hnth_idx kb] at hp
        exact cOut_noncollinear_not_imDimLe_15 hr hc hp
  have hle := collinear_fin16_le_4 idxs hnd_idxs hrc
  omega

/-- Immediate 4-per-Base corollary: for ANY base quadratic form `G`, at most 4 distinct outputs
    in `cOutList` satisfy `ImDimLe (qAdd q G) 7`. -/
theorem cOut_ball7_le_4 (G : QuadForm) (qs : List QuadForm)
    (hnd : NoDup qs)
    (hcout : ∀ q ∈ qs, q ∈ cOutList)
    (hball : ∀ q ∈ qs, ImDimLe (qAdd q G) 7) :
    qs.length ≤ 4 := by
  apply cOut_pair15_clique_le_4 qs hnd hcout
  intro q1 hq1 q2 hq2
  have heq : qAdd q1 q2 = qAdd (qAdd q1 G) (qAdd q2 G) := by
    funext a b
    dsimp only [qAdd]
    cases (q1 a b) <;> cases (q2 a b) <;> cases (G a b) <;> rfl
  rw [heq]
  exact imDimLe_mono (show 7 + 7 ≤ 15 by omega) (imDimLe_add (hball q1 hq1) (hball q2 hq2))

/-! ### Part 2: Execution-Trace `recLowCost` Bound (`LowQ_0 + HighQ_0 ≥ 2 * recs.length`) -/

noncomputable def recLowCost (r : CreationRec) : Nat :=
  b2n (decide (¬ isH3 r.q1)) + b2n (decide (¬ isH3 r.q2))

theorem recLowCost_add_recHighCost (r : CreationRec) :
    recLowCost r + recHighCost r = 2 := by
  unfold recLowCost recHighCost
  by_cases h1 : isH3 r.q1 <;> by_cases h2 : isH3 r.q2
  · rw [b2n_decide_neg (fun hn => hn h1), b2n_decide_neg (fun hn => hn h2),
        b2n_decide_pos h1, b2n_decide_pos h2]
  · rw [b2n_decide_neg (fun hn => hn h1), b2n_decide_pos h2,
        b2n_decide_pos h1, b2n_decide_neg h2]
  · rw [b2n_decide_pos h1, b2n_decide_neg (fun hn => hn h2),
        b2n_decide_neg h1, b2n_decide_pos h2]
  · rw [b2n_decide_pos h1, b2n_decide_pos h2,
        b2n_decide_neg h1, b2n_decide_neg h2]

theorem sumList_recLow_add_recHigh (recs : List CreationRec) :
    sumList recLowCost recs + sumList recHighCost recs = 2 * recs.length := by
  rw [← sumList_add]
  have heq : sumList (fun r => recLowCost r + recHighCost r) recs = sumList (fun _ => 2) recs := by
    induction recs with
    | nil => rfl
    | cons r tl ih => simp only [sumList_cons, recLowCost_add_recHighCost r, ih]
  rw [heq, sumList_const 2 recs]

theorem buildCreations_lowCost_bound (ops : List Inst) :
    ∀ (mem finalMem : Mem) (cost finalCost : Nat) (seen : List QuadForm),
      runOps mem cost ops = some (finalMem, finalCost) →
      (∀ a v, memGet mem a = some v → ValidDeg v) →
      (∀ a v, memGet mem a = some v → isH3 (qOfPoly v) → qOfPoly v ∈ seen) →
      traceCount isLowQ 0 mem ops ≥ sumList recLowCost (buildCreations mem seen ops) := by
  induction ops with
  | nil =>
    intro _ _ _ _ _ _ _ _
    simp [buildCreations, traceCount]
  | cons inst rest ih =>
    intro mem finalMem cost finalCost seen hrun hvd hseen
    unfold runOps at hrun
    cases hs : stepInst mem cost inst with
    | none => rw [hs] at hrun; cases hrun
    | some mc =>
      rcases mc with ⟨mem', cost'⟩
      rw [hs] at hrun
      obtain ⟨c0, hs0⟩ := stepInst_zero_of_some hs
      obtain ⟨_, hsrcs⟩ := stepInst_srcs_pos hs
      have hvd' := stepInst_preserves_validDeg hvd hs
      cases inst with
      | copy d s =>
        obtain ⟨vs, hm, hmem_eq⟩ := stepInst_copy_inv hs
        have hseen' : ∀ a v, memGet mem' a = some v → isH3 (qOfPoly v) → qOfPoly v ∈ seen := by
          intro a v hm' hh3
          by_cases had : a = d
          · subst had; rw [hmem_eq, memGet_memSet_eq] at hm'; injection hm' with hveq; rw [← hveq] at hh3 ⊢
            exact hseen s vs hm hh3
          · rw [stepInst_other_eq hs had] at hm'; exact hseen a v hm' hh3
        have ihr := ih mem' finalMem cost' finalCost seen hrun hvd' hseen'
        simp only [buildCreations, traceCount, hs0]
        omega
      | mul d s1 s2 =>
        obtain ⟨v1, v2, prod, hm1, hm2, hpm, hmem_eq⟩ := stepInst_mul_inv hs
        obtain ⟨_, _, hqw, _⟩ := polyMulChecked_props (hvd s1 v1 hm1) (hvd s2 v2 hm2) hpm
        have hseen' : ∀ a v, memGet mem' a = some v → isH3 (qOfPoly v) → qOfPoly v ∈ seen := by
          intro a v hm' hh3
          by_cases had : a = d
          · subst had; rw [hmem_eq, memGet_memSet_eq] at hm'; injection hm' with hveq; subst hveq
            exact False.elim (hh3 (by rw [hqw]; exact imDimLe_wedge _ _))
          · rw [stepInst_other_eq hs had] at hm'; exact hseen a v hm' hh3
        have ihr := ih mem' finalMem cost' finalCost seen hrun hvd' hseen'
        simp only [buildCreations, traceCount, hs0]
        omega
      | add d s1 s2 =>
        obtain ⟨v1, v2, hm1, hm2, hmem_eq⟩ := stepInst_add_inv hs
        have hmem_d : memGet mem' d = some (polyAdd v1 v2) := by rw [hmem_eq]; exact memGet_memSet_eq _ _ _
        simp only [buildCreations, traceCount, hs0, hm1, hm2, hmem_d]
        let q := qOfPoly (polyAdd v1 v2)
        have hq_eq : q = qAdd (qOfPoly v1) (qOfPoly v2) := qOfPoly_polyAdd v1 v2
        by_cases hnew : isH3 q ∧ q ∉ seen
        · have hd_new : (decide (isH3 q ∧ q ∉ seen) = true) := decide_eq_true hnew
          rw [if_pos hd_new]
          have hq1_ne : qOfPoly v1 ≠ qZero := by
            intro hz
            have hq2 : q = qOfPoly v2 := by rw [hq_eq, hz, zero_qAdd_cc]
            exact hnew.2 (by rw [hq2]; exact hseen s2 v2 hm2 (by rw [← hq2]; exact hnew.1))
          have hq2_ne : qOfPoly v2 ≠ qZero := by
            intro hz
            have hq1 : q = qOfPoly v1 := by rw [hq_eq, hz, qAdd_zero_cc]
            exact hnew.2 (by rw [hq1]; exact hseen s1 v1 hm1 (by rw [← hq1]; exact hnew.1))
          have hs1_0 : s1 > 0 := by have := (hsrcs s1 (by simp [instSrcs])).1; omega
          have hs2_0 : s2 > 0 := by have := (hsrcs s2 (by simp [instSrcs])).1; omega
          have hstep_low : readPredCount isLowQ 0 mem [s1, s2] = recLowCost ⟨q, qOfPoly v1, qOfPoly v2⟩ := by
            simp only [readPredCount, sumList_cons, sumList_nil, hm1, hm2, recLowCost]
            have c1 : b2n (decide (s1 > 0 ∧ isLowQ v1)) = b2n (decide (¬ isH3 (qOfPoly v1))) := by
              by_cases h : isH3 (qOfPoly v1)
              · rw [b2n_decide_neg (fun hp => h hp.2.2), b2n_decide_neg (fun hn => hn h)]
              · rw [b2n_decide_pos ⟨hs1_0, hq1_ne, Classical.byContradiction h⟩, b2n_decide_pos h]
            have c2 : b2n (decide (s2 > 0 ∧ isLowQ v2)) = b2n (decide (¬ isH3 (qOfPoly v2))) := by
              by_cases h : isH3 (qOfPoly v2)
              · rw [b2n_decide_neg (fun hp => h hp.2.2), b2n_decide_neg (fun hn => hn h)]
              · rw [b2n_decide_pos ⟨hs2_0, hq2_ne, Classical.byContradiction h⟩, b2n_decide_pos h]
            rw [c1, c2]; omega
          have hseen' : ∀ a v, memGet mem' a = some v → isH3 (qOfPoly v) → qOfPoly v ∈ seen ++ [q] := by
            intro a v hm' hh3
            by_cases had : a = d
            · subst had; rw [hmem_d] at hm'; injection hm' with hveq; subst hveq
              exact List.mem_append_right _ (List.Mem.head _)
            · rw [stepInst_other_eq hs had] at hm'
              exact List.mem_append_left _ (hseen a v hm' hh3)
          have ihr := ih mem' finalMem cost' finalCost (seen ++ [q]) hrun hvd' hseen'
          dsimp only [q] at ihr hstep_low
          simp only [instSrcs, sumList_cons] at *
          omega
        · have hd_new : ¬ (decide (isH3 q ∧ q ∉ seen) = true) := by rw [decide_eq_false hnew]; simp
          rw [if_neg hd_new]
          have hseen' : ∀ a v, memGet mem' a = some v → isH3 (qOfPoly v) → qOfPoly v ∈ seen := by
            intro a v hm' hh3
            by_cases had : a = d
            · subst had; rw [hmem_d] at hm'; injection hm' with hveq; subst hveq
              by_cases hmem_s : q ∈ seen
              · exact hmem_s
              · exact False.elim (hnew ⟨hh3, hmem_s⟩)
            · rw [stepInst_other_eq hs had] at hm'; exact hseen a v hm' hh3
          have ihr := ih mem' finalMem cost' finalCost seen hrun hvd' hseen'
          omega
      | sub d s1 s2 =>
        obtain ⟨v1, v2, hm1, hm2, hmem_eq⟩ := stepInst_sub_inv hs
        have hmem_d : memGet mem' d = some (polySub v1 v2) := by rw [hmem_eq]; exact memGet_memSet_eq _ _ _
        simp only [buildCreations, traceCount, hs0, hm1, hm2, hmem_d]
        let q := qOfPoly (polySub v1 v2)
        have hq_eq : q = qAdd (qOfPoly v1) (qOfPoly v2) := qOfPoly_polySub v1 v2
        by_cases hnew : isH3 q ∧ q ∉ seen
        · have hd_new : (decide (isH3 q ∧ q ∉ seen) = true) := decide_eq_true hnew
          rw [if_pos hd_new]
          have hq1_ne : qOfPoly v1 ≠ qZero := by
            intro hz
            have hq2 : q = qOfPoly v2 := by rw [hq_eq, hz, zero_qAdd_cc]
            exact hnew.2 (by rw [hq2]; exact hseen s2 v2 hm2 (by rw [← hq2]; exact hnew.1))
          have hq2_ne : qOfPoly v2 ≠ qZero := by
            intro hz
            have hq1 : q = qOfPoly v1 := by rw [hq_eq, hz, qAdd_zero_cc]
            exact hnew.2 (by rw [hq1]; exact hseen s1 v1 hm1 (by rw [← hq1]; exact hnew.1))
          have hs1_0 : s1 > 0 := by have := (hsrcs s1 (by simp [instSrcs])).1; omega
          have hs2_0 : s2 > 0 := by have := (hsrcs s2 (by simp [instSrcs])).1; omega
          have hstep_low : readPredCount isLowQ 0 mem [s1, s2] = recLowCost ⟨q, qOfPoly v1, qOfPoly v2⟩ := by
            simp only [readPredCount, sumList_cons, sumList_nil, hm1, hm2, recLowCost]
            have c1 : b2n (decide (s1 > 0 ∧ isLowQ v1)) = b2n (decide (¬ isH3 (qOfPoly v1))) := by
              by_cases h : isH3 (qOfPoly v1)
              · rw [b2n_decide_neg (fun hp => h hp.2.2), b2n_decide_neg (fun hn => hn h)]
              · rw [b2n_decide_pos ⟨hs1_0, hq1_ne, Classical.byContradiction h⟩, b2n_decide_pos h]
            have c2 : b2n (decide (s2 > 0 ∧ isLowQ v2)) = b2n (decide (¬ isH3 (qOfPoly v2))) := by
              by_cases h : isH3 (qOfPoly v2)
              · rw [b2n_decide_neg (fun hp => h hp.2.2), b2n_decide_neg (fun hn => hn h)]
              · rw [b2n_decide_pos ⟨hs2_0, hq2_ne, Classical.byContradiction h⟩, b2n_decide_pos h]
            rw [c1, c2]; omega
          have hseen' : ∀ a v, memGet mem' a = some v → isH3 (qOfPoly v) → qOfPoly v ∈ seen ++ [q] := by
            intro a v hm' hh3
            by_cases had : a = d
            · subst had; rw [hmem_d] at hm'; injection hm' with hveq; subst hveq
              exact List.mem_append_right _ (List.Mem.head _)
            · rw [stepInst_other_eq hs had] at hm'
              exact List.mem_append_left _ (hseen a v hm' hh3)
          have ihr := ih mem' finalMem cost' finalCost (seen ++ [q]) hrun hvd' hseen'
          dsimp only [q] at ihr hstep_low
          simp only [instSrcs, sumList_cons] at *
          omega
        · have hd_new : ¬ (decide (isH3 q ∧ q ∉ seen) = true) := by rw [decide_eq_false hnew]; simp
          rw [if_neg hd_new]
          have hseen' : ∀ a v, memGet mem' a = some v → isH3 (qOfPoly v) → qOfPoly v ∈ seen := by
            intro a v hm' hh3
            by_cases had : a = d
            · subst had; rw [hmem_d] at hm'; injection hm' with hveq; subst hveq
              by_cases hmem_s : q ∈ seen
              · exact hmem_s
              · exact False.elim (hnew ⟨hh3, hmem_s⟩)
            · rw [stepInst_other_eq hs had] at hm'; exact hseen a v hm' hh3
          have ihr := ih mem' finalMem cost' finalCost seen hrun hvd' hseen'
          omega

/-! ### Part 3: Parametric Weighted `F_{16}` Plotkin Bound (`d = 4` & `d = 6` Instantiations) -/

def maskWeightedSum : List (QuadForm × Nat) → Nat → Nat
  | [], _ => 0
  | (_, d) :: rest, mask => (if mask % 2 == 1 then d else 0) + maskWeightedSum rest (mask / 2)

@[simp] theorem maskWeightedSum_nil (mask : Nat) : maskWeightedSum [] mask = 0 := rfl
@[simp] theorem maskWeightedSum_cons (q : QuadForm) (d : Nat) (rest : List (QuadForm × Nat)) (mask : Nat) :
    maskWeightedSum ((q, d) :: rest) mask =
      (if mask % 2 == 1 then d else 0) + maskWeightedSum rest (mask / 2) := rfl

/-- Each of the fifteen invertible masks contributes rank 32. The per-mask
    allowance is charged fifteen times and each generator is selected at most eight times. -/
theorem weighted_plotkin_f16_allowance (gens : List (QuadForm × Nat)) (allowance : Nat)
    (hmask : ∀ mask, ImDimLe (comb quadXorMod (gens.map Prod.fst) mask)
                    (maskWeightedSum gens mask + allowance))
    (hspan : ∀ i j : Fin 4, InSpan quadXorMod (gens.map Prod.fst) (cOut i j)) :
    480 ≤ 8 * sumList Prod.snd gens + 15 * allowance := by
  let gForms := gens.map Prod.fst
  have homega_span : ∀ A : Fin 4 → Fin 4 → Bool, InSpan quadXorMod gForms (omegaMat4 A) := by
    intro A; unfold omegaMat4
    suffices ∀ ls : List (Fin 16),
        InSpan quadXorMod gForms (ls.foldr (fun idx acc =>
          qAdd (qScale (A ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩)
                       (cOut ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩)) acc) qZero) by
      exact this (finList 16)
    intro ls
    induction ls with
    | nil => exact inSpan_zero quadXorMod gForms
    | cons idx rest ih =>
      simp only [List.foldr_cons]
      apply inSpan_add quadXorMod gForms _ ih
      cases A ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩
      · have hz : qScale false (cOut ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩) = qZero := by
          funext a b; rfl
        rw [hz]; exact inSpan_zero quadXorMod gForms
      · have h1 : qScale true (cOut ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩) =
                  cOut ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩ := by
          funext a b; simp [qScale]
        rw [h1]; exact hspan _ _
  obtain ⟨m0, _, hm0⟩ := homega_span idMat4
  obtain ⟨m1, _, hm1⟩ := homega_span compP1
  obtain ⟨m2, _, hm2⟩ := homega_span compP2
  obtain ⟨m3, _, hm3⟩ := homega_span compP3
  let selMask (b : Bool) (m : Nat) : Nat := if b then m else 0
  let fMask (f : Fin 16) : Nat :=
    let b0 := (f.val % 2 == 1)
    let b1 := ((f.val / 2) % 2 == 1)
    let b2 := ((f.val / 4) % 2 == 1)
    let b3 := ((f.val / 8) % 2 == 1)
    maskXor gForms.length
      (maskXor gForms.length (selMask b0 m0) (selMask b1 m1))
      (maskXor gForms.length (selMask b2 m2) (selMask b3 m3))
  have hf_comb : ∀ f : Fin 16, comb quadXorMod gForms (fMask f) = omegaMat4 (f16Mat f) := by
    intro f
    have hsel : ∀ (b : Bool) (m : Nat) (Q : QuadForm),
        comb quadXorMod gForms m = Q → comb quadXorMod gForms (selMask b m) = qScale b Q := by
      intro b m Q hQ
      cases b
      · simp [selMask, comb_zero]; funext a b'; rfl
      · simp [selMask, hQ]; funext a b'; simp [qScale]
    dsimp [fMask]
    rw [comb_maskXor, comb_maskXor, comb_maskXor,
        hsel _ m0 _ hm0, hsel _ m1 _ hm1, hsel _ m2 _ hm2, hsel _ m3 _ hm3]
    exact (omegaMat4_f16_decomp f).symm
  have hwt_ge_32 : ∀ f : Fin 16, f.val > 0 → 32 ≤ maskWeightedSum gens (fMask f) + allowance := by
    intro f hfpos
    obtain ⟨inv, hAB, hBA⟩ := f16Mat_invertible f hfpos
    obtain ⟨vecs, hlen_v, hsp_v⟩ := hmask (fMask f)
    rw [show gens.map Prod.fst = gForms from rfl, hf_comb f] at hsp_v
    have h32 := invertible_mat4_imDim_32 hAB hBA vecs hsp_v
    omega
  have hplotkin_w : ∀ (gs : List (QuadForm × Nat)) (a0 a1 a2 a3 : Nat),
      sumList (fun (f : Fin 16) =>
        let b0 := (f.val % 2 == 1)
        let b1 := ((f.val / 2) % 2 == 1)
        let b2 := ((f.val / 4) % 2 == 1)
        let b3 := ((f.val / 8) % 2 == 1)
        maskWeightedSum gs (maskXor gs.length
          (maskXor gs.length (if b0 then a0 else 0) (if b1 then a1 else 0))
          (maskXor gs.length (if b2 then a2 else 0) (if b3 then a3 else 0))))
        (finList 16) ≤ 8 * sumList Prod.snd gs := by
    intro gs
    induction gs with
    | nil =>
      intro _ _ _ _
      rw [finList16_explicit]; simp only [sumList_cons, sumList_nil, maskWeightedSum_nil]; omega
    | cons kd rest ih =>
      rcases kd with ⟨q, d⟩
      intro a0 a1 a2 a3
      have htail := ih (a0 / 2) (a1 / 2) (a2 / 2) (a3 / 2)
      let c0 := (a0 % 2 == 1)
      let c1 := (a1 % 2 == 1)
      let c2 := (a2 % 2 == 1)
      let c3 := (a3 % 2 == 1)
      have hstep_f : ∀ f : Fin 16,
          let b0 := (f.val % 2 == 1)
          let b1 := ((f.val / 2) % 2 == 1)
          let b2 := ((f.val / 4) % 2 == 1)
          let b3 := ((f.val / 8) % 2 == 1)
          maskWeightedSum ((q, d) :: rest) (maskXor (rest.length + 1)
            (maskXor (rest.length + 1) (if b0 then a0 else 0) (if b1 then a1 else 0))
            (maskXor (rest.length + 1) (if b2 then a2 else 0) (if b3 then a3 else 0))) =
          d * (if bxor (bxor (b0 && c0) (b1 && c1)) (bxor (b2 && c2) (b3 && c3)) then 1 else 0) +
          maskWeightedSum rest (maskXor rest.length
            (maskXor rest.length (if b0 then a0 / 2 else 0) (if b1 then a1 / 2 else 0))
            (maskXor rest.length (if b2 then a2 / 2 else 0) (if b3 then a3 / 2 else 0))) := by
        intro f
        let b0 := (f.val % 2 == 1)
        let b1 := ((f.val / 2) % 2 == 1)
        let b2 := ((f.val / 4) % 2 == 1)
        let b3 := ((f.val / 8) % 2 == 1)
        have hbit_div : ∀ x y : Nat,
            (maskXor (rest.length + 1) x y % 2 == 1) = bxor (x % 2 == 1) (y % 2 == 1) := by
          intro x y; simp only [maskXor]
          cases bxor (x % 2 == 1) (y % 2 == 1)
          · have h0 : (0 + 2 * maskXor rest.length (x / 2) (y / 2)) % 2 = 0 := by omega
            simp [h0]
          · have h1 : (1 + 2 * maskXor rest.length (x / 2) (y / 2)) % 2 = 1 := by omega
            simp [h1]
        have hdiv2 : ∀ x y : Nat,
            maskXor (rest.length + 1) x y / 2 = maskXor rest.length (x / 2) (y / 2) := by
          intro x y; simp only [maskXor]
          cases bxor (x % 2 == 1) (y % 2 == 1)
          · change (0 + 2 * maskXor rest.length (x / 2) (y / 2)) / 2 = _; omega
          · change (1 + 2 * maskXor rest.length (x / 2) (y / 2)) / 2 = _; omega
        have hif_mod : ∀ (b : Bool) (a : Nat), ((if b then a else 0) % 2 == 1) = (b && (a % 2 == 1)) := by
          intro b a; cases b <;> simp
        have hif_div : ∀ (b : Bool) (a : Nat), (if b then a else 0) / 2 = (if b then a / 2 else 0) := by
          intro b a; cases b <;> simp
        simp only [maskWeightedSum_cons]
        rw [hbit_div, hdiv2, hbit_div, hbit_div, hdiv2, hdiv2,
            hif_mod b0 a0, hif_mod b1 a1, hif_mod b2 a2, hif_mod b3 a3,
            hif_div b0 a0, hif_div b1 a1, hif_div b2 a2, hif_div b3 a3]
        dsimp only [b0, b1, b2, b3, c0, c1, c2, c3]
        cases bxor (bxor ((f.val % 2 == 1) && (a0 % 2 == 1)) (((f.val / 2) % 2 == 1) && (a1 % 2 == 1)))
                   (bxor (((f.val / 4) % 2 == 1) && (a2 % 2 == 1)) (((f.val / 8) % 2 == 1) && (a3 % 2 == 1)))
        · dsimp
        · dsimp; omega
      have hsum_eq :
          sumList (fun (f : Fin 16) =>
            let b0 := (f.val % 2 == 1)
            let b1 := ((f.val / 2) % 2 == 1)
            let b2 := ((f.val / 4) % 2 == 1)
            let b3 := ((f.val / 8) % 2 == 1)
            maskWeightedSum ((q, d) :: rest) (maskXor ((q, d) :: rest).length
              (maskXor ((q, d) :: rest).length (if b0 then a0 else 0) (if b1 then a1 else 0))
              (maskXor ((q, d) :: rest).length (if b2 then a2 else 0) (if b3 then a3 else 0))))
            (finList 16) =
          d * sumList (fun (f : Fin 16) =>
            let b0 := (f.val % 2 == 1)
            let b1 := ((f.val / 2) % 2 == 1)
            let b2 := ((f.val / 4) % 2 == 1)
            let b3 := ((f.val / 8) % 2 == 1)
            if bxor (bxor (b0 && c0) (b1 && c1)) (bxor (b2 && c2) (b3 && c3)) then 1 else 0)
            (finList 16) +
          sumList (fun (f : Fin 16) =>
            let b0 := (f.val % 2 == 1)
            let b1 := ((f.val / 2) % 2 == 1)
            let b2 := ((f.val / 4) % 2 == 1)
            let b3 := ((f.val / 8) % 2 == 1)
            maskWeightedSum rest (maskXor rest.length
              (maskXor rest.length (if b0 then a0 / 2 else 0) (if b1 then a1 / 2 else 0))
              (maskXor rest.length (if b2 then a2 / 2 else 0) (if b3 then a3 / 2 else 0))))
            (finList 16) := by
        have hdmul : ∀ (ls : List (Fin 16)) (g : Fin 16 → Nat),
            sumList (fun f => d * g f) ls = d * sumList g ls := by
          intro ls g
          induction ls with
          | nil => simp
          | cons _ tl iht => simp only [sumList_cons, iht, Nat.mul_add]
        rw [← hdmul, ← sumList_add]
        suffices ∀ ls : List (Fin 16),
            sumList (fun f => maskWeightedSum ((q, d) :: rest) (maskXor (rest.length + 1)
              (maskXor (rest.length + 1) (if f.val % 2 == 1 then a0 else 0) (if (f.val / 2) % 2 == 1 then a1 else 0))
              (maskXor (rest.length + 1) (if (f.val / 4) % 2 == 1 then a2 else 0) (if (f.val / 8) % 2 == 1 then a3 else 0)))) ls =
            sumList (fun f =>
              d * (if bxor (bxor ((f.val % 2 == 1) && c0) (((f.val / 2) % 2 == 1) && c1))
                           (bxor (((f.val / 4) % 2 == 1) && c2) (((f.val / 8) % 2 == 1) && c3)) then 1 else 0) +
              maskWeightedSum rest (maskXor rest.length
                (maskXor rest.length (if f.val % 2 == 1 then a0 / 2 else 0) (if (f.val / 2) % 2 == 1 then a1 / 2 else 0))
                (maskXor rest.length (if (f.val / 4) % 2 == 1 then a2 / 2 else 0) (if (f.val / 8) % 2 == 1 then a3 / 2 else 0)))) ls by
          exact this (finList 16)
        intro ls
        induction ls with
        | nil => rfl
        | cons f tl ih_ls => simp only [sumList_cons, hstep_f f, ih_ls]
      rw [hsum_eq]
      have h8 := plotkin_col_le_8' c0 c1 c2 c3
      have hd8 : d * sumList (fun (f : Fin 16) =>
          let b0 := (f.val % 2 == 1)
          let b1 := ((f.val / 2) % 2 == 1)
          let b2 := ((f.val / 4) % 2 == 1)
          let b3 := ((f.val / 8) % 2 == 1)
          if bxor (bxor (b0 && c0) (b1 && c1)) (bxor (b2 && c2) (b3 && c3)) then 1 else 0)
          (finList 16) ≤ 8 * d := by
        rw [Nat.mul_comm 8 d]
        exact Nat.mul_le_mul_left d h8
      have hrhs_cons : 8 * sumList Prod.snd ((q, d) :: rest) = 8 * d + 8 * sumList Prod.snd rest := by
        simp only [sumList_cons, Nat.mul_add]
      rw [hrhs_cons]
      omega
  have hglen : gForms.length = gens.length := List.length_map _
  have h480 : 480 + allowance ≤ sumList (fun f : Fin 16 => (maskWeightedSum gens (fMask f) + allowance)) (finList 16) := by
    let g : Fin 16 → Nat := fun f => maskWeightedSum gens (fMask f) + allowance
    change 480 + allowance ≤ sumList g (finList 16)
    rw [finList16_explicit]
    have h0 : allowance ≤ g ⟨0, by omega⟩ := Nat.le_add_left _ _
    have h1 : g ⟨1, by omega⟩ ≥ 32 := hwt_ge_32 ⟨1, by omega⟩ (show 1 > 0 by omega)
    have h2 : g ⟨2, by omega⟩ ≥ 32 := hwt_ge_32 ⟨2, by omega⟩ (show 2 > 0 by omega)
    have h3 : g ⟨3, by omega⟩ ≥ 32 := hwt_ge_32 ⟨3, by omega⟩ (show 3 > 0 by omega)
    have h4 : g ⟨4, by omega⟩ ≥ 32 := hwt_ge_32 ⟨4, by omega⟩ (show 4 > 0 by omega)
    have h5 : g ⟨5, by omega⟩ ≥ 32 := hwt_ge_32 ⟨5, by omega⟩ (show 5 > 0 by omega)
    have h6 : g ⟨6, by omega⟩ ≥ 32 := hwt_ge_32 ⟨6, by omega⟩ (show 6 > 0 by omega)
    have h7 : g ⟨7, by omega⟩ ≥ 32 := hwt_ge_32 ⟨7, by omega⟩ (show 7 > 0 by omega)
    have h8 : g ⟨8, by omega⟩ ≥ 32 := hwt_ge_32 ⟨8, by omega⟩ (show 8 > 0 by omega)
    have h9 : g ⟨9, by omega⟩ ≥ 32 := hwt_ge_32 ⟨9, by omega⟩ (show 9 > 0 by omega)
    have h10 : g ⟨10, by omega⟩ ≥ 32 := hwt_ge_32 ⟨10, by omega⟩ (show 10 > 0 by omega)
    have h11 : g ⟨11, by omega⟩ ≥ 32 := hwt_ge_32 ⟨11, by omega⟩ (show 11 > 0 by omega)
    have h12 : g ⟨12, by omega⟩ ≥ 32 := hwt_ge_32 ⟨12, by omega⟩ (show 12 > 0 by omega)
    have h13 : g ⟨13, by omega⟩ ≥ 32 := hwt_ge_32 ⟨13, by omega⟩ (show 13 > 0 by omega)
    have h14 : g ⟨14, by omega⟩ ≥ 32 := hwt_ge_32 ⟨14, by omega⟩ (show 14 > 0 by omega)
    have h15 : g ⟨15, by omega⟩ ≥ 32 := hwt_ge_32 ⟨15, by omega⟩ (show 15 > 0 by omega)
    simp only [sumList_cons, sumList_nil]
    omega
  have hub := hplotkin_w gens m0 m1 m2 m3
  have hfMask_eq : sumList (fun f : Fin 16 => maskWeightedSum gens (fMask f)) (finList 16) =
      sumList (fun (f : Fin 16) =>
        let b0 := (f.val % 2 == 1)
        let b1 := ((f.val / 2) % 2 == 1)
        let b2 := ((f.val / 4) % 2 == 1)
        let b3 := ((f.val / 8) % 2 == 1)
        maskWeightedSum gens (maskXor gens.length
          (maskXor gens.length (if b0 then m0 else 0) (if b1 then m1 else 0))
          (maskXor gens.length (if b2 then m2 else 0) (if b3 then m3 else 0))))
        (finList 16) := by
    dsimp [fMask, selMask]
    rw [hglen]
  rw [sumList_add, sumList_const, show (finList 16).length = 16 by rfl, hfMask_eq] at h480
  rw [Nat.mul_comm allowance 16] at h480
  omega

/-- The per-generator dimensional bound is the zero-allowance case. -/
theorem weighted_plotkin_f16 (gens : List (QuadForm × Nat))
    (him : ∀ kd ∈ gens, ImDimLe kd.1 kd.2)
    (hspan : ∀ i j : Fin 4, InSpan quadXorMod (gens.map Prod.fst) (cOut i j)) :
    60 ≤ sumList Prod.snd gens := by
  have hact_ex : ∀ (gs : List (QuadForm × Nat)),
      (∀ kd ∈ gs, ImDimLe kd.1 kd.2) →
      ∀ mask : Nat, ∃ vecs : List LinVec,
        vecs.length ≤ maskWeightedSum gs mask ∧
        ∀ r : Fin 32, InSpan linXorMod vecs (iota (comb quadXorMod (gs.map Prod.fst) mask) r) := by
    intro gs
    induction gs with
    | nil =>
      intro _ _
      exact ⟨[], Nat.le_refl 0, fun _ => inSpan_zero linXorMod []⟩
    | cons kd rest ih =>
      rcases kd with ⟨q, d⟩
      intro hgs mask
      obtain ⟨vHead, hlenHead, hspHead⟩ := hgs (q, d) (List.Mem.head _)
      obtain ⟨vTail, hlenTail, hspTail⟩ := ih (fun x hx => hgs x (List.Mem.tail _ hx)) (mask / 2)
      simp only [List.map_cons, comb, maskWeightedSum_cons]
      by_cases hb : (mask % 2 == 1) = true
      · rw [if_pos hb, if_pos hb]
        refine ⟨vHead ++ vTail, by simp only [List.length_append]; omega, ?_⟩
        intro r
        change InSpan linXorMod (vHead ++ vTail) (vAdd (iota q r) _)
        apply inSpan_add linXorMod
        · exact inSpan_mono linXorMod vHead
            (fun g hg => inSpan_mem linXorMod _ (List.mem_append_left _ hg)) (hspHead r)
        · exact inSpan_mono linXorMod vTail
            (fun g hg => inSpan_mem linXorMod _ (List.mem_append_right _ hg)) (hspTail r)
      · rw [if_neg hb, if_neg hb]
        exact ⟨vTail, by omega, hspTail⟩
  have h := weighted_plotkin_f16_allowance gens 0 (by
    intro mask
    exact hact_ex gens him mask) hspan
  omega

/-- Sublist of `cOutList` linear independence: any `NoDup` list of elements of `cOutList`
    lying in `InSpan quadXorMod gs` has `subOut.length ≤ gs.length`. -/
theorem cOut_sublist_le_span_len (gs subOut : List QuadForm)
    (hnd : NoDup subOut)
    (hcout : ∀ q ∈ subOut, q ∈ cOutList)
    (hspan : ∀ q ∈ subOut, InSpan quadXorMod gs q) :
    subOut.length ≤ gs.length := by
  have hclen : cOutList.length = 16 := cOutList_len
  let pivIdx (i : Nat) : Nat :=
    if hi : i < subOut.length then
      Classical.choose (exists_nthDef_of_mem qZero cOutList (hcout _ (nthDef_mem qZero subOut i hi)))
    else 0
  have hpiv_spec : ∀ i (hi : i < subOut.length),
      pivIdx i < 16 ∧ nthDef qZero cOutList (pivIdx i) = nthDef qZero subOut i := by
    intro i hi
    dsimp [pivIdx]
    rw [dif_pos hi]
    have h := Classical.choose_spec (exists_nthDef_of_mem qZero cOutList (hcout _ (nthDef_mem qZero subOut i hi)))
    exact ⟨by rw [← hclen]; exact h.1, h.2⟩
  let evalSub (j : Nat) (q : QuadForm) : Bool := evalCOutPivot (pivIdx j) q
  apply pivots_le_length quadXorMod gs subOut evalSub
  · intro j; exact evalCOutPivot_zero (pivIdx j)
  · intro j x y; exact evalCOutPivot_add (pivIdx j) x y
  · intro i j hi hj
    obtain ⟨hpi, heqi⟩ := hpiv_spec i hi
    obtain ⟨hpj, heqj⟩ := hpiv_spec j hj
    change evalCOutPivot (pivIdx j) (nthDef qZero subOut i) = (i == j)
    rw [← heqi, evalCOutPivot_cOutList (pivIdx i) (pivIdx j) hpi hpj]
    by_cases hij : i = j
    · subst hij; simp
    · have hpne : pivIdx i ≠ pivIdx j := by
        intro hpeq
        have hqeq : nthDef qZero subOut i = nthDef qZero subOut j := by
          rw [← heqi, ← heqj, hpeq]
        exact hij (nthDef_inj_of_noDup qZero subOut hnd i j hi hj hqeq)
      rw [beq_false_of_ne' hpne, beq_false_of_ne' hij]
  · exact hspan

/-! ### Part 4: Chronological Order Helpers, `d = 4, 6` Plotkin, and `R_ext` Bounds -/

def isTypeS (r : CreationRec) : Prop :=
  (isH3 r.q1 ∧ ¬ isH3 r.q2) ∨ (¬ isH3 r.q1 ∧ isH3 r.q2)

def isTypeMM (r : CreationRec) : Prop :=
  isH3 r.q1 ∧ isH3 r.q2

theorem typeS_decomp {r : CreationRec}
    (hq : r.q = qAdd r.q1 r.q2) (hq1_ne : r.q1 ≠ qZero) (hq2_ne : r.q2 ≠ qZero)
    (hs : isTypeS r) :
    r.q = qAdd (highParent r) (lowParent r) ∧
    isH3 (highParent r) ∧
    ImDimLe (lowParent r) 2 ∧
    lowParent r ≠ qZero := by
  unfold highParent lowParent
  rcases hs with ⟨h1, hn2⟩ | ⟨hn1, h2⟩
  · have hd1 : ¬ (decide (¬ isH3 r.q1) = true) := by
      rw [decide_eq_false (fun hn : ¬ isH3 r.q1 => hn h1)]; simp
    rw [if_neg hd1, if_neg hd1]
    exact ⟨hq, h1, Classical.byContradiction hn2, hq2_ne⟩
  · have hd1 : (decide (¬ isH3 r.q1) = true) := decide_eq_true hn1
    rw [if_pos hd1, if_pos hd1]
    exact ⟨by rw [hq, qAdd_comm_cc], h2, Classical.byContradiction hn1, hq1_ne⟩

theorem validCreationLog_rec_props {recs : List CreationRec}
    (hvlog : ValidCreationLog [] recs) :
    (∀ r ∈ recs, isH3 r.q ∧ r.q = qAdd r.q1 r.q2 ∧ r.q1 ≠ qZero ∧ r.q2 ≠ qZero) ∧
    (∀ r ∈ recs, (isH3 r.q1 → r.q1 ∈ recs.map CreationRec.q) ∧
                 (isH3 r.q2 → r.q2 ∈ recs.map CreationRec.q)) := by
  constructor
  · suffices ∀ (rs : List CreationRec) (seen : List QuadForm),
        ValidCreationLog seen rs →
        ∀ r ∈ rs, isH3 r.q ∧ r.q = qAdd r.q1 r.q2 ∧ r.q1 ≠ qZero ∧ r.q2 ≠ qZero from
      this recs [] hvlog
    intro rs seen hv r hr
    induction rs generalizing seen with
    | nil => cases hr
    | cons hd tl ih =>
      rcases hv with ⟨h1, _, h3, h4, h5, _, _, hrest⟩
      cases hr with
      | head => exact ⟨h1, h3, h4, h5⟩
      | tail _ htl => exact ih (seen ++ [hd.q]) hrest htl
  · suffices ∀ (rs : List CreationRec) (seen : List QuadForm),
        ValidCreationLog seen rs →
        ∀ r ∈ rs,
          (isH3 r.q1 → r.q1 ∈ seen ++ rs.map CreationRec.q) ∧
          (isH3 r.q2 → r.q2 ∈ seen ++ rs.map CreationRec.q) by
      simpa using this recs [] hvlog
    intro rs seen hv r hr
    induction rs generalizing seen with
    | nil => cases hr
    | cons hd tl ih =>
      rcases hv with ⟨_, _, _, _, _, hp1, hp2, hrest⟩
      cases hr with
      | head =>
        exact ⟨fun h1 => List.mem_append_left _ (hp1 h1),
               fun h2 => List.mem_append_left _ (hp2 h2)⟩
      | tail _ htl =>
        simpa [List.append_assoc] using ih (seen ++ [hd.q]) hrest htl

/-- Chronological strict-precedence invariant on any filtered sublist `recs.filter F`:
    for every `x` in `recs.filter F`, `isH3 x.q1 → x.q1 ≠ x.q` and `x.q1 ≠ y.q` for all
    later `y` in the tail (and symmetrically for `x.q2`). -/
inductive ChronParents : List CreationRec → Prop
  | nil : ChronParents []
  | cons (x : CreationRec) (tl : List CreationRec) :
      (isH3 x.q1 → x.q1 ≠ x.q ∧ ∀ y ∈ tl, x.q1 ≠ y.q) →
      (isH3 x.q2 → x.q2 ≠ x.q ∧ ∀ y ∈ tl, x.q2 ≠ y.q) →
      ChronParents tl →
      ChronParents (x :: tl)

theorem chronParents_filter (F : CreationRec → Bool) (recs : List CreationRec) :
    ∀ (seen : List QuadForm),
      ValidCreationLog seen recs →
      ChronParents (recs.filter F) := by
  induction recs with
  | nil => intro _ _; exact ChronParents.nil
  | cons hd tl ih =>
    intro seen ⟨_, hnot, _, _, _, hp1, hp2, hrest⟩
    obtain ⟨hall_tl, _⟩ := validCreationLog_noDup tl (seen ++ [hd.q]) hrest
    have iht := ih (seen ++ [hd.q]) hrest
    cases hF : F hd
    · rw [filter_cons_neg F hd tl hF]
      exact iht
    · rw [filter_cons_pos F hd tl hF]
      refine ChronParents.cons hd (tl.filter F) ?_ ?_ iht
      · intro h1
        have hs1 := hp1 h1
        refine ⟨fun heq => hnot (by rw [← heq]; exact hs1), ?_⟩
        intro y hy heq
        have hytl : y ∈ tl := (mem_filter_imp F hy).1
        exact hall_tl y hytl (List.mem_append_left _ (by rw [← heq]; exact hs1))
      · intro h2
        have hs2 := hp2 h2
        refine ⟨fun heq => hnot (by rw [← heq]; exact hs2), ?_⟩
        intro y hy heq
        have hytl : y ∈ tl := (mem_filter_imp F hy).1
        exact hall_tl y hytl (List.mem_append_left _ (by rw [← heq]; exact hs2))

theorem chronParents_self {xs : List CreationRec} (hcp : ChronParents xs) :
    ∀ y ∈ xs, (isH3 y.q1 → y.q1 ≠ y.q) ∧ (isH3 y.q2 → y.q2 ≠ y.q) := by
  induction hcp with
  | nil => intro _ h; cases h
  | cons w wtl hw1 hw2 _ ihw =>
    intro y hy
    cases hy with
    | head => exact ⟨fun h1 => (hw1 h1).1, fun h2 => (hw2 h2).1⟩
    | tail _ hwt => exact ihw y hwt

/-- `d = 4` `F_{16}` Plotkin Bound on `ValidCreationLog [] recs`:
    `4 * b34.length + 2 * h5TypeS.length ≥ 60`, hence `2 * b34.length + h5TypeS.length ≥ 30`. -/
theorem plotkin_d4_bound (recs : List CreationRec)
    (hvlog : ValidCreationLog [] recs)
    (hcout : ∀ q ∈ cOutList, q ∈ recs.map CreationRec.q) :
    let b34 := recs.filter (fun r => decide (r.q ∉ cOutList ∧ ImDimLe r.q 4))
    let h5TypeS := recs.filter (fun r => decide (isH5 r.q ∧ isTypeS r))
    60 ≤ 4 * b34.length + 2 * h5TypeS.length := by
  intro b34 h5TypeS
  obtain ⟨hrec_props, _⟩ := validCreationLog_rec_props hvlog
  let gens : List (QuadForm × Nat) :=
    (b34.map (fun r => (r.q, 4))) ++ (h5TypeS.map (fun r => (lowParent r, 2)))
  have him : ∀ kd ∈ gens, ImDimLe kd.1 kd.2 := by
    intro kd hkd
    rcases List.mem_append.mp hkd with hb | hs
    · rw [List.mem_map] at hb
      obtain ⟨r, hrb, rfl⟩ := hb
      exact (of_decide_eq_true (mem_filter_imp _ hrb).2).2
    · rw [List.mem_map] at hs
      obtain ⟨r, hrs, rfl⟩ := hs
      obtain ⟨hr_in, hcond⟩ := mem_filter_imp _ hrs
      obtain ⟨_, hts⟩ := of_decide_eq_true hcond
      obtain ⟨_, hq_add, h1ne, h2ne⟩ := hrec_props r hr_in
      exact (typeS_decomp hq_add h1ne h2ne hts).2.2.1
  have hall_span : ∀ q ∈ recs.map CreationRec.q, InSpan quadXorMod (gens.map Prod.fst) q := by
    suffices ∀ (rs : List CreationRec) (seen : List QuadForm),
        ValidCreationLog seen rs →
        (∀ r ∈ rs, r ∈ recs) →
        (∀ s ∈ seen, InSpan quadXorMod (gens.map Prod.fst) s) →
        ∀ q ∈ rs.map CreationRec.q, InSpan quadXorMod (gens.map Prod.fst) q from
      this recs [] hvlog (fun _ h => h) (fun _ h => by cases h)
    intro rs seen hv hrs hseen_sp
    induction rs generalizing seen with
    | nil => intro _ h; cases h
    | cons hd tl ih =>
      rcases hv with ⟨_, _, hadd, h1ne, h2ne, hp1, hp2, hrest⟩
      have hhd_in : hd ∈ recs := hrs hd (List.Mem.head _)
      have hhd_sp : InSpan quadXorMod (gens.map Prod.fst) hd.q := by
        by_cases h5 : isH5 hd.q
        · by_cases h1 : isH3 hd.q1 <;> by_cases h2 : isH3 hd.q2
          · rw [hadd]
            exact inSpan_add quadXorMod _ (hseen_sp _ (hp1 h1)) (hseen_sp _ (hp2 h2))
          · have hts : isTypeS hd := Or.inl ⟨h1, h2⟩
            obtain ⟨hhl_add, _, _, _⟩ := typeS_decomp hadd h1ne h2ne hts
            have hp_seen : highParent hd ∈ seen := by
              unfold highParent
              have hdn : ¬ (decide (¬ isH3 hd.q1) = true) := by
                rw [decide_eq_false (fun hn : ¬ isH3 hd.q1 => hn h1)]; simp
              rw [if_neg hdn]; exact hp1 h1
            have hmem_s : hd ∈ h5TypeS :=
              mem_filter_of _ hhd_in (decide_eq_true (⟨h5, hts⟩ : isH5 hd.q ∧ isTypeS hd))
            rw [hhl_add]
            apply inSpan_add quadXorMod _ (hseen_sp _ hp_seen)
            apply inSpan_mem quadXorMod
            rw [List.map_append]; apply List.mem_append_right
            rw [List.mem_map]; refine ⟨(lowParent hd, 2), ?_, rfl⟩
            rw [List.mem_map]; exact ⟨hd, hmem_s, rfl⟩
          · have hts : isTypeS hd := Or.inr ⟨h1, h2⟩
            obtain ⟨hhl_add, _, _, _⟩ := typeS_decomp hadd h1ne h2ne hts
            have hp_seen : highParent hd ∈ seen := by
              unfold highParent
              have hdp : (decide (¬ isH3 hd.q1) = true) := decide_eq_true h1
              rw [if_pos hdp]; exact hp2 h2
            have hmem_s : hd ∈ h5TypeS :=
              mem_filter_of _ hhd_in (decide_eq_true (⟨h5, hts⟩ : isH5 hd.q ∧ isTypeS hd))
            rw [hhl_add]
            apply inSpan_add quadXorMod _ (hseen_sp _ hp_seen)
            apply inSpan_mem quadXorMod
            rw [List.map_append]; apply List.mem_append_right
            rw [List.mem_map]; refine ⟨(lowParent hd, 2), ?_, rfl⟩
            rw [List.mem_map]; exact ⟨hd, hmem_s, rfl⟩
          · exfalso
            exact h5 (by rw [hadd]; exact imDimLe_add (Classical.byContradiction h1) (Classical.byContradiction h2))
        · have hd4 : ImDimLe hd.q 4 := Classical.byContradiction h5
          have hnout : hd.q ∉ cOutList := by
            intro hco
            simp only [cOutList, List.mem_map] at hco
            obtain ⟨idx, _, heq⟩ := hco
            rw [← heq] at hd4
            exact cOutIdx_not_imDimLe_7 idx (imDimLe_mono (show 4 ≤ 7 by omega) hd4)
          have hmem_b : hd ∈ b34 :=
            mem_filter_of _ hhd_in (decide_eq_true (⟨hnout, hd4⟩ : hd.q ∉ cOutList ∧ ImDimLe hd.q 4))
          apply inSpan_mem quadXorMod
          rw [List.map_append]; apply List.mem_append_left
          rw [List.mem_map]; refine ⟨(hd.q, 4), ?_, rfl⟩
          rw [List.mem_map]; exact ⟨hd, hmem_b, rfl⟩
      have hseen' : ∀ s ∈ seen ++ [hd.q], InSpan quadXorMod (gens.map Prod.fst) s := by
        intro s hs
        rcases List.mem_append.mp hs with hs0 | hshd
        · exact hseen_sp s hs0
        · simp at hshd; subst hshd; exact hhd_sp
      intro q hq
      simp only [List.map_cons] at hq
      cases hq with
      | head => exact hhd_sp
      | tail _ hq_tl =>
        exact ih (seen ++ [hd.q]) hrest (fun r hr => hrs r (List.Mem.tail _ hr)) hseen' q hq_tl
  have h60 := weighted_plotkin_f16 gens him (fun i j => by
    let idx : Fin 16 := ⟨4 * i.val + j.val, by omega⟩
    have hc_eq : cOutIdx idx = cOut i j := by
      unfold cOutIdx
      have hi : idx.val / 4 = i.val := by dsimp [idx]; omega
      have hj : idx.val % 4 = j.val := by dsimp [idx]; omega
      congr 1 <;> exact Fin.ext (by assumption)
    rw [← hc_eq]
    exact hall_span _ (hcout _ (by simp only [cOutList, List.mem_map]; exact ⟨idx, mem_finList idx, rfl⟩)))
  have hsum_gens : sumList Prod.snd gens = 4 * b34.length + 2 * h5TypeS.length := by
    dsimp [gens]
    rw [sumList_append]
    have h4 : ∀ xs : List CreationRec, sumList Prod.snd (xs.map (fun r => (r.q, 4))) = 4 * xs.length := by
      intro xs; induction xs with | nil => simp | cons _ tl ih => simp only [List.map_cons, sumList_cons, List.length_cons, ih]; omega
    have h2 : ∀ xs : List CreationRec, sumList Prod.snd (xs.map (fun r => (lowParent r, 2))) = 2 * xs.length := by
      intro xs; induction xs with | nil => simp | cons _ tl ih => simp only [List.map_cons, sumList_cons, List.length_cons, ih]; omega
    rw [h4, h2]
  omega

/-- `d = 6` `F_{16}` Plotkin Bound on `ValidCreationLog [] recs`:
    `6 * m56.length + 8 * h7BB.length + 4 * h7BM_BH.length + 2 * h7LM_LH.length ≥ 60`. -/
theorem plotkin_d6_bound (recs : List CreationRec)
    (hvlog : ValidCreationLog [] recs)
    (hcout : ∀ q ∈ cOutList, q ∈ recs.map CreationRec.q) :
    let m56 := recs.filter (fun r => decide (r.q ∉ cOutList ∧ isH5 r.q ∧ ImDimLe r.q 6))
    let h7BB := recs.filter (fun r => decide (¬ ImDimLe r.q 6 ∧ isH3 r.q1 ∧ ImDimLe r.q1 4 ∧ isH3 r.q2 ∧ ImDimLe r.q2 4))
    let h7BM_BH := recs.filter (fun r => decide (¬ ImDimLe r.q 6 ∧
      ((isH3 r.q1 ∧ ImDimLe r.q1 4 ∧ isH5 r.q2) ∨ (isH3 r.q2 ∧ ImDimLe r.q2 4 ∧ isH5 r.q1))))
    let h7LM_LH := recs.filter (fun r => decide (¬ ImDimLe r.q 6 ∧ isTypeS r))
    60 ≤ 6 * m56.length + 8 * h7BB.length + 4 * h7BM_BH.length + 2 * h7LM_LH.length := by
  intro m56 h7BB h7BM_BH h7LM_LH
  obtain ⟨hrec_props, _⟩ := validCreationLog_rec_props hvlog
  let bParent (r : CreationRec) : QuadForm := if decide (ImDimLe r.q1 4) then r.q1 else r.q2
  let gens : List (QuadForm × Nat) :=
    (m56.map (fun r => (r.q, 6))) ++
    (h7BB.map (fun r => (r.q1, 4))) ++
    (h7BB.map (fun r => (r.q2, 4))) ++
    (h7BM_BH.map (fun r => (bParent r, 4))) ++
    (h7LM_LH.map (fun r => (lowParent r, 2)))
  have him : ∀ kd ∈ gens, ImDimLe kd.1 kd.2 := by
    intro kd hkd
    dsimp [gens] at hkd
    rcases List.mem_append.mp hkd with h1234 | h5
    · rcases List.mem_append.mp h1234 with h123 | h4
      · rcases List.mem_append.mp h123 with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · rw [List.mem_map] at h1; obtain ⟨r, hr, rfl⟩ := h1
            exact (of_decide_eq_true (mem_filter_imp _ hr).2).2.2
          · rw [List.mem_map] at h2; obtain ⟨r, hr, rfl⟩ := h2
            exact (of_decide_eq_true (mem_filter_imp _ hr).2).2.2.1
        · rw [List.mem_map] at h3; obtain ⟨r, hr, rfl⟩ := h3
          exact (of_decide_eq_true (mem_filter_imp _ hr).2).2.2.2.2
      · rw [List.mem_map] at h4; obtain ⟨r, hr, rfl⟩ := h4
        obtain ⟨_, hdisj⟩ := of_decide_eq_true (mem_filter_imp _ hr).2
        dsimp [bParent]
        by_cases hd1 : ImDimLe r.q1 4
        · rw [if_pos (decide_eq_true hd1)]; exact hd1
        · rw [if_neg (by rw [decide_eq_false hd1]; simp)]
          rcases hdisj with ⟨_, h14, _⟩ | ⟨_, h24, _⟩
          · exact False.elim (hd1 h14)
          · exact h24
    · rw [List.mem_map] at h5; obtain ⟨r, hr, rfl⟩ := h5
      obtain ⟨hr_in, hcond⟩ := mem_filter_imp _ hr
      obtain ⟨_, hq_add, h1ne, h2ne⟩ := hrec_props r hr_in
      exact (typeS_decomp hq_add h1ne h2ne (of_decide_eq_true hcond).2).2.2.1
  have hin_m56 : ∀ q, q ∈ recs.map CreationRec.q → isH5 q → ImDimLe q 6 →
      InSpan quadXorMod (gens.map Prod.fst) q := by
    intro q hqin hh5 hd6
    rw [List.mem_map] at hqin; obtain ⟨x, hx_in, rfl⟩ := hqin
    have hnout : x.q ∉ cOutList := by
      intro hco; simp only [cOutList, List.mem_map] at hco; obtain ⟨idx, _, heq⟩ := hco
      rw [← heq] at hd6
      exact cOutIdx_not_imDimLe_7 idx (imDimLe_mono (show 6 ≤ 7 by omega) hd6)
    have hxm : x ∈ m56 :=
      mem_filter_of _ hx_in (decide_eq_true (⟨hnout, hh5, hd6⟩ : x.q ∉ cOutList ∧ isH5 x.q ∧ ImDimLe x.q 6))
    apply inSpan_mem quadXorMod
    dsimp [gens]
    iterate 4 rw [List.map_append]; apply List.mem_append_left
    rw [List.mem_map]; refine ⟨(x.q, 6), ?_, rfl⟩
    rw [List.mem_map]; exact ⟨x, hxm, rfl⟩
  have hall_h7_span : ∀ q ∈ recs.map CreationRec.q, ¬ ImDimLe q 6 → InSpan quadXorMod (gens.map Prod.fst) q := by
    suffices ∀ (rs : List CreationRec) (seen : List QuadForm),
        ValidCreationLog seen rs →
        (∀ r ∈ rs, r ∈ recs) →
        (∀ s ∈ seen, s ∈ recs.map CreationRec.q ∧ (¬ ImDimLe s 6 → InSpan quadXorMod (gens.map Prod.fst) s)) →
        ∀ q ∈ rs.map CreationRec.q, ¬ ImDimLe q 6 → InSpan quadXorMod (gens.map Prod.fst) q from
      this recs [] hvlog (fun _ h => h) (fun _ h => by cases h)
    intro rs seen hv hrs hseen_sp
    induction rs generalizing seen with
    | nil => intro _ h; cases h
    | cons hd tl ih =>
      rcases hv with ⟨_, _, hadd, h1ne, h2ne, hp1, hp2, hrest⟩
      have hhd_in : hd ∈ recs := hrs hd (List.Mem.head _)
      have hhd_h7 : ¬ ImDimLe hd.q 6 → InSpan quadXorMod (gens.map Prod.fst) hd.q := by
        intro hnot6
        have hp_sp : ∀ p : QuadForm, p ∈ seen → isH5 p → InSpan quadXorMod (gens.map Prod.fst) p := by
          intro p hp_s hh5_p
          by_cases hd6_p : ImDimLe p 6
          · exact hin_m56 p (hseen_sp p hp_s).1 hh5_p hd6_p
          · exact (hseen_sp p hp_s).2 hd6_p
        by_cases h1_3 : isH3 hd.q1
        · by_cases h2_3 : isH3 hd.q2
          · by_cases h1_4 : ImDimLe hd.q1 4 <;> by_cases h2_4 : ImDimLe hd.q2 4
            · have hm_bb : hd ∈ h7BB := mem_filter_of _ hhd_in
                (decide_eq_true (⟨hnot6, h1_3, h1_4, h2_3, h2_4⟩ :
                  ¬ ImDimLe hd.q 6 ∧ isH3 hd.q1 ∧ ImDimLe hd.q1 4 ∧ isH3 hd.q2 ∧ ImDimLe hd.q2 4))
              rw [hadd]
              apply inSpan_add quadXorMod
              · apply inSpan_mem quadXorMod; dsimp [gens]
                rw [List.map_append]; apply List.mem_append_left
                rw [List.map_append]; apply List.mem_append_left
                rw [List.map_append]; apply List.mem_append_left
                rw [List.map_append]; apply List.mem_append_right
                rw [List.mem_map]; refine ⟨(hd.q1, 4), ?_, rfl⟩
                rw [List.mem_map]; exact ⟨hd, hm_bb, rfl⟩
              · apply inSpan_mem quadXorMod; dsimp [gens]
                rw [List.map_append]; apply List.mem_append_left
                rw [List.map_append]; apply List.mem_append_left
                rw [List.map_append]; apply List.mem_append_right
                rw [List.mem_map]; refine ⟨(hd.q2, 4), ?_, rfl⟩
                rw [List.mem_map]; exact ⟨hd, hm_bb, rfl⟩
            · have hm_bm : hd ∈ h7BM_BH := mem_filter_of _ hhd_in
                (decide_eq_true (⟨hnot6, Or.inl ⟨h1_3, h1_4, h2_4⟩⟩ :
                  ¬ ImDimLe hd.q 6 ∧ ((isH3 hd.q1 ∧ ImDimLe hd.q1 4 ∧ isH5 hd.q2) ∨ (isH3 hd.q2 ∧ ImDimLe hd.q2 4 ∧ isH5 hd.q1))))
              have hbp : bParent hd = hd.q1 := by dsimp [bParent]; rw [if_pos (decide_eq_true h1_4)]
              rw [hadd]
              apply inSpan_add quadXorMod
              · rw [← hbp]; apply inSpan_mem quadXorMod; dsimp [gens]
                rw [List.map_append]; apply List.mem_append_left
                rw [List.map_append]; apply List.mem_append_right
                rw [List.mem_map]; refine ⟨(bParent hd, 4), ?_, rfl⟩
                rw [List.mem_map]; exact ⟨hd, hm_bm, rfl⟩
              · exact hp_sp hd.q2 (hp2 h2_3) h2_4
            · have hm_bm : hd ∈ h7BM_BH := mem_filter_of _ hhd_in
                (decide_eq_true (⟨hnot6, Or.inr ⟨h2_3, h2_4, h1_4⟩⟩ :
                  ¬ ImDimLe hd.q 6 ∧ ((isH3 hd.q1 ∧ ImDimLe hd.q1 4 ∧ isH5 hd.q2) ∨ (isH3 hd.q2 ∧ ImDimLe hd.q2 4 ∧ isH5 hd.q1))))
              have hbp : bParent hd = hd.q2 := by dsimp [bParent]; rw [if_neg (by rw [decide_eq_false h1_4]; simp)]
              rw [hadd]
              apply inSpan_add quadXorMod
              · exact hp_sp hd.q1 (hp1 h1_3) h1_4
              · rw [← hbp]; apply inSpan_mem quadXorMod; dsimp [gens]
                rw [List.map_append]; apply List.mem_append_left
                rw [List.map_append]; apply List.mem_append_right
                rw [List.mem_map]; refine ⟨(bParent hd, 4), ?_, rfl⟩
                rw [List.mem_map]; exact ⟨hd, hm_bm, rfl⟩
            · rw [hadd]
              exact inSpan_add quadXorMod _ (hp_sp hd.q1 (hp1 h1_3) h1_4) (hp_sp hd.q2 (hp2 h2_3) h2_4)
          · have hts : isTypeS hd := Or.inl ⟨h1_3, h2_3⟩
            have hd2_2 : ImDimLe hd.q2 2 := Classical.byContradiction h2_3
            have hh5_1 : isH5 hd.q1 := fun hd4 => hnot6 (by rw [hadd]; exact imDimLe_add hd4 hd2_2)
            obtain ⟨hhl_add, _, _, _⟩ := typeS_decomp hadd h1ne h2ne hts
            have hhp_eq : highParent hd = hd.q1 := by
              unfold highParent
              have hdn : ¬ (decide (¬ isH3 hd.q1) = true) := by
                rw [decide_eq_false (fun hn : ¬ isH3 hd.q1 => hn h1_3)]; simp
              rw [if_neg hdn]
            have hm_l : hd ∈ h7LM_LH := mem_filter_of _ hhd_in
              (decide_eq_true (⟨hnot6, hts⟩ : ¬ ImDimLe hd.q 6 ∧ isTypeS hd))
            rw [hhl_add, hhp_eq]
            apply inSpan_add quadXorMod _ (hp_sp hd.q1 (hp1 h1_3) hh5_1)
            apply inSpan_mem quadXorMod; dsimp [gens]
            rw [List.map_append]; apply List.mem_append_right
            rw [List.mem_map]; refine ⟨(lowParent hd, 2), ?_, rfl⟩
            rw [List.mem_map]; exact ⟨hd, hm_l, rfl⟩
        · by_cases h2_3 : isH3 hd.q2
          · have hts : isTypeS hd := Or.inr ⟨h1_3, h2_3⟩
            have hd2_1 : ImDimLe hd.q1 2 := Classical.byContradiction h1_3
            have hh5_2 : isH5 hd.q2 := fun hd4 =>
              hnot6 (by rw [hadd]; exact imDimLe_mono (show 2 + 4 ≤ 6 by omega) (imDimLe_add hd2_1 hd4))
            obtain ⟨hhl_add, _, _, _⟩ := typeS_decomp hadd h1ne h2ne hts
            have hhp_eq : highParent hd = hd.q2 := by
              unfold highParent
              have hdp : (decide (¬ isH3 hd.q1) = true) := decide_eq_true h1_3
              rw [if_pos hdp]
            have hm_l : hd ∈ h7LM_LH := mem_filter_of _ hhd_in
              (decide_eq_true (⟨hnot6, hts⟩ : ¬ ImDimLe hd.q 6 ∧ isTypeS hd))
            rw [hhl_add, hhp_eq]
            apply inSpan_add quadXorMod _ (hp_sp hd.q2 (hp2 h2_3) hh5_2)
            apply inSpan_mem quadXorMod; dsimp [gens]
            rw [List.map_append]; apply List.mem_append_right
            rw [List.mem_map]; refine ⟨(lowParent hd, 2), ?_, rfl⟩
            rw [List.mem_map]; exact ⟨hd, hm_l, rfl⟩
          · exfalso
            exact hnot6 (imDimLe_mono (show 2 + 2 ≤ 6 by omega)
              (by rw [hadd]; exact imDimLe_add (Classical.byContradiction h1_3) (Classical.byContradiction h2_3)))
      have hseen' : ∀ s ∈ seen ++ [hd.q],
          s ∈ recs.map CreationRec.q ∧ (¬ ImDimLe s 6 → InSpan quadXorMod (gens.map Prod.fst) s) := by
        intro s hs
        rcases List.mem_append.mp hs with hs0 | hshd
        · exact hseen_sp s hs0
        · simp at hshd; subst hshd
          exact ⟨by rw [List.mem_map]; exact ⟨hd, hhd_in, rfl⟩, hhd_h7⟩
      intro q hq hnot6
      simp only [List.map_cons] at hq
      cases hq with
      | head => exact hhd_h7 hnot6
      | tail _ hq_tl =>
        exact ih (seen ++ [hd.q]) hrest (fun r hr => hrs r (List.Mem.tail _ hr)) hseen' q hq_tl hnot6
  have h60 := weighted_plotkin_f16 gens him (fun i j => by
    let idx : Fin 16 := ⟨4 * i.val + j.val, by omega⟩
    have hc_eq : cOutIdx idx = cOut i j := by
      unfold cOutIdx
      have hi : idx.val / 4 = i.val := by dsimp [idx]; omega
      have hj : idx.val % 4 = j.val := by dsimp [idx]; omega
      congr 1 <;> exact Fin.ext (by assumption)
    rw [← hc_eq]
    exact hall_h7_span _ (hcout _ (by simp only [cOutList, List.mem_map]; exact ⟨idx, mem_finList idx, rfl⟩))
      (fun hd6 => cOutIdx_not_imDimLe_7 idx (imDimLe_mono (show 6 ≤ 7 by omega) hd6)))
  have hsum_gens : sumList Prod.snd gens =
      6 * m56.length + 8 * h7BB.length + 4 * h7BM_BH.length + 2 * h7LM_LH.length := by
    dsimp [gens]
    iterate 4 rw [sumList_append]
    have hc : ∀ (w : Nat) (f : CreationRec → QuadForm) (xs : List CreationRec),
        sumList Prod.snd (xs.map (fun r => (f r, w))) = w * xs.length := by
      intro w f xs
      induction xs with
      | nil => simp
      | cons hd tl ih =>
        have hcons : sumList Prod.snd ((f hd, w) :: tl.map (fun r => (f r, w))) =
            w + sumList Prod.snd (tl.map (fun r => (f r, w))) := rfl
        simp only [List.map_cons, List.length_cons, hcons, ih, Nat.mul_add, Nat.mul_one]
        omega
    rw [hc 6, hc 4, hc 4, hc 4, hc 2]
    omega
  omega

/-! ### Part 5: Master `CreationCluster` Theorem (`recs.length ≥ 32` & `p.cost ≥ 366`) -/

private theorem cOutIdx_comb_pow2 (idx : Fin 16) :
    comb quadXorMod cOutList (pow2 idx.val) = cOutIdx idx := by
  rw [comb_pow2 quadXorMod cOutList idx.val (by rw [cOutList_len]; exact idx.isLt)]
  exact nthDef_finList_map qZero cOutIdx idx

private theorem evalCOutPivot_cOutIdx (a b : Fin 16) :
    evalCOutPivot b.val (cOutIdx a) = (a.val == b.val) := by
  have h := evalCOutPivot_cOutList a.val b.val a.isLt b.isLt
  unfold cOutList at h
  rw [nthDef_finList_map qZero cOutIdx a] at h
  exact h

/-- Strengthened combinatorial creation-hierarchy bound:
    Every `ValidCreationLog [] recs` containing `cOutList` has `recs.length ≥ 32`
    (hence `sumList recLowCost recs + sumList recHighCost recs ≥ 64`). -/
theorem creation_cluster_bounds (recs : List CreationRec)
    (hvlog : ValidCreationLog [] recs)
    (hcout : ∀ q ∈ cOutList, q ∈ recs.map CreationRec.q) :
    recs.length ≥ 32 ∧
    sumList recLowCost recs + sumList recHighCost recs = 2 * recs.length := by
  refine ⟨?_, sumList_recLow_add_recHigh recs⟩
  have hnd_recs : NoDup (recs.map CreationRec.q) := (validCreationLog_noDup recs [] hvlog).2
  obtain ⟨hrec_props, hparent_in_recs⟩ := validCreationLog_rec_props hvlog
  have hsub_filt_nd : ∀ (xs : List CreationRec) (F : CreationRec → Bool),
      NoDup (xs.map CreationRec.q) → NoDup ((xs.filter F).map CreationRec.q) := by
    intro xs F hnd_x
    induction xs with
    | nil => trivial
    | cons hd tl ih =>
      rcases hnd_x with ⟨hn, htl⟩
      cases hF : F hd
      · rw [filter_cons_neg F hd tl hF]; exact ih htl
      · rw [filter_cons_pos F hd tl hF, List.map_cons]
        refine ⟨?_, ih htl⟩
        intro hm; rw [List.mem_map] at hm; obtain ⟨z, hzf, hzq⟩ := hm
        exact hn (by rw [List.mem_map]; exact ⟨z, (mem_filter_imp F hzf).1, hzq⟩)
  let outRecs := recs.filter (fun r => decide (r.q ∈ cOutList))
  let nonOutRecs := recs.filter (fun r => decide (r.q ∉ cOutList))
  have hpq_out : ∀ r ∈ recs, decide (r.q ∉ cOutList) = !(decide (r.q ∈ cOutList)) := by
    intro r _
    by_cases hc : r.q ∈ cOutList
    · rw [decide_eq_true hc, decide_eq_false (fun h : r.q ∉ cOutList => h hc)]; rfl
    · rw [decide_eq_false hc, decide_eq_true hc]; rfl
  have hlen_split : recs.length = outRecs.length + nonOutRecs.length :=
    filter_partition_length _ _ recs hpq_out
  have hout_len : outRecs.length = 16 := by
    have hclen : cOutList.length = 16 := cOutList_len
    have hnd_cout : NoDup cOutList := by
      apply noDup_of_nthDef_inj qZero cOutList
      intro i j hi hj heq
      have hp1 := evalCOutPivot_cOutList i j (by rw [hclen] at hi; exact hi) (by rw [hclen] at hj; exact hj)
      have hp2 := evalCOutPivot_cOutList j j (by rw [hclen] at hj; exact hj) (by rw [hclen] at hj; exact hj)
      rw [heq, hp2, beq_true_of_eq' rfl] at hp1
      exact eq_of_beq hp1.symm
    have hnd_outq : NoDup (outRecs.map CreationRec.q) := hsub_filt_nd recs _ hnd_recs
    have hle1 : cOutList.length ≤ (outRecs.map CreationRec.q).length := by
      apply noDup_sublist_le qZero hnd_cout
      intro q hq
      have hqin := hcout q hq
      rw [List.mem_map] at hqin ⊢
      obtain ⟨r, hr, rfl⟩ := hqin
      exact ⟨r, mem_filter_of _ hr (decide_eq_true hq), rfl⟩
    have hle2 : (outRecs.map CreationRec.q).length ≤ cOutList.length := by
      apply noDup_sublist_le qZero hnd_outq
      intro q hq
      rw [List.mem_map] at hq; obtain ⟨r, hrf, rfl⟩ := hq
      exact of_decide_eq_true (mem_filter_imp _ hrf).2
    rw [List.length_map] at hle1 hle2; omega
  -- Partition `nonOutRecs` into `b34Recs` (`ImDimLe 4`) and `h5NonRecs` (`isH5`):
  let b34Recs := nonOutRecs.filter (fun x => decide (ImDimLe x.q 4))
  let h5NonRecs := nonOutRecs.filter (fun x => decide (isH5 x.q))
  have hpq_non : ∀ x ∈ nonOutRecs, decide (isH5 x.q) = !(decide (ImDimLe x.q 4)) := by
    intro x _
    by_cases h4 : ImDimLe x.q 4 <;> simp [isH5, h4]
  have hnonOut_len : nonOutRecs.length = b34Recs.length + h5NonRecs.length :=
    filter_partition_length _ _ nonOutRecs hpq_non
  -- Partition `outRecs` into `type1` (`Type-S`, since `Type-LL` is impossible on `cOutList`) and `type2` (`Type-MM`):
  let type1 := outRecs.filter (fun r => decide (¬ isH3 r.q1 ∨ ¬ isH3 r.q2))
  let type2 := outRecs.filter (fun r => decide (isH3 r.q1 ∧ isH3 r.q2))
  have hpq_type : ∀ r ∈ outRecs,
      decide (isH3 r.q1 ∧ isH3 r.q2) = !(decide (¬ isH3 r.q1 ∨ ¬ isH3 r.q2)) := by
    intro r _
    by_cases h1 : isH3 r.q1 <;> by_cases h2 : isH3 r.q2
    · rw [decide_eq_true (⟨h1, h2⟩ : isH3 r.q1 ∧ isH3 r.q2),
          decide_eq_false (by rintro (hn1 | hn2); exact hn1 h1; exact hn2 h2 : ¬ (¬ isH3 r.q1 ∨ ¬ isH3 r.q2))]; rfl
    · rw [decide_eq_false (fun h : isH3 r.q1 ∧ isH3 r.q2 => h2 h.2),
          decide_eq_true (Or.inr h2 : ¬ isH3 r.q1 ∨ ¬ isH3 r.q2)]; rfl
    · rw [decide_eq_false (fun h : isH3 r.q1 ∧ isH3 r.q2 => h1 h.1),
          decide_eq_true (Or.inl h1 : ¬ isH3 r.q1 ∨ ¬ isH3 r.q2)]; rfl
    · rw [decide_eq_false (fun h : isH3 r.q1 ∧ isH3 r.q2 => h1 h.1),
          decide_eq_true (Or.inl h1 : ¬ isH3 r.q1 ∨ ¬ isH3 r.q2)]; rfl
  have hout_split : outRecs.length = type1.length + type2.length :=
    filter_partition_length _ _ outRecs hpq_type
  have htype1_props : ∀ r ∈ type1,
      r ∈ recs ∧ r.q ∈ cOutList ∧ isTypeS r ∧
      r.q = qAdd (highParent r) (lowParent r) ∧
      ImDimLe (lowParent r) 2 ∧ lowParent r ≠ qZero ∧
      isH5 (highParent r) ∧ highParent r ∉ cOutList ∧
      highParent r ∈ h5NonRecs.map CreationRec.q := by
    intro r hr1
    obtain ⟨hrout, hdisj_b⟩ := mem_filter_imp _ hr1
    have hcond : ¬ isH3 r.q1 ∨ ¬ isH3 r.q2 := of_decide_eq_true hdisj_b
    obtain ⟨hr_recs, hrcout_b⟩ := mem_filter_imp _ hrout
    have hrcout : r.q ∈ cOutList := of_decide_eq_true hrcout_b
    obtain ⟨_, hrq_add, hq1_ne, hq2_ne⟩ := hrec_props r hr_recs
    have hrq_not7 : ¬ ImDimLe r.q 7 := by
      have hm := hrcout; simp only [cOutList, List.mem_map] at hm
      obtain ⟨idx, _, heq⟩ := hm; rw [← heq]; exact cOutIdx_not_imDimLe_7 idx
    have hts : isTypeS r := by
      by_cases h1 : isH3 r.q1
      · rcases hcond with hn1 | hn2
        · exact False.elim (hn1 h1)
        · exact Or.inl ⟨h1, hn2⟩
      · by_cases h2 : isH3 r.q2
        · exact Or.inr ⟨h1, h2⟩
        · exfalso
          exact hrq_not7 (imDimLe_mono (show 2 + 2 ≤ 7 by omega)
            (by rw [hrq_add]; exact imDimLe_add (Classical.byContradiction h1) (Classical.byContradiction h2)))
    obtain ⟨hadd_hl, hh3_hp, hlow2, hlow_ne⟩ := typeS_decomp hrq_add hq1_ne hq2_ne hts
    have hh5 : isH5 (highParent r) := fun hd4 =>
      hrq_not7 (imDimLe_mono (show 4 + 2 ≤ 7 by omega) (by rw [hadd_hl]; exact imDimLe_add hd4 hlow2))
    have hh_nout : highParent r ∉ cOutList := by
      intro hmem_out
      by_cases heq_p : r.q = highParent r
      · have hlow_z : lowParent r = qZero := by
          have := congrArg (qAdd (highParent r)) hadd_hl
          rw [← heq_p, qAdd_self_cc, ← qAdd_assoc_cc, qAdd_self_cc, zero_qAdd_cc] at this
          exact this.symm
        exact hlow_ne hlow_z
      · have hpair_not7 := cOut_pair_not_imDimLe_7 hrcout hmem_out heq_p
        have hpair_eq : qAdd r.q (highParent r) = lowParent r := by
          rw [hadd_hl, qAdd_comm_cc (highParent r) (lowParent r), qAdd_assoc_cc, qAdd_self_cc, qAdd_zero_cc]
        rw [hpair_eq] at hpair_not7
        exact hpair_not7 (imDimLe_mono (show 2 ≤ 7 by omega) hlow2)
    have hpin_recs : highParent r ∈ recs.map CreationRec.q := by
      obtain ⟨hp1_in, hp2_in⟩ := hparent_in_recs r hr_recs
      unfold highParent at hh3_hp ⊢
      by_cases hn1 : ¬ isH3 r.q1
      · have hd1 : (decide (¬ isH3 r.q1) = true) := decide_eq_true hn1
        rw [if_pos hd1] at hh3_hp ⊢; exact hp2_in hh3_hp
      · have hd1 : ¬ (decide (¬ isH3 r.q1) = true) := by rw [decide_eq_false hn1]; simp
        rw [if_neg hd1] at hh3_hp ⊢; exact hp1_in hh3_hp
    have hpin_h5 : highParent r ∈ h5NonRecs.map CreationRec.q := by
      rw [List.mem_map] at hpin_recs ⊢
      obtain ⟨x, hx_recs, hxeq⟩ := hpin_recs
      exact ⟨x, mem_filter_of _ (mem_filter_of _ hx_recs (decide_eq_true (by rw [hxeq]; exact hh_nout)))
               (decide_eq_true (by rw [hxeq]; exact hh5)), hxeq⟩
    exact ⟨hr_recs, hrcout, hts, hadd_hl, hlow2, hlow_ne, hh5, hh_nout, hpin_h5⟩
  let P1 : List QuadForm := type1.map highParent
  have hnd_P1 : NoDup P1 := by
    have hnd_t1q : NoDup (type1.map CreationRec.q) :=
      hsub_filt_nd outRecs _ (hsub_filt_nd recs _ hnd_recs)
    suffices ∀ xs : List CreationRec,
        (∀ x ∈ xs, x ∈ type1) → NoDup (xs.map CreationRec.q) → NoDup (xs.map highParent) from
      this type1 (fun _ h => h) hnd_t1q
    intro xs hxs hnd_xq
    induction xs with
    | nil => trivial
    | cons x tl ih =>
      rcases hnd_xq with ⟨hxnot, hnd_tl⟩
      refine ⟨?_, ih (fun y hy => hxs y (List.Mem.tail _ hy)) hnd_tl⟩
      intro hm; rw [List.mem_map] at hm; obtain ⟨y, hytl, hyeq⟩ := hm
      obtain ⟨_, hxcout, _, hxadd, hxlow2, _, _, _, _⟩ := htype1_props x (hxs x (List.Mem.head _))
      obtain ⟨_, hycout, _, hyadd, hylow2, _, _, _, _⟩ := htype1_props y (hxs y (List.Mem.tail _ hytl))
      have hxy_qne : x.q ≠ y.q := fun he => hxnot (by rw [List.mem_map]; exact ⟨y, hytl, he.symm⟩)
      have hpnot7 := cOut_pair_not_imDimLe_7 hxcout hycout hxy_qne
      have hpeq : qAdd x.q y.q = qAdd (lowParent x) (lowParent y) := by
        rw [hxadd, hyadd, hyeq]
        funext a b; dsimp only [qAdd]
        cases (highParent x a b) <;> cases (lowParent x a b) <;> cases (lowParent y a b) <;> rfl
      rw [hpeq] at hpnot7
      exact hpnot7 (imDimLe_mono (show 2 + 2 ≤ 7 by omega) (imDimLe_add hxlow2 hylow2))
  -- Partition `h5NonRecs` into `inP1Recs` (`length == type1.length`) and `rextRecs` (`R_ext`):
  let inP1Recs := h5NonRecs.filter (fun x => decide (x.q ∈ P1))
  let rextRecs := h5NonRecs.filter (fun x => decide (x.q ∉ P1))
  have hpq_p1 : ∀ x ∈ h5NonRecs, decide (x.q ∉ P1) = !(decide (x.q ∈ P1)) := by
    intro x _
    by_cases hp : x.q ∈ P1
    · rw [decide_eq_true hp, decide_eq_false (fun hn : x.q ∉ P1 => hn hp)]; rfl
    · rw [decide_eq_false hp, decide_eq_true hp]; rfl
  have hh5_split : h5NonRecs.length = inP1Recs.length + rextRecs.length :=
    filter_partition_length _ _ h5NonRecs hpq_p1
  have hinP1_len : inP1Recs.length = type1.length := by
    have hnd_inP1 : NoDup (inP1Recs.map CreationRec.q) :=
      hsub_filt_nd h5NonRecs _ (hsub_filt_nd nonOutRecs _ (hsub_filt_nd recs _ hnd_recs))
    have hle1 : P1.length ≤ (inP1Recs.map CreationRec.q).length := by
      apply noDup_sublist_le qZero hnd_P1
      intro q hq
      have hqh5 : q ∈ h5NonRecs.map CreationRec.q := by
        dsimp [P1] at hq; rw [List.mem_map] at hq; obtain ⟨r, hr1, rfl⟩ := hq
        exact (htype1_props r hr1).2.2.2.2.2.2.2.2
      rw [List.mem_map] at hqh5 ⊢
      obtain ⟨x, hxh5, rfl⟩ := hqh5
      exact ⟨x, mem_filter_of _ hxh5 (decide_eq_true hq), rfl⟩
    have hle2 : (inP1Recs.map CreationRec.q).length ≤ P1.length := by
      apply noDup_sublist_le qZero hnd_inP1
      intro q hq; rw [List.mem_map] at hq; obtain ⟨x, hxf, rfl⟩ := hq
      exact of_decide_eq_true (mem_filter_imp _ hxf).2
    simp only [List.length_map, P1] at hle1 hle2; omega
  -- Partition `type2` into `type2In` (an operand in `cOutList ∨ P1`) and `type2Out` (neither operand in `cOutList ∨ P1`):
  let isInOP (q : QuadForm) : Prop := q ∈ cOutList ∨ q ∈ P1
  let type2In := recs.filter (fun r => decide (r.q ∈ cOutList ∧ isH3 r.q1 ∧ isH3 r.q2 ∧ (isInOP r.q1 ∨ isInOP r.q2)))
  let type2Out := type2.filter (fun r => decide (¬ isInOP r.q1 ∧ ¬ isInOP r.q2))
  have htype2_part : type2.length = type2In.length + type2Out.length := by
    let t2In' := type2.filter (fun r => decide (isInOP r.q1 ∨ isInOP r.q2))
    have hpq2 : ∀ r ∈ type2,
        decide (¬ isInOP r.q1 ∧ ¬ isInOP r.q2) = !(decide (isInOP r.q1 ∨ isInOP r.q2)) := by
      intro r _
      by_cases h1 : isInOP r.q1 <;> by_cases h2 : isInOP r.q2
      · rw [decide_eq_false (fun h : ¬ isInOP r.q1 ∧ ¬ isInOP r.q2 => h.1 h1),
            decide_eq_true (Or.inl h1 : isInOP r.q1 ∨ isInOP r.q2)]; rfl
      · rw [decide_eq_false (fun h : ¬ isInOP r.q1 ∧ ¬ isInOP r.q2 => h.1 h1),
            decide_eq_true (Or.inl h1 : isInOP r.q1 ∨ isInOP r.q2)]; rfl
      · rw [decide_eq_false (fun h : ¬ isInOP r.q1 ∧ ¬ isInOP r.q2 => h.2 h2),
            decide_eq_true (Or.inr h2 : isInOP r.q1 ∨ isInOP r.q2)]; rfl
      · rw [decide_eq_true (⟨h1, h2⟩ : ¬ isInOP r.q1 ∧ ¬ isInOP r.q2),
            decide_eq_false (by rintro (ha | hb); exact h1 ha; exact h2 hb : ¬ (isInOP r.q1 ∨ isInOP r.q2))]; rfl
    have hsp := filter_partition_length _ _ type2 hpq2
    have heq_in : t2In' = type2In := by
      dsimp [t2In', type2, outRecs, type2In]
      simp only [List.filter_filter]
      congr 1; funext r
      by_cases hc : r.q ∈ cOutList <;> by_cases h1 : isH3 r.q1 <;>
        by_cases h2 : isH3 r.q2 <;> by_cases hi : isInOP r.q1 ∨ isInOP r.q2 <;>
        simp [hc, h1, h2, hi]
    rw [← heq_in]; exact hsp
  -- Bound 1 (`R_ext` Linear Independence on `type2Out`):
  let genRext : List QuadForm := (b34Recs.map CreationRec.q) ++ (rextRecs.map CreationRec.q)
  have hmem_genRext : ∀ q, q ∈ recs.map CreationRec.q → ¬ isInOP q → q ∈ genRext := by
    intro q hqin hnot_op
    have hnout : q ∉ cOutList := fun hc => hnot_op (Or.inl hc)
    have hnp1 : q ∉ P1 := fun hp => hnot_op (Or.inr hp)
    rw [List.mem_map] at hqin; obtain ⟨x, hx_recs, rfl⟩ := hqin
    have hx_non : x ∈ nonOutRecs := mem_filter_of _ hx_recs (decide_eq_true hnout)
    dsimp [genRext]
    by_cases h4 : ImDimLe x.q 4
    · exact List.mem_append_left _ (by rw [List.mem_map]; exact ⟨x, mem_filter_of _ hx_non (decide_eq_true h4), rfl⟩)
    · have hxh5 : x ∈ h5NonRecs := mem_filter_of _ hx_non (decide_eq_true h4)
      exact List.mem_append_right _ (by rw [List.mem_map]; exact ⟨x, mem_filter_of _ hxh5 (decide_eq_true hnp1), rfl⟩)
  have htype2Out_le : type2Out.length ≤ b34Recs.length + rextRecs.length := by
    have hnd_t2o : NoDup (type2Out.map CreationRec.q) :=
      hsub_filt_nd type2 _ (hsub_filt_nd outRecs _ (hsub_filt_nd recs _ hnd_recs))
    have hle := cOut_sublist_le_span_len genRext (type2Out.map CreationRec.q) hnd_t2o
      (fun q hq => by
        rw [List.mem_map] at hq; obtain ⟨r, hrf, rfl⟩ := hq
        exact of_decide_eq_true (mem_filter_imp _ (mem_filter_imp _ (mem_filter_imp _ hrf).1).1).2)
      (fun q hq => by
        rw [List.mem_map] at hq; obtain ⟨r, hrf, rfl⟩ := hq
        obtain ⟨hrt2, hnoop_b⟩ := mem_filter_imp _ hrf
        obtain ⟨hnop1, hnop2⟩ := of_decide_eq_true hnoop_b
        obtain ⟨hrout, hboth_b⟩ := mem_filter_imp _ hrt2
        obtain ⟨hh1, hh2⟩ := of_decide_eq_true hboth_b
        have hr_recs : r ∈ recs := (mem_filter_imp _ hrout).1
        obtain ⟨_, hrq_add, _, _⟩ := hrec_props r hr_recs
        obtain ⟨hp1_in, hp2_in⟩ := hparent_in_recs r hr_recs
        rw [hrq_add]
        exact inSpan_add quadXorMod genRext
          (inSpan_mem quadXorMod genRext (hmem_genRext r.q1 (hp1_in hh1) hnop1))
          (inSpan_mem quadXorMod genRext (hmem_genRext r.q2 (hp2_in hh2) hnop2)))
    simp only [List.length_map, genRext, List.length_append] at hle
    exact hle
  -- Bound 2 (`extParent` maps `type2In` injectively into `rextRecs.map CreationRec.q`):
  have hunpack_op : ∀ (q_op : QuadForm), isInOP q_op →
      ∃ (idx : Fin 16) (err : QuadForm),
        q_op = qAdd (cOutIdx idx) err ∧ ImDimLe err 2 ∧
        ∀ (y : CreationRec), y ∈ recs → isH3 y.q1 ∧ isH3 y.q2 → q_op ≠ y.q → cOutIdx idx ≠ y.q := by
    intro q_op hop
    rcases hop with hco | hp1_mem
    · simp only [cOutList, List.mem_map] at hco
      obtain ⟨idx, _, heq⟩ := hco
      refine ⟨idx, qZero, by rw [heq, qAdd_zero_cc], imDimLe_mono (show 0 ≤ 2 by omega) imDimLe_zero, ?_⟩
      intro y _ _ hne; rw [heq]; exact hne
    · dsimp [P1] at hp1_mem; rw [List.mem_map] at hp1_mem
      obtain ⟨rt, hrt1, hhp_eq⟩ := hp1_mem
      obtain ⟨hrt_recs, hrt_cout, _, hrt_add, hrt_low2, _, _, _, _⟩ := htype1_props rt hrt1
      simp only [cOutList, List.mem_map] at hrt_cout
      obtain ⟨idx, _, hidx_eq⟩ := hrt_cout
      have hqp_eq : q_op = qAdd (cOutIdx idx) (lowParent rt) := by
        rw [← hhp_eq, hidx_eq, hrt_add]
        funext a b; dsimp only [qAdd]
        cases (highParent rt a b) <;> cases (lowParent rt a b) <;> rfl
      refine ⟨idx, lowParent rt, hqp_eq, hrt_low2, ?_⟩
      intro y hy_recs hy_both _ hceq
      rw [hidx_eq] at hceq
      have hrty_ne : rt ≠ y := by
        intro heq; subst heq
        have hdisj : ¬ isH3 rt.q1 ∨ ¬ isH3 rt.q2 := of_decide_eq_true (mem_filter_imp _ hrt1).2
        rcases hdisj with hn1 | hn2
        · exact hn1 hy_both.1
        · exact hn2 hy_both.2
      obtain ⟨i1, hi1, hnth1⟩ := exists_nthDef_of_mem ⟨qZero, qZero, qZero⟩ recs hrt_recs
      obtain ⟨i2, hi2, hnth2⟩ := exists_nthDef_of_mem ⟨qZero, qZero, qZero⟩ recs hy_recs
      have hlen_map : (recs.map CreationRec.q).length = recs.length := List.length_map _
      have hmap_nth : ∀ k, k < recs.length →
          nthDef qZero (recs.map CreationRec.q) k = (nthDef ⟨qZero, qZero, qZero⟩ recs k).q := by
        suffices ∀ (ls : List CreationRec) (k : Nat), k < ls.length →
            nthDef qZero (ls.map CreationRec.q) k = (nthDef ⟨qZero, qZero, qZero⟩ ls k).q from
          this recs
        intro ls
        induction ls with
        | nil => intro k hk; simp at hk
        | cons a ls' ih =>
          intro k hk
          cases k with
          | zero => rfl
          | succ k' => simp only [List.length_cons] at hk; exact ih k' (by omega)
      have hi12 : i1 = i2 := nthDef_inj_of_noDup qZero (recs.map CreationRec.q) hnd_recs i1 i2
        (by rw [hlen_map]; exact hi1) (by rw [hlen_map]; exact hi2)
        (by rw [hmap_nth i1 hi1, hmap_nth i2 hi2, hnth1, hnth2, hceq])
      rw [hi12, hnth2] at hnth1
      exact hrty_ne hnth1.symm
  let inParent (r : CreationRec) : QuadForm := if decide (isInOP r.q1) then r.q1 else r.q2
  let extParent (r : CreationRec) : QuadForm := if decide (isInOP r.q1) then r.q2 else r.q1
  have hchron_in : ChronParents type2In := chronParents_filter _ recs [] hvlog
  have hext_props : ∀ r ∈ type2In,
      r ∈ recs ∧ r.q ∈ cOutList ∧ isH3 r.q1 ∧ isH3 r.q2 ∧
      r.q = qAdd (inParent r) (extParent r) ∧
      isInOP (inParent r) ∧
      extParent r ∈ rextRecs.map CreationRec.q := by
    suffices ∀ xs : List CreationRec,
        ChronParents xs →
        (∀ z ∈ xs, z ∈ type2In) →
        ∀ r ∈ xs,
          r ∈ recs ∧ r.q ∈ cOutList ∧ isH3 r.q1 ∧ isH3 r.q2 ∧
          r.q = qAdd (inParent r) (extParent r) ∧
          isInOP (inParent r) ∧
          extParent r ∈ rextRecs.map CreationRec.q from
      this type2In hchron_in (fun _ h => h)
    intro xs hcp hsub_in
    induction hcp with
    | nil => intro _ h; cases h
    | cons x tl hx1 hx2 _ ih =>
      intro r hr_mem
      cases hr_mem with
      | head =>
        have hxin : x ∈ type2In := hsub_in x (List.Mem.head _)
        obtain ⟨hx_recs, hxc_b⟩ := mem_filter_imp _ hxin
        obtain ⟨hxcout, hh1, hh2, hop_or⟩ := of_decide_eq_true hxc_b
        obtain ⟨_, hxq_add, _, _⟩ := hrec_props x hx_recs
        obtain ⟨hp1_in, hp2_in⟩ := hparent_in_recs x hx_recs
        have hne1x : x.q1 ≠ x.q := (hx1 hh1).1
        have hne2x : x.q2 ≠ x.q := (hx2 hh2).1
        have hnot_both_op : ¬ (isInOP x.q1 ∧ isInOP x.q2) := by
          rintro ⟨hop1, hop2⟩
          obtain ⟨i1, e1, heq1, hd1, hnc1⟩ := hunpack_op x.q1 hop1
          obtain ⟨i2, e2, heq2, hd2, hnc2⟩ := hunpack_op x.q2 hop2
          have hxc_m := hxcout; simp only [cOutList, List.mem_map] at hxc_m
          obtain ⟨ix, _, hix_eq⟩ := hxc_m
          have hi1_ne : i1.val ≠ ix.val := fun hv => hnc1 x hx_recs ⟨hh1, hh2⟩ hne1x (by rw [← hix_eq]; exact congrArg cOutIdx (Fin.ext hv))
          have hi2_ne : i2.val ≠ ix.val := fun hv => hnc2 x hx_recs ⟨hh1, hh2⟩ hne2x (by rw [← hix_eq]; exact congrArg cOutIdx (Fin.ext hv))
          let m := maskXor 16 (pow2 ix.val) (maskXor 16 (pow2 i1.val) (pow2 i2.val))
          have hm_comb : omegaMask m = qAdd e1 e2 := by
            unfold omegaMask
            have h1 := comb_maskXor quadXorMod cOutList (pow2 ix.val) (maskXor 16 (pow2 i1.val) (pow2 i2.val))
            have h2 := comb_maskXor quadXorMod cOutList (pow2 i1.val) (pow2 i2.val)
            rw [cOutList_len] at h1 h2
            rw [h1, h2, cOutIdx_comb_pow2 ix, cOutIdx_comb_pow2 i1, cOutIdx_comb_pow2 i2]
            change qAdd (cOutIdx ix) (qAdd (cOutIdx i1) (cOutIdx i2)) = qAdd e1 e2
            rw [hix_eq, hxq_add, heq1, heq2]
            funext a b; dsimp only [qAdd]
            cases (cOutIdx i1 a b) <;> cases (e1 a b) <;> cases (cOutIdx i2 a b) <;> cases (e2 a b) <;> rfl
          have hm_pos : m > 0 := by
            by_cases hmz : m = 0
            · have hz : omegaMask m = qZero := by rw [hmz]; exact comb_zero quadXorMod cOutList
              have hev : evalCOutPivot ix.val (omegaMask m) = true := by
                unfold omegaMask
                have h1 := comb_maskXor quadXorMod cOutList (pow2 ix.val) (maskXor 16 (pow2 i1.val) (pow2 i2.val))
                have h2 := comb_maskXor quadXorMod cOutList (pow2 i1.val) (pow2 i2.val)
                rw [cOutList_len] at h1 h2
                rw [h1, h2, cOutIdx_comb_pow2 ix, cOutIdx_comb_pow2 i1, cOutIdx_comb_pow2 i2]
                change evalCOutPivot ix.val (qAdd (cOutIdx ix) (qAdd (cOutIdx i1) (cOutIdx i2))) = true
                rw [evalCOutPivot_add, evalCOutPivot_add,
                    evalCOutPivot_cOutIdx ix ix, evalCOutPivot_cOutIdx i1 ix, evalCOutPivot_cOutIdx i2 ix,
                    beq_true_of_eq' rfl, beq_false_of_ne' hi1_ne, beq_false_of_ne' hi2_ne]; rfl
              rw [hz, evalCOutPivot_zero] at hev; cases hev
            · omega
          exact omegaMask_not_imDimLe_7 (maskXor_lt_pow2 16 _ _) hm_pos
            (by rw [hm_comb]; exact imDimLe_mono (show 2 + 2 ≤ 7 by omega) (imDimLe_add hd1 hd2))
        have hin_ext : x.q = qAdd (inParent x) (extParent x) ∧ isInOP (inParent x) ∧
            ¬ isInOP (extParent x) ∧ isH3 (extParent x) ∧ extParent x ∈ recs.map CreationRec.q ∧
            inParent x ≠ x.q := by
          dsimp [inParent, extParent]
          by_cases hop1 : isInOP x.q1
          · have hdop : (decide (isInOP x.q1) = true) := decide_eq_true hop1
            rw [if_pos hdop, if_pos hdop]
            exact ⟨hxq_add, hop1, fun hop2 => hnot_both_op ⟨hop1, hop2⟩, hh2, hp2_in hh2, hne1x⟩
          · have hdop : ¬ (decide (isInOP x.q1) = true) := by rw [decide_eq_false hop1]; simp
            rw [if_neg hdop, if_neg hdop]
            have hop2 : isInOP x.q2 := by rcases hop_or with h | h; { exact False.elim (hop1 h) }; exact h
            exact ⟨by rw [hxq_add, qAdd_comm_cc], hop2, hop1, hh1, hp1_in hh1, hne2x⟩
        obtain ⟨hx_ie, hop_in, hnop_ext, hh3_ext, hext_in_recs, hin_ne_x⟩ := hin_ext
        have hext_h5 : isH5 (extParent x) := by
          intro hd4_ext
          obtain ⟨i1, e1, heq1, hd1, hnc1⟩ := hunpack_op (inParent x) hop_in
          have hc1_ne : x.q ≠ cOutIdx i1 := Ne.symm (hnc1 x hx_recs ⟨hh1, hh2⟩ hin_ne_x)
          have hpnot7 := cOut_pair_not_imDimLe_7 hxcout
            (by simp only [cOutList, List.mem_map]; exact ⟨i1, mem_finList i1, rfl⟩) hc1_ne
          have hpeq : qAdd x.q (cOutIdx i1) = qAdd e1 (extParent x) := by
            rw [hx_ie, heq1]
            funext a b; dsimp only [qAdd]
            cases (cOutIdx i1 a b) <;> cases (e1 a b) <;> cases (extParent x a b) <;> rfl
          rw [hpeq] at hpnot7
          exact hpnot7 (imDimLe_mono (show 2 + 4 ≤ 7 by omega) (imDimLe_add hd1 hd4_ext))
        have hext_rext : extParent x ∈ rextRecs.map CreationRec.q := by
          have hmem := hmem_genRext (extParent x) hext_in_recs hnop_ext
          dsimp [genRext] at hmem
          rcases List.mem_append.mp hmem with hb | hre
          · rw [List.mem_map] at hb; obtain ⟨z, hzb, hzeq⟩ := hb
            exact False.elim (hext_h5 (by rw [← hzeq]; exact of_decide_eq_true (mem_filter_imp _ hzb).2))
          · exact hre
        exact ⟨hx_recs, hxcout, hh1, hh2, hx_ie, hop_in, hext_rext⟩
      | tail _ htl => exact ih (fun z hz => hsub_in z (List.Mem.tail _ hz)) r htl
  have hnd_ext : NoDup (type2In.map extParent) := by
    have hnd_t2iq : NoDup (type2In.map CreationRec.q) := hsub_filt_nd recs _ hnd_recs
    suffices ∀ xs : List CreationRec,
        ChronParents xs →
        NoDup (xs.map CreationRec.q) →
        (∀ z ∈ xs, z ∈ type2In) →
        NoDup (xs.map extParent) from
      this type2In hchron_in hnd_t2iq (fun _ h => h)
    intro xs hcp
    induction hcp with
    | nil => intro _ _; trivial
    | cons x tl hx1 hx2 _ ih =>
      intro ⟨hxq_not, hnd_tl⟩ hsub_in
      refine ⟨?_, ih hnd_tl (fun z hz => hsub_in z (List.Mem.tail _ hz))⟩
      intro hm; rw [List.mem_map] at hm; obtain ⟨y, hytl, hreq⟩ := hm
      obtain ⟨hx_recs, hxcout, hxh1, hxh2, hx_ie, hx_op, _⟩ := hext_props x (hsub_in x (List.Mem.head _))
      obtain ⟨hy_recs, hycout, hyh1, hyh2, hy_ie, hy_op, _⟩ := hext_props y (hsub_in y (List.Mem.tail _ hytl))
      have hxy_qne : x.q ≠ y.q := fun he => hxq_not (by rw [List.mem_map]; exact ⟨y, hytl, he.symm⟩)
      have hin_x_ne_y : inParent x ≠ y.q := by
        dsimp [inParent]
        by_cases hop1 : isInOP x.q1
        · rw [if_pos (decide_eq_true hop1)]; exact (hx1 hxh1).2 y hytl
        · rw [if_neg (by rw [decide_eq_false hop1]; simp)]; exact (hx2 hxh2).2 y hytl
      have hin_y_ne_y : inParent y ≠ y.q := by
        obtain ⟨hy_s1, hy_s2⟩ := chronParents_self ‹ChronParents tl› y hytl
        dsimp [inParent]
        by_cases hop1 : isInOP y.q1
        · rw [if_pos (decide_eq_true hop1)]; exact hy_s1 hyh1
        · rw [if_neg (by rw [decide_eq_false hop1]; simp)]; exact hy_s2 hyh2
      obtain ⟨i1, e1, heq1, hd1, hnc1⟩ := hunpack_op (inParent x) hx_op
      obtain ⟨i2, e2, heq2, hd2, hnc2⟩ := hunpack_op (inParent y) hy_op
      have hxc_m := hxcout; simp only [cOutList, List.mem_map] at hxc_m; obtain ⟨ix, _, hix_eq⟩ := hxc_m
      have hyc_m := hycout; simp only [cOutList, List.mem_map] at hyc_m; obtain ⟨iy, _, hiy_eq⟩ := hyc_m
      have hix_ne_iy : ix.val ≠ iy.val := fun hv => hxy_qne (by rw [← hix_eq, ← hiy_eq, Fin.ext hv])
      have hi1_ne_iy : i1.val ≠ iy.val := fun hv => hnc1 y hy_recs ⟨hyh1, hyh2⟩ hin_x_ne_y (by rw [← hiy_eq, Fin.ext hv])
      have hi2_ne_iy : i2.val ≠ iy.val := fun hv => hnc2 y hy_recs ⟨hyh1, hyh2⟩ hin_y_ne_y (by rw [← hiy_eq, Fin.ext hv])
      let m := maskXor 16 (maskXor 16 (pow2 ix.val) (pow2 i1.val)) (maskXor 16 (pow2 iy.val) (pow2 i2.val))
      have hm_comb : omegaMask m = qAdd e1 e2 := by
        unfold omegaMask
        have h0 := comb_maskXor quadXorMod cOutList (maskXor 16 (pow2 ix.val) (pow2 i1.val)) (maskXor 16 (pow2 iy.val) (pow2 i2.val))
        have h1 := comb_maskXor quadXorMod cOutList (pow2 ix.val) (pow2 i1.val)
        have h2 := comb_maskXor quadXorMod cOutList (pow2 iy.val) (pow2 i2.val)
        rw [cOutList_len] at h0 h1 h2
        rw [h0, h1, h2, cOutIdx_comb_pow2 ix, cOutIdx_comb_pow2 i1, cOutIdx_comb_pow2 iy, cOutIdx_comb_pow2 i2]
        change qAdd (qAdd (cOutIdx ix) (cOutIdx i1)) (qAdd (cOutIdx iy) (cOutIdx i2)) = qAdd e1 e2
        rw [hix_eq, hiy_eq, hx_ie, hy_ie, heq1, heq2, hreq]
        funext a b; dsimp only [qAdd]
        cases (cOutIdx i1 a b) <;> cases (e1 a b) <;> cases (cOutIdx i2 a b) <;> cases (e2 a b) <;> cases (extParent x a b) <;> rfl
      have hm_pos : m > 0 := by
        by_cases hmz : m = 0
        · have hz : omegaMask m = qZero := by rw [hmz]; exact comb_zero quadXorMod cOutList
          have hev : evalCOutPivot iy.val (omegaMask m) = true := by
            unfold omegaMask
            have h0 := comb_maskXor quadXorMod cOutList (maskXor 16 (pow2 ix.val) (pow2 i1.val)) (maskXor 16 (pow2 iy.val) (pow2 i2.val))
            have h1 := comb_maskXor quadXorMod cOutList (pow2 ix.val) (pow2 i1.val)
            have h2 := comb_maskXor quadXorMod cOutList (pow2 iy.val) (pow2 i2.val)
            rw [cOutList_len] at h0 h1 h2
            rw [h0, h1, h2, cOutIdx_comb_pow2 ix, cOutIdx_comb_pow2 i1, cOutIdx_comb_pow2 iy, cOutIdx_comb_pow2 i2]
            change evalCOutPivot iy.val (qAdd (qAdd (cOutIdx ix) (cOutIdx i1)) (qAdd (cOutIdx iy) (cOutIdx i2))) = true
            rw [evalCOutPivot_add, evalCOutPivot_add, evalCOutPivot_add,
                evalCOutPivot_cOutIdx ix iy, evalCOutPivot_cOutIdx i1 iy,
                evalCOutPivot_cOutIdx iy iy, evalCOutPivot_cOutIdx i2 iy,
                beq_false_of_ne' hix_ne_iy, beq_false_of_ne' hi1_ne_iy,
                beq_true_of_eq' rfl, beq_false_of_ne' hi2_ne_iy]; rfl
          rw [hz, evalCOutPivot_zero] at hev; cases hev
        · omega
      exact omegaMask_not_imDimLe_7 (maskXor_lt_pow2 16 _ _) hm_pos
        (by rw [hm_comb]; exact imDimLe_mono (show 2 + 2 ≤ 7 by omega) (imDimLe_add hd1 hd2))
  have htype2In_le_rext : type2In.length ≤ rextRecs.length := by
    have hle := noDup_sublist_le qZero hnd_ext (ys := rextRecs.map CreationRec.q) (fun q hq => by
      rw [List.mem_map] at hq; obtain ⟨r, hr, rfl⟩ := hq
      exact (hext_props r hr).2.2.2.2.2.2)
    simp only [List.length_map] at hle
    exact hle
  -- Bound 3 (`d = 4` Plotkin): `60 ≤ 4 * b34Recs.length + 2 * (h5NonRecs.length + type1.length)`:
  have hd4 := plotkin_d4_bound recs hvlog hcout
  let b34_p := recs.filter (fun r => decide (r.q ∉ cOutList ∧ ImDimLe r.q 4))
  let h5TypeS := recs.filter (fun r => decide (isH5 r.q ∧ isTypeS r))
  change 60 ≤ 4 * b34_p.length + 2 * h5TypeS.length at hd4
  have hb34_eq : b34_p.length = b34Recs.length := by
    have heq : b34_p = b34Recs := by
      dsimp [b34_p, b34Recs, nonOutRecs]
      simp only [List.filter_filter]
      congr 1; funext r
      by_cases hc : r.q ∈ cOutList <;> by_cases h4 : ImDimLe r.q 4 <;>
        simp [hc, h4]
    rw [heq]
  have hh5TypeS_le : h5TypeS.length ≤ h5NonRecs.length + type1.length := by
    have hnd_h5ts : NoDup (h5TypeS.map CreationRec.q) := hsub_filt_nd recs _ hnd_recs
    have hle := noDup_sublist_le qZero hnd_h5ts
      (ys := (h5NonRecs.map CreationRec.q) ++ (type1.map CreationRec.q))
      (fun q hq => by
        rw [List.mem_map] at hq; obtain ⟨r, hrf, rfl⟩ := hq
        obtain ⟨hr_recs, hc_b⟩ := mem_filter_imp _ hrf
        obtain ⟨hh5, hts⟩ := of_decide_eq_true hc_b
        by_cases hco : r.q ∈ cOutList
        · apply List.mem_append_right; rw [List.mem_map]
          have h12 : ¬ isH3 r.q1 ∨ ¬ isH3 r.q2 := by
            rcases hts with ⟨_, hn2⟩ | ⟨hn1, _⟩; { exact Or.inr hn2 }; { exact Or.inl hn1 }
          exact ⟨r, mem_filter_of _ (mem_filter_of _ hr_recs (decide_eq_true hco)) (decide_eq_true h12), rfl⟩
        · apply List.mem_append_left; rw [List.mem_map]
          exact ⟨r, mem_filter_of _ (mem_filter_of _ hr_recs (decide_eq_true hco)) (decide_eq_true hh5), rfl⟩)
    simp only [List.length_map, List.length_append] at hle
    exact hle
  omega

/-- Master Unconditional Lower Bound (`p.cost ≥ 366`). -/
theorem matmul4x4_cost_ge_366 (p : Program) (hv : ValidMatmul4x4 p) :
    p.cost ≥ 366 := by
  obtain ⟨hlen_in, hpos_in, hnd_in, finalMem, opsCost, hrun, hcol⟩ := unpack_valid p hv
  let initMem := List.zip p.inputs (symbolicInputs 4)
  have hops_pos := runOps_srcs_pos p.ops hrun
  have hout_pos := (collectOutputs_props p.outputs hcol).2.1
  have htier := cost_ge_tier_sum p hops_pos hout_pos
  have hexit := exitReads_sum_ge_50 hcol
  have hsplit0 := opsReadsAbove_0_eq_three_split p.ops hrun
  have hsplit1 := opsReadsAbove_eq_two_split 1 p.ops hrun
  have hsplit4 := opsReadsAbove_eq_two_split 4 p.ops hrun
  have hsplit9 := opsReadsAbove_eq_two_split 9 p.ops hrun
  have hsplit16 := opsReadsAbove_eq_two_split 16 p.ops hrun
  have hsplit25 := opsReadsAbove_eq_two_split 25 p.ops hrun
  have hqz220 := qZero_tiers_sum_ge_220 p hlen_in hpos_in hnd_in hrun hcol
  have hvd0 : ∀ a v, memGet initMem a = some v → ValidDeg v :=
    fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1
  have hseen0 : ∀ a v, memGet initMem a = some v → isH3 (qOfPoly v) → qOfPoly v ∈ ([] : List QuadForm) :=
    fun a v hm hh3 => False.elim (hh3 (by
      rw [(initMem_validDeg_and_qZero p.inputs a v hm).2]
      exact imDimLe_mono (show 0 ≤ 2 by omega) imDimLe_zero))
  obtain ⟨hvlog, hfin_seen, hqnz1_ge, hhi0_ge⟩ :=
    buildCreations_props p.ops initMem finalMem 0 opsCost [] hrun hvd0 hseen0
  have hlow0_ge := buildCreations_lowCost_bound p.ops initMem finalMem 0 opsCost [] hrun hvd0 hseen0
  simp only [List.nil_append] at hfin_seen
  obtain ⟨hlen_out, _, hnth_out⟩ := collectOutputs_props p.outputs hcol
  rw [expectedMatmulOutputs4_len] at hlen_out
  have hcout_in_recs : ∀ q ∈ cOutList, q ∈ (buildCreations initMem [] p.ops).map CreationRec.q := by
    intro q hq
    simp only [cOutList, List.mem_map] at hq
    obtain ⟨idx, _, rfl⟩ := hq
    have hidx : idx.val < p.outputs.length := by rw [hlen_out]; exact idx.isLt
    have hm := hnth_out idx.val hidx
    have hq_eq : qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val) = cOutIdx idx := by
      have : idx.val = 4 * (idx.val / 4) + idx.val % 4 := by omega
      conv => lhs; rw [this]
      exact qOfPoly_expected ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩
    have hh3 : isH3 (qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val)) := by
      intro hd2; rw [hq_eq] at hd2
      exact cOutIdx_not_imDimLe_7 idx (imDimLe_mono (show 2 ≤ 7 by omega) hd2)
    rw [← hq_eq]
    exact hfin_seen _ _ hm hh3
  obtain ⟨hrecs_32, hcost_2n⟩ :=
    creation_cluster_bounds (buildCreations initMem [] p.ops) hvlog hcout_in_recs
  unfold opsReadsAbove at htier
  dsimp only [initMem] at *
  omega

end Matmul4x4.Proofs.CreationCluster
