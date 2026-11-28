import Matmul4x4.Proofs.FourUse

namespace Matmul4x4.Proofs.FourCellArrivalRank

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse

private def forms (m : Mem) (as : List Nat) : List LinVec :=
  myFilterMap (fun a => (memGet m a).map lOfPoly) as

/-- A write that reads outside the scratchpad may supply one new linear
direction. A multiplication instead charges its direct outside operands. -/
def arrivals (direct : Bool) (m next : Mem) (i : Inst) : List LinVec :=
  if isMulInst i then
    if direct then forms m ((instSrcs i).filter (4 < ·)) else []
  else if instDst i ≤ 4 ∧ 0 < countGt 4 (instSrcs i) then
    forms next [instDst i]
  else []

def slots (direct : Bool) (i : Inst) : Nat :=
  if isMulInst i then if direct then countGt 4 (instSrcs i) else 0
  else if instDst i ≤ 4 ∧ 0 < countGt 4 (instSrcs i) then 1 else 0

def groupArrivals (direct : Bool) : Mem → List Inst → List LinVec
  | _, [] => []
  | m, i :: tail =>
    match stepInst m 0 i with
    | none => []
    | some (next, _) => arrivals direct m next i ++ groupArrivals direct next tail

def groupOperands (direct : Bool) : Mem → List Inst → List LinVec
  | _, [] => []
  | m, i :: tail =>
    match stepInst m 0 i with
    | none => []
    | some (next, _) =>
      (if isMulInst i then forms m ((instSrcs i).filter (fun a => direct || decide (a ≤ 4))) else []) ++
        groupOperands direct next tail

private theorem mem_forms {m : Mem} {as : List Nat} {v : LinVec}
    (h : v ∈ forms m as) :
    ∃ a ∈ as, ∃ w, memGet m a = some w ∧ lOfPoly w = v := by
  induction as with
  | nil => simp [forms, myFilterMap] at h
  | cons a as ih =>
    cases hm : memGet m a with
    | none =>
      obtain ⟨b, hb, w, hw, hv⟩ := ih (by simpa [forms, myFilterMap, hm] using h)
      exact ⟨b, List.Mem.tail _ hb, w, hw, hv⟩
    | some w =>
      simp only [forms, myFilterMap, hm, Option.map_some, List.mem_cons] at h
      rcases h with rfl | ht
      · exact ⟨a, List.Mem.head _, w, hm, rfl⟩
      · obtain ⟨b, hb, w, hw, hv⟩ := ih ht
        exact ⟨b, List.Mem.tail _ hb, w, hw, hv⟩

private theorem form_mem {m : Mem} {as : List Nat} {a : Nat} {w : Poly}
    (ha : a ∈ as) (hw : memGet m a = some w) : lOfPoly w ∈ forms m as :=
  mem_myFilterMap_of _ ha (by rw [hw]; rfl)

private theorem lift_span {gs more : List LinVec} {v : LinVec}
    (h : InSpan linXorMod gs v) : InSpan linXorMod (gs ++ more) v :=
  inSpan_mono linXorMod gs (fun _ h => inSpan_mem linXorMod _ (List.mem_append_left _ h)) h

private theorem src_le_four {i : Inst} {a : Nat}
    (hzero : countGt 4 (instSrcs i) = 0) (ha : a ∈ instSrcs i) : a ≤ 4 := by
  apply Classical.byContradiction
  intro hn
  have hm : a ∈ (instSrcs i).filter (4 < ·) := List.mem_filter.mpr ⟨ha, by simpa using hn⟩
  have he : ((instSrcs i).filter (4 < ·)).length = 0 :=
    (filter_gt_len_eq_countGt 4 (instSrcs i)).trans hzero
  simp [List.length_eq_zero_iff.mp he] at hm

private theorem local_write {direct : Bool} {m next : Mem} {c d : Nat} {i : Inst}
    (hs : stepInst m c i = some (next, d))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    {gs : List LinVec}
    (hl : ∀ a v, 1 ≤ a → a ≤ 4 → memGet m a = some v → InSpan linXorMod gs (lOfPoly v))
    (a : Nat) (v : Poly) (ha : 1 ≤ a) (h4 : a ≤ 4) (hv : memGet next a = some v) :
    InSpan linXorMod (gs ++ arrivals direct m next i) (lOfPoly v) := by
  by_cases he : a = instDst i
  · subst a
    by_cases hm : isMulInst i = true
    · cases i <;> simp [isMulInst] at hm
      obtain ⟨u, w, p, hu, hw, hp, rfl⟩ := stepInst_mul_inv hs
      simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
      subst v
      rw [(polyMulChecked_props (hd _ u hu) (hd _ w hw) hp).2.1]
      exact inSpan_zero linXorMod _
    · by_cases hc : 0 < countGt 4 (instSrcs i)
      · rw [arrivals, ite_eq_right hm, ite_eq_left ⟨h4, hc⟩]
        exact inSpan_mem linXorMod _ (List.mem_append_right _ (form_mem (by simp) hv))
      · have hsrc (s : Nat) (hsm : s ∈ instSrcs i) (w : Poly) (hw : memGet m s = some w) :
            InSpan linXorMod (gs ++ arrivals direct m next i) (lOfPoly w) :=
          lift_span (hl s w ((stepInst_srcs_pos hs).2 s hsm).1
            (src_le_four (by omega) hsm) hw)
        cases i with
        | copy dst s =>
          obtain ⟨w, hw, rfl⟩ := stepInst_copy_inv hs
          simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
          subst v
          exact hsrc s (by simp [instSrcs]) w hw
        | add dst s t =>
          obtain ⟨u, w, hu, hw, rfl⟩ := stepInst_add_inv hs
          simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
          subst v
          rw [lOfPoly_polyAdd]
          exact inSpan_add linXorMod _ (hsrc s (by simp [instSrcs]) u hu)
            (hsrc t (by simp [instSrcs]) w hw)
        | sub dst s t =>
          obtain ⟨u, w, hu, hw, rfl⟩ := stepInst_sub_inv hs
          simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
          subst v
          rw [lOfPoly_polySub]
          exact inSpan_add linXorMod _ (hsrc s (by simp [instSrcs]) u hu)
            (hsrc t (by simp [instSrcs]) w hw)
        | mul dst s t => simp [isMulInst] at hm
  · rw [stepInst_other_eq hs he] at hv
    exact lift_span (hl a v ha h4 hv)

private theorem operand_span (direct : Bool) (ops : List Inst) {m f : Mem} {c cf : Nat}
    (hr : runOps m c ops = some (f, cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (gs : List LinVec)
    (hl : ∀ a v, 1 ≤ a → a ≤ 4 → memGet m a = some v → InSpan linXorMod gs (lOfPoly v)) :
    ∀ v ∈ groupOperands direct m ops, InSpan linXorMod (gs ++ groupArrivals direct m ops) v := by
  induction ops generalizing m f c cf gs with
  | nil => simp [groupOperands]
  | cons i rest ih =>
    simp only [runOps] at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some p =>
      obtain ⟨next, cost⟩ := p
      rw [hs] at hr
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      intro v hv
      simp only [groupOperands, groupArrivals, hs0] at hv ⊢
      rw [← List.append_assoc]
      rcases List.mem_append.mp hv with h | h
      · split at h
        · rename_i hm
          obtain ⟨a, ha, w, hw, rfl⟩ := mem_forms h
          obtain ⟨ha, heligible⟩ := List.mem_filter.mp ha
          apply lift_span
          by_cases he : a ≤ 4
          · exact lift_span (hl a w ((stepInst_srcs_pos hs).2 a ha).1 he hw)
          · have hdirect : direct = true := by simpa [he] using heligible
            rw [arrivals, ite_eq_left hm, ite_eq_left hdirect]
            exact inSpan_mem linXorMod _ (List.mem_append_right _
              (form_mem (List.mem_filter.mpr ⟨ha, by simpa using he⟩) hw))
        · simp at h
      · exact ih hr (stepInst_preserves_validDeg hd hs) _ (local_write hs hd hl) v h

private theorem map_span (π : LinVec → LinVec)
    (hz : π vZero = vZero) (ha : ∀ x y, π (vAdd x y) = vAdd (π x) (π y))
    {gs : List LinVec} {v : LinVec} (h : InSpan linXorMod gs v) :
    InSpan linXorMod (gs.map π) (π v) := by
  obtain ⟨mask, hm, rfl⟩ := h
  refine ⟨mask, by simpa using hm, ?_⟩
  clear hm
  induction gs generalizing mask with
  | nil => exact hz.symm
  | cons g gs ih =>
    simp only [List.map_cons, comb]
    split
    · change vAdd (π g) _ = π (vAdd g _)
      rw [ha, ih]
    · exact ih _

theorem projected_operands (direct : Bool) (ops : List Inst) {m f : Mem} {c cf : Nat}
    (hr : runOps m c ops = some (f, cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (π : LinVec → LinVec)
    (hz : π vZero = vZero) (ha : ∀ x y, π (vAdd x y) = vAdd (π x) (π y))
    (hkill : ∀ g ∈ scratchInitVecs 4 m, π g = vZero) :
    ∀ v ∈ groupOperands direct m ops, InSpan linXorMod ((groupArrivals direct m ops).map π) (π v) := by
  intro v hv
  have h := operand_span direct ops hr hd (scratchInitVecs 4 m)
    (fun _ _ ha h4 hm => inSpan_mem linXorMod _ (mem_scratchInitVecs 4 m ha h4 hm)) v hv
  apply inSpan_mono linXorMod ((scratchInitVecs 4 m ++ groupArrivals direct m ops).map π) _
    (map_span π hz ha h)
  intro g hg
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hg
  rcases List.mem_append.mp hu with hs | hi
  · rw [hkill u hs]
    exact inSpan_zero linXorMod _
  · exact inSpan_mem linXorMod _ (List.mem_map.mpr ⟨u, hi, rfl⟩)

theorem arrival_count_le (direct : Bool) (m : Mem) (ops : List Inst) :
    (groupArrivals direct m ops).length ≤ sumList (slots direct) ops := by
  induction ops generalizing m with
  | nil => simp [groupArrivals, sumList]
  | cons i rest ih =>
    simp only [groupArrivals, sumList_cons]
    cases hs : stepInst m 0 i with
    | none => simp
    | some p =>
      obtain ⟨next, _⟩ := p
      have hstep : (arrivals direct m next i).length ≤ slots direct i := by
        unfold arrivals slots
        split
        · split
          · rw [← filter_gt_len_eq_countGt 4 (instSrcs i)]
            exact myFilterMap_len_le _ _
          · simp
        · split
          · exact myFilterMap_len_le _ _
          · simp
      have hrest := ih next
      simp only [List.length_append]
      omega

/-- Every independent projected direction in the product group needs one
supplying instruction or one direct outside multiplication read. -/
theorem rank_le_slots (direct : Bool) (ops : List Inst) {m f : Mem} {c cf : Nat}
    (hr : runOps m c ops = some (f, cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (π : LinVec → LinVec)
    (hz : π vZero = vZero) (ha : ∀ x y, π (vAdd x y) = vAdd (π x) (π y))
    (hkill : ∀ g ∈ scratchInitVecs 4 m, π g = vZero)
    (basis : List LinVec) (evalBit : Nat → LinVec → Bool)
    (e₀ : ∀ j, evalBit j vZero = false)
    (eadd : ∀ j x y, evalBit j (vAdd x y) = bxor (evalBit j x) (evalBit j y))
    (epiv : ∀ i j, i < basis.length → j < basis.length →
      evalBit j (nthDef vZero basis i) = (i == j))
    (hbasis : ∀ v ∈ basis, InSpan linXorMod ((groupOperands direct m ops).map π) v) :
    basis.length ≤ sumList (slots direct) ops := by
  have h := pivots_le_length linXorMod ((groupArrivals direct m ops).map π) basis
    evalBit e₀ eadd epiv (fun v hv => inSpan_mono linXorMod ((groupOperands direct m ops).map π)
      (fun w hw => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
        exact projected_operands direct ops hr hd π hz ha hkill u hu) (hbasis v hv))
  simp only [List.length_map] at h
  exact Nat.le_trans h (arrival_count_le direct m ops)

end Matmul4x4.Proofs.FourCellArrivalRank
