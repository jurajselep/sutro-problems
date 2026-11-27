import Matmul4x4.Proofs.FourUse

namespace Matmul4x4.Proofs.OperandQuotient

open Matmul4x4.Spec
open Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse

/-- Only outside reads that feed a four-cell write or a product can add
directions to the group. Outside-to-outside linear writes pay at their later use. -/
def imports (m : Mem) (i : Inst) : List LinVec :=
  if instDst i ≤ 4 ∨ isMulInst i = true then
    myFilterMap (fun s => (memGet m s).map lOfPoly) ((instSrcs i).filter (4 < ·))
  else []

def groupImports : Mem → List Inst → List LinVec
  | _, [] => []
  | m, i :: rest =>
    match stepInst m 0 i with
    | none => []
    | some (next, _) => imports m i ++ groupImports next rest

private def sourceForms (m : Mem) (i : Inst) : List LinVec :=
  myFilterMap (fun s => (memGet m s).map lOfPoly) (instSrcs i)

/-- All multiplication operands, including direct reads that bypass the four cells. -/
def groupOperands : Mem → List Inst → List LinVec
  | _, [] => []
  | m, i :: rest =>
    match stepInst m 0 i with
    | none => []
    | some (next, _) =>
      (if isMulInst i = true then sourceForms m i else []) ++ groupOperands next rest

private theorem filterMap_mem_source {α β : Type} (f : α → Option β)
    {xs : List α} {y : β} (hy : y ∈ myFilterMap f xs) :
    ∃ x ∈ xs, f x = some y := by
  induction xs with
  | nil => simp [myFilterMap] at hy
  | cons x xs ih =>
    cases hx : f x with
    | none =>
      simp only [myFilterMap, hx] at hy
      obtain ⟨z, hz, he⟩ := ih hy
      exact ⟨z, List.Mem.tail _ hz, he⟩
    | some z =>
      simp only [myFilterMap, hx] at hy
      rcases List.mem_cons.mp hy with rfl | ht
      · exact ⟨x, List.Mem.head _, hx⟩
      · obtain ⟨u, hu, he⟩ := ih ht
        exact ⟨u, List.Mem.tail _ hu, he⟩

private theorem sources_span {m : Mem} {i : Inst} {gs : List LinVec}
    (hi : instDst i ≤ 4 ∨ isMulInst i = true)
    (hl : ∀ a v, 1 ≤ a → a ≤ 4 → memGet m a = some v → InSpan linXorMod gs (lOfPoly v))
    (hp : ∀ a ∈ instSrcs i, 1 ≤ a)
    {s : Nat} {v : Poly} (hs : s ∈ instSrcs i) (hv : memGet m s = some v) :
    InSpan linXorMod (gs ++ imports m i) (lOfPoly v) := by
  by_cases hc : s ≤ 4
  · exact inSpan_mono linXorMod gs
      (fun _ h => inSpan_mem linXorMod _ (List.mem_append_left _ h))
      (hl s v (hp s hs) hc hv)
  · apply inSpan_mem linXorMod
    apply List.mem_append_right
    rw [imports, ite_eq_left hi]
    exact mem_myFilterMap_of _ (List.mem_filter.mpr ⟨hs, by simpa using hc⟩)
      (by rw [hv]; rfl)

private theorem group_span (ops : List Inst) {m f : Mem} {c cf : Nat}
    (hr : runOps m c ops = some (f, cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (gs : List LinVec)
    (hl : ∀ a v, 1 ≤ a → a ≤ 4 → memGet m a = some v → InSpan linXorMod gs (lOfPoly v)) :
    ∀ v ∈ groupOperands m ops, InSpan linXorMod (gs ++ groupImports m ops) v := by
  induction ops generalizing m f c cf gs with
  | nil => simp [groupOperands]
  | cons i rest ih =>
    simp only [runOps] at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some mc =>
      obtain ⟨next, cost⟩ := mc
      rw [hs] at hr
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      have hpos := (stepInst_srcs_pos hs).2
      have hsource (hi : instDst i ≤ 4 ∨ isMulInst i = true)
          (s : Nat) (hsm : s ∈ instSrcs i) (v : Poly) (hv : memGet m s = some v) :=
        sources_span hi hl (fun a ha => (hpos a ha).1) hsm hv
      have hnext : ∀ a v, 1 ≤ a → a ≤ 4 → memGet next a = some v →
          InSpan linXorMod (gs ++ imports m i) (lOfPoly v) := by
        intro a v ha h4 hv
        by_cases he : a = instDst i
        · subst a
          have hh := hsource (Or.inl h4)
          cases i with
          | copy dst s =>
            obtain ⟨w, hw, rfl⟩ := stepInst_copy_inv hs
            simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
            subst v
            exact hh s (by simp [instSrcs]) w hw
          | add dst s t =>
            obtain ⟨u, w, hu, hw, rfl⟩ := stepInst_add_inv hs
            simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
            subst v
            rw [lOfPoly_polyAdd]
            exact inSpan_add linXorMod _ (hh s (by simp [instSrcs]) u hu)
              (hh t (by simp [instSrcs]) w hw)
          | sub dst s t =>
            obtain ⟨u, w, hu, hw, rfl⟩ := stepInst_sub_inv hs
            simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
            subst v
            rw [lOfPoly_polySub]
            exact inSpan_add linXorMod _ (hh s (by simp [instSrcs]) u hu)
              (hh t (by simp [instSrcs]) w hw)
          | mul dst s t =>
            obtain ⟨u, w, p, hu, hw, hp, rfl⟩ := stepInst_mul_inv hs
            simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
            subst v
            rw [(polyMulChecked_props (hd s u hu) (hd t w hw) hp).2.1]
            exact inSpan_zero linXorMod _
        · rw [stepInst_other_eq hs he] at hv
          exact inSpan_mono linXorMod gs
            (fun _ h => inSpan_mem linXorMod _ (List.mem_append_left _ h))
            (hl a v ha h4 hv)
      intro v hv
      simp only [groupOperands, groupImports, hs0] at hv ⊢
      rw [← List.append_assoc]
      rcases List.mem_append.mp hv with h | h
      · split at h
        · rename_i hm
          obtain ⟨s, hsm, hform⟩ := filterMap_mem_source _ h
          cases hsget : memGet m s with
          | none => simp [hsget] at hform
          | some w =>
            simp only [hsget, Option.map_some, Option.some.injEq] at hform
            subst v
            exact inSpan_mono linXorMod (gs ++ imports m i)
              (fun _ h => inSpan_mem linXorMod _ (List.mem_append_left _ h))
              (hsource (Or.inr hm) s hsm w hsget)
        · simp at h
      · exact ih hr (stepInst_preserves_validDeg hd hs) _ hnext v h

private theorem project_span (π : LinVec → LinVec)
    (hz : π vZero = vZero) (ha : ∀ x y, π (vAdd x y) = vAdd (π x) (π y))
    {gs : List LinVec} {v : LinVec} (h : InSpan linXorMod gs v) :
    InSpan linXorMod (gs.map π) (π v) := by
  obtain ⟨mask, hmask, rfl⟩ := h
  refine ⟨mask, by simpa using hmask, ?_⟩
  clear hmask
  induction gs generalizing mask with
  | nil => exact hz.symm
  | cons g gs ih =>
    simp only [List.map_cons, comb]
    split
    · change vAdd (π g) _ = π (vAdd g _)
      rw [ha, ih]
    · exact ih _

/-- Quotient by the resident linear directions at the cut. Any linear
representative of this quotient that kills the residents suffices. -/
theorem projected_operands (ops : List Inst) {m f : Mem} {c cf : Nat}
    (hr : runOps m c ops = some (f, cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (π : LinVec → LinVec)
    (hz : π vZero = vZero) (ha : ∀ x y, π (vAdd x y) = vAdd (π x) (π y))
    (hkill : ∀ g ∈ scratchInitVecs 4 m, π g = vZero) :
    ∀ v ∈ groupOperands m ops, InSpan linXorMod ((groupImports m ops).map π) (π v) := by
  intro v hv
  have h := group_span ops hr hd (scratchInitVecs 4 m)
    (fun _ _ ha h4 hm => inSpan_mem linXorMod _ (mem_scratchInitVecs 4 m ha h4 hm)) v hv
  apply inSpan_mono linXorMod ((scratchInitVecs 4 m ++ groupImports m ops).map π) _
    (project_span π hz ha h)
  intro g hg
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hg
  rcases List.mem_append.mp hu with hr | hi
  · rw [hkill u hr]
    exact inSpan_zero linXorMod _
  · exact inSpan_mem linXorMod _ (List.mem_map.mpr ⟨u, hi, rfl⟩)

/-- Every charged generator comes from a separate outside read occurrence. -/
theorem groupImports_length_le (m : Mem) (ops : List Inst) :
    (groupImports m ops).length ≤ sumList (fun i => countGt 4 (instSrcs i)) ops := by
  induction ops generalizing m with
  | nil => simp [groupImports, sumList]
  | cons i rest ih =>
    simp only [groupImports, sumList_cons]
    cases hs : stepInst m 0 i with
    | none => simp
    | some mc =>
      obtain ⟨next, _⟩ := mc
      simp only [List.length_append]
      have hstep : (imports m i).length ≤ countGt 4 (instSrcs i) := by
        unfold imports
        split
        · rw [← filter_gt_len_eq_countGt 4 (instSrcs i)]
          exact myFilterMap_len_le _ _
        · simp
      have hrest := ih next
      omega

/-- A family with diagonal evaluations in the quotient requires at least
its length in outside reads that feed products or the four cells. -/
theorem quotient_rank_le_imports (ops : List Inst) {m f : Mem} {c cf : Nat}
    (hr : runOps m c ops = some (f, cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (π : LinVec → LinVec)
    (hz : π vZero = vZero) (ha : ∀ x y, π (vAdd x y) = vAdd (π x) (π y))
    (hkill : ∀ g ∈ scratchInitVecs 4 m, π g = vZero)
    (basis : List LinVec)
    (evalBit : Nat → LinVec → Bool)
    (e₀ : ∀ j, evalBit j vZero = false)
    (eadd : ∀ j x y, evalBit j (vAdd x y) = bxor (evalBit j x) (evalBit j y))
    (epiv : ∀ i j, i < basis.length → j < basis.length →
      evalBit j (nthDef vZero basis i) = (i == j))
    (hbasis : ∀ v ∈ basis, InSpan linXorMod ((groupOperands m ops).map π) v) :
    basis.length ≤ (groupImports m ops).length := by
  have h := pivots_le_length linXorMod ((groupImports m ops).map π) basis
    evalBit e₀ eadd epiv (fun v hv => inSpan_mono linXorMod ((groupOperands m ops).map π)
      (fun w hw => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
        exact projected_operands ops hr hd π hz ha hkill u hu) (hbasis v hv))
  simpa using h

end Matmul4x4.Proofs.OperandQuotient
