import Matmul4x4.Proofs.LoomisWhitney

namespace Matmul4x4.Proofs.FirstSpill

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Matmul4x4.Proofs.LoomisWhitney Classical
set_option maxHeartbeats 2000000

private theorem qadd_zero (q : QuadForm) : qAdd q qZero = q := by
  funext i j
  exact bxor_false (q i j)

private def Mixed (qs : List QuadForm) (gs : List LinVec) (q : QuadForm) :=
  ∃ r, InSpan quadXorMod qs r ∧ ImInSpan gs (qAdd q r)

private theorem mixed_zero (qs : List QuadForm) (gs : List LinVec) : Mixed qs gs qZero := by
  refine ⟨qZero, inSpan_zero quadXorMod _, ?_⟩
  rw [qadd_zero]
  intro i
  exact inSpan_zero linXorMod _

private theorem mixed_add {qs : List QuadForm} {gs : List LinVec} {u v : QuadForm}
    (hu : Mixed qs gs u) (hv : Mixed qs gs v) : Mixed qs gs (qAdd u v) := by
  obtain ⟨r, hr, hur⟩ := hu
  obtain ⟨s, hs, hvs⟩ := hv
  refine ⟨qAdd r s, inSpan_add quadXorMod _ hr hs, ?_⟩
  have he : qAdd (qAdd u v) (qAdd r s) = qAdd (qAdd u r) (qAdd v s) := by
    funext i j
    simp only [qAdd]
    cases u i j <;> cases v i j <;> cases r i j <;> cases s i j <;> rfl
  rw [he]
  exact imInSpan_qAdd hur hvs

private theorem q_of_read {S : Nat} {m : Mem} {ss : List Nat} {a : Nat} {v : Poly}
    (ha : a ∈ ss) (hv : memGet m a = some v)
    (h : readPredCount isQNonZero S m ss = 0) : a ≤ S ∨ qOfPoly v = qZero := by
  induction ss with
  | nil => simp at ha
  | cons s ss ih =>
    simp only [readPredCount, sumList_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · by_cases ha : S < a
      · right
        apply Classical.byContradiction
        intro hn
        simp [hv, ha, show isQNonZero v from hn, b2n] at h
      · exact Or.inl (by omega)
    · exact ih ha (by unfold readPredCount; omega)

private theorem mixed_extend {qs : List QuadForm} {gs extra : List LinVec} {q : QuadForm}
    (h : Mixed qs gs q) : Mixed qs (gs ++ extra) q := by
  obtain ⟨r, hr, him⟩ := h
  exact ⟨r, hr, imInSpan_mono (fun g hg => List.mem_append_left _ hg) him⟩

/-- Collect the linear forms read from outside the scratchpad. Within it,
    every quadratic form stays in the span of the initial quadratic seeds
    and wedges of the collected linear forms. -/
private theorem run_mixed (S : Nat) (ops : List Inst) {m f : Mem} {c cf : Nat}
    (hr : runOps m c ops = some (f,cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hz : traceCount isQNonZero S m ops = 0)
    (qs : List QuadForm) (gs : List LinVec)
    (hm : ∀ a v, 1 ≤ a → a ≤ S → memGet m a = some v →
      InSpan linXorMod gs (lOfPoly v) ∧ Mixed qs gs (qOfPoly v)) :
    ∃ gs', gs'.length ≤ gs.length + sumList (fun i => countGt S (instSrcs i)) ops ∧
      ∀ a v, 1 ≤ a → a ≤ S → memGet f a = some v → Mixed qs gs' (qOfPoly v) := by
  induction ops generalizing m c gs with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨gs, by simp [sumList], fun a v ha hS hv => (hm a v ha hS hv).2⟩
  | cons i tail ih =>
    unfold runOps at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some next =>
      obtain ⟨m', c'⟩ := next
      rw [hs] at hr
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      simp only [traceCount, hs0] at hz
      have hhead : readPredCount isQNonZero S m (instSrcs i) = 0 := by omega
      let extra := ((instSrcs i).filter (fun a => decide (a > S))).map
        (fun a => lOfPoly ((memGet m a).getD []))
      have he : extra.length = countGt S (instSrcs i) := by
        simp only [extra, List.length_map]
        exact filter_gt_len_eq_countGt S _
      let gg := gs ++ extra
      have hsrc : ∀ a v, a ∈ instSrcs i → memGet m a = some v →
          InSpan linXorMod gg (lOfPoly v) ∧ Mixed qs gg (qOfPoly v) := by
        intro a v ha hv
        by_cases hb : a ≤ S
        · obtain ⟨hl,hq⟩ := hm a v ((stepInst_srcs_pos hs).2 a ha).1 hb hv
          exact ⟨inSpan_mono linXorMod _ (fun g hg => inSpan_mem linXorMod gg (List.mem_append_left _ hg)) hl,
            mixed_extend hq⟩
        · have hq := (q_of_read ha hv hhead).resolve_left hb
          refine ⟨inSpan_mem linXorMod gg (List.mem_append_right _ ?_), hq ▸ mixed_zero qs gg⟩
          exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, decide_eq_true (by omega)⟩, by simp [hv]⟩
      have hdst : ∀ v, memGet m' (instDst i) = some v →
          InSpan linXorMod gg (lOfPoly v) ∧ Mixed qs gg (qOfPoly v) := by
        cases i with
        | copy d s =>
          obtain ⟨w,hw,rfl⟩ := stepInst_copy_inv hs
          intro v hv
          simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
          subst v
          exact hsrc s w (by simp [instSrcs]) hw
        | add d s t | sub d s t =>
          obtain ⟨u,w,hu,hw,rfl⟩ := by
            first | exact stepInst_add_inv hs | exact stepInst_sub_inv hs
          intro v hv
          simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
          subst v
          have h1 := hsrc s u (by simp [instSrcs]) hu
          have h2 := hsrc t w (by simp [instSrcs]) hw
          first
          | rw [lOfPoly_polyAdd, qOfPoly_polyAdd]
          | rw [lOfPoly_polySub, qOfPoly_polySub]
          exact ⟨inSpan_add linXorMod gg h1.1 h2.1, mixed_add h1.2 h2.2⟩
        | mul d s t =>
          obtain ⟨u,w,z,hu,hw,hprod,rfl⟩ := stepInst_mul_inv hs
          intro v hv
          simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
          subst v
          obtain ⟨_,hl,hq,_⟩ := polyMulChecked_props (hd s u hu) (hd t w hw) hprod
          refine ⟨hl ▸ inSpan_zero linXorMod gg, qZero, inSpan_zero quadXorMod qs, ?_⟩
          intro j
          rw [qadd_zero, hq, iota_wedge]
          exact inSpan_add linXorMod gg
            (inSpan_vScale gg _ (hsrc t w (by simp [instSrcs]) hw).1)
            (inSpan_vScale gg _ (hsrc s u (by simp [instSrcs]) hu).1)
      have hnext : ∀ a v, 1 ≤ a → a ≤ S → memGet m' a = some v →
          InSpan linXorMod gg (lOfPoly v) ∧ Mixed qs gg (qOfPoly v) := by
        intro a v ha hb hv
        by_cases h : a = instDst i
        · subst a
          exact hdst v hv
        · obtain ⟨hl,hq⟩ := hm a v ha hb (by rwa [stepInst_other_eq hs h] at hv)
          exact ⟨inSpan_mono linXorMod _ (fun g hg => inSpan_mem linXorMod gg (List.mem_append_left _ hg)) hl,
            mixed_extend hq⟩
      obtain ⟨out,hlen,hout⟩ := ih hr (stepInst_preserves_validDeg hd hs) (by omega) gg hnext
      refine ⟨out, ?_, hout⟩
      simp only [gg, List.length_append, he] at hlen
      rw [sumList_cons]
      omega

private theorem expected_quad (idx : Fin 16) :
    qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val) = cOutIdx idx := by
  have hi : idx.val = 4 * (idx.val / 4) + idx.val % 4 := by omega
  conv => lhs; rw [hi]
  exact qOfPoly_expected ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩

private theorem finish (S : Nat) (ops : List Inst) {m f : Mem} {c cf : Nat}
    (hr : runOps m c ops = some (f,cf)) (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hz : traceCount isQNonZero S m ops = 0)
    (p : Program) (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (he : exitReadsAbove S p = 0)
    (qs : List QuadForm) (gs : List LinVec) (hq : qs.length ≤ 1)
    (hm : ∀ a v, 1 ≤ a → a ≤ S → memGet m a = some v →
      InSpan linXorMod gs (lOfPoly v) ∧ Mixed qs gs (qOfPoly v)) :
    32 ≤ gs.length + sumList (fun i => countGt S (instSrcs i)) ops := by
  -- Even with one independent quadratic seed, the sixteen outputs require
  -- a span of at least thirty-two linear directions.
  obtain ⟨gs', hlen, hfinal⟩ := run_mixed S ops hr hd hz qs gs hm
  obtain ⟨houtlen, hpos, hf⟩ := collectOutputs_props p.outputs hc
  rw [expectedMatmulOutputs4_len] at houtlen
  have hspan : ∀ i ∈ finList 16, Mixed qs gs' (cOutIdx i) := by
    intro i _
    have hi : i.val < p.outputs.length := by omega
    have ha := nthDef_mem 0 p.outputs i.val hi
    have hle : nthDef 0 p.outputs i.val ≤ S := by
      have hfilter := filter_gt_len_eq_countGt S p.outputs
      have hempty : (p.outputs.filter (fun a => decide (a > S))).length = 0 := by
        unfold exitReadsAbove at he
        omega
      apply Classical.byContradiction
      intro hn
      have hh := List.mem_filter.mpr ⟨ha, decide_eq_true (show nthDef 0 p.outputs i.val > S by omega)⟩
      exact List.ne_nil_of_mem hh (List.length_eq_zero_iff.mp hempty)
    rw [← expected_quad]
    exact hfinal _ _ (hpos _ ha) hle (hf _ hi)
  have hdim := loomis_whitney_minDim (finList 16) qs gs' (noDup_finList 16) hspan
  rw [length_finList] at hdim
  have hcq : qs.length = 0 ∨ qs.length = 1 := by omega
  rcases hcq with h | h <;> rw [h] at hdim <;>
    (change 32 ≤ gs'.length at hdim; omega)

/-- Stop at the first outside read or the first nonzero quadratic write
    into the scratchpad. An outside read reduces the remaining budget. A
    quadratic write consumes a slot and contributes one quadratic seed. -/
private theorem scan (S : Nat) (hs32 : S < 32) (ops : List Inst) {m f : Mem} {c cf : Nat}
    (hr : runOps m c ops = some (f,cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hz : traceCount isQNonZero S m ops = 0)
    (hpure : ∀ a v, 1 ≤ a → a ≤ S → memGet m a = some v → qOfPoly v = qZero)
    (p : Program) (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (he : exitReadsAbove S p = 0) :
    33 ≤ S + sumList (fun i => countGt S (instSrcs i)) ops := by
  let slots := (List.range S).map (· + 1)
  have hslots : ∀ a, 1 ≤ a → a ≤ S → a ∈ slots := by
    intro a ha hb
    exact List.mem_map.mpr ⟨a-1,List.mem_range.mpr (by omega),by omega⟩
  have hslotsLen : slots.length = S := by simp [slots]
  induction ops generalizing m c with
  | nil =>
    have hh := finish S [] hr hd hz p hc he [] (slots.map fun a => lOfPoly ((memGet m a).getD []))
      (by simp) (by
        intro a v ha hb hv
        refine ⟨inSpan_mem linXorMod _ (List.mem_map.mpr ⟨a,hslots a ha hb,by simp [hv]⟩), ?_⟩
        rw [hpure a v ha hb hv]
        exact mixed_zero _ _)
    simp only [List.length_map, hslotsLen, sumList] at hh
    omega
  | cons i tail ih =>
    unfold runOps at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some next =>
      obtain ⟨m', c'⟩ := next
      rw [hs] at hr
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      simp only [traceCount, hs0] at hz
      have hhead : readPredCount isQNonZero S m (instSrcs i) = 0 := by omega
      have htail : traceCount isQNonZero S m' tail = 0 := by omega
      have hd' := stepInst_preserves_validDeg hd hs
      have hnew : ∀ v, memGet m' (instDst i) = some v → qOfPoly v ≠ qZero → lOfPoly v = vZero := by
        have hsrc : ∀ a v, a ∈ instSrcs i → memGet m a = some v → qOfPoly v = qZero := by
          intro a v ha hv
          rcases q_of_read ha hv hhead with hb | hq
          · exact hpure a v ((stepInst_srcs_pos hs).2 a ha).1 hb hv
          · exact hq
        cases i with
        | copy d s =>
          obtain ⟨w,hw,rfl⟩ := stepInst_copy_inv hs
          intro v hv hn
          simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
          subst v
          exact False.elim (hn (hsrc s w (by simp [instSrcs]) hw))
        | add d s t | sub d s t =>
          obtain ⟨u,w,hu,hw,rfl⟩ := by
            first | exact stepInst_add_inv hs | exact stepInst_sub_inv hs
          intro v hv hn
          simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
          subst v
          exact False.elim (hn (by
            first | rw [qOfPoly_polyAdd] | rw [qOfPoly_polySub]
            rw [hsrc s u (by simp [instSrcs]) hu, hsrc t w (by simp [instSrcs]) hw, qadd_zero]))
        | mul d s t =>
          obtain ⟨u,w,z,hu,hw,hprod,rfl⟩ := stepInst_mul_inv hs
          intro v hv _
          simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
          subst v
          exact (polyMulChecked_props (hd s u hu) (hd t w hw) hprod).2.1
      rw [sumList_cons]
      by_cases hl : ∃ v, 1 ≤ instDst i ∧ instDst i ≤ S ∧ memGet m' (instDst i) = some v ∧ qOfPoly v ≠ qZero
      · obtain ⟨v,hlo,hhi,hv,hq⟩ := hl
        let gs := (slots.erase (instDst i)).map fun a => lOfPoly ((memGet m' a).getD [])
        have hlen : gs.length = S-1 := by
          simp only [gs, List.length_map, List.length_erase_of_mem (hslots _ hlo hhi), hslotsLen]
        have hh := finish S tail hr hd' htail p hc he [qOfPoly v] gs (by simp) (by
          intro a w ha hb hw
          by_cases hx : a = instDst i
          · subst a
            have heq : w = v := Option.some.inj (hw.symm.trans hv)
            subst w
            refine ⟨hnew v hv hq ▸ inSpan_zero linXorMod gs, qOfPoly v, ?_, ?_⟩
            · exact inSpan_mem quadXorMod _ (by simp)
            · have hz' : qAdd (qOfPoly v) (qOfPoly v) = qZero := by
                funext j k; exact bxor_self _
              rw [hz']
              intro j
              exact inSpan_zero linXorMod gs
          · refine ⟨inSpan_mem linXorMod gs (List.mem_map.mpr ⟨a, (List.mem_erase_of_ne hx).mpr (hslots a ha hb), by simp [hw]⟩), ?_⟩
            rw [hpure a w ha hb (by rwa [stepInst_other_eq hs hx] at hw)]
            exact mixed_zero _ _)
        omega
      · have hp' : ∀ a v, 1 ≤ a → a ≤ S → memGet m' a = some v → qOfPoly v = qZero := by
          intro a v ha hb hv
          by_cases h : a = instDst i
          · subst a
            exact Classical.byContradiction (fun hn => hl ⟨v,ha,hb,hv,hn⟩)
          · exact hpure a v ha hb (by rwa [stepInst_other_eq hs h] at hv)
        by_cases hpaid : countGt S (instSrcs i) = 0
        · have hh := ih hr hd' htail hp'
          omega
        · have hh := finish S tail hr hd' htail p hc he [] (slots.map fun a => lOfPoly ((memGet m' a).getD []))
            (by simp) (by
              intro a v ha hb hv
              refine ⟨inSpan_mem linXorMod _ (List.mem_map.mpr ⟨a,hslots a ha hb,by simp [hv]⟩), ?_⟩
              rw [hp' a v ha hb hv]
              exact mixed_zero _ _)
          simp only [List.length_map, hslotsLen] at hh
          omega

/-- Above any scratchpad smaller than the input, a spill or an extra read
    is necessary before the execution can make room for its first product. -/
theorem tier25_ge_eight (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    8 ≤ opsReadsAbove 25 p + exitReadsAbove 25 p := by
  have hqz := traceQZeroAbove_ge_sub 25 p hr hc
  have hsplit := opsReadsAbove_eq_two_split 25 p.ops hr
  unfold opsReadsAbove
  apply Classical.byContradiction
  intro hn
  have hz : traceCount isQNonZero 25 (List.zip p.inputs (symbolicInputs 4)) p.ops = 0 := by omega
  have he : exitReadsAbove 25 p = 0 := by omega
  have hs := scan 25 (by decide) p.ops hr
    (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1) hz
    (fun a v _ _ h => (initMem_validDeg_and_qZero p.inputs a v h).2) p hc he
  omega

end Matmul4x4.Proofs.FirstSpill
