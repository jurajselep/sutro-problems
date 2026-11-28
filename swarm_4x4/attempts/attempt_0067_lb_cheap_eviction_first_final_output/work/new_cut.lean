private theorem full_tier_suffix_span (p : Program) {m f : Mem} {c cf : Nat}
    (ops : List Inst) (hr : runOps m c ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (he : exitReadsAbove 4 p = 12)
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hz : traceCount isQNonZero 4 m ops = 0) (qs : List QuadForm)
    (hm : ∀ a v, 1 ≤ a → a ≤ 4 → memGet m a = some v → Mixed qs [] (qOfPoly v)) :
    ∀ a v, memGet f a = some v →
      ((1 ≤ a ∧ a ≤ 4) ∨ a ∈ ops.map instDst) →
      Mixed qs [] (qOfPoly v) ∨ ImDimLe (qOfPoly v) 2 := by
  induction ops generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, _⟩ := hr
    intro a v hv ha
    simp only [List.map_nil, List.not_mem_nil, or_false] at ha
    exact Or.inl (hm a v ha.1 ha.2 hv)
  | cons i tail ih =>
    simp only [runOps] at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some next =>
      obtain ⟨m',c'⟩ := next
      rw [hs] at hr
      obtain ⟨_,hs0⟩ := stepInst_zero_of_some hs
      simp only [traceCount, hs0] at hz
      have hh : readPredCount isQNonZero 4 m (instSrcs i) = 0 := by omega
      have ht : traceCount isQNonZero 4 m' tail = 0 := by omega
      have hdeg := stepInst_preserves_validDeg hd hs
      obtain ⟨hdst,hsrcs⟩ := stepInst_srcs_pos hs
      have hnew : ∀ v, memGet m' (instDst i) = some v →
          Mixed qs [] (qOfPoly v) ∨ ImDimLe (qOfPoly v) 2 := by
        intro v hv
        by_cases hn : isMulInst i = false
        · apply Or.inl
          apply mixed_of_step hs _ hn hv
          intro a w ha hw
          rcases q_of_read ha hw hh with h4 | hzero
          · exact hm a w (hsrcs a ha).1 h4 hw
          · rw [hzero]
            exact mixed_zero _ _
        · apply Or.inr
          cases i with
          | copy | add | sub => exact False.elim (hn rfl)
          | mul d s t =>
            obtain ⟨u,w,x,hu,hw,hx,hmem⟩ := stepInst_mul_inv hs
            rw [hmem] at hv
            simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
            subst v
            rw [(polyMulChecked_props (hd _ _ hu) (hd _ _ hw) hx).2.2.1]
            exact imDimLe_wedge _ _
      have hcheap : ∀ a v, 1 ≤ a → a ≤ 4 → memGet m' a = some v →
          Mixed qs [] (qOfPoly v) := by
        intro a v ha1 ha4 hv
        by_cases ha : a = instDst i
        · subst a
          rcases hnew v hv with hq | hl
          · exact hq
          · exact False.elim (cheap_full_after_import p hr hc he hdeg
              (Nat.eq_zero_of_le_zero (ht ▸ cheapWriteReads_le m' tail)) ha1 ha4
              (by rw [hv]; exact imDimLe_mono (by decide) hl))
        · rw [stepInst_other_eq hs ha] at hv
          exact hm a v ha1 ha4 hv
      intro a v hv ha
      by_cases htail : a ∈ tail.map instDst
      · exact ih hr hdeg ht hcheap a v hv (Or.inr htail)
      · rcases ha with hcheapAddr | hw
        · exact ih hr hdeg ht hcheap a v hv (Or.inl hcheapAddr)
        · have ha : a = instDst i := by
            simpa only [List.map_cons, List.mem_cons, htail, or_false] using hw
          rw [runOps_not_dst_eq tail hr htail, ha] at hv
          exact hnew v hv

/-- After the only expensive quadratic read, every expensive output has
    already received its permanent write. -/
theorem expensive_outputs_resident_after_reader (p : Program)
    {f before : Mem} {cf bc : Nat} {pre tail : List Inst} {reader : Inst}
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (he : exitReadsAbove 4 p = 12)
    (hp : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (before,bc))
    (hr : runOps before bc (reader :: tail) = some (f,cf))
    (hpre : traceCount isQNonZero 4 (List.zip p.inputs (symbolicInputs 4)) pre = 0)
    (hsuffix : traceCount isQNonZero 4 before (reader :: tail) = 1)
    (hread : readPredCount isQNonZero 4 before (instSrcs reader) = 1) :
    ∀ a ∈ p.outputs, 4 < a → a ∉ (reader :: tail).map instDst := by
  obtain ⟨after,ac,hs,hdst,_,_⟩ :=
    unique_quadratic_reader_fills_cheap p hc he hp hr hpre hsuffix hread
  simp only [runOps, hs] at hr
  obtain ⟨_,hs0⟩ := stepInst_zero_of_some hs
  simp only [traceCount, hs0, hread] at hsuffix
  have hz : traceCount isQNonZero 4 after tail = 0 := by omega
  have hvd := stepInst_preserves_validDeg
    (runOps_preserves_validDeg pre hp (fun a v hv => (initMem_validDeg_and_qZero p.inputs a v hv).1)) hs
  let qs := ([1,2,3,4] : List Nat).map (fun a => qOfPoly ((memGet after a).getD []))
  have hin := full_tier_suffix_span p tail hr hc he hvd hz qs (by
    intro a v ha1 ha4 hv
    refine ⟨qOfPoly v, inSpan_mem quadXorMod _ ?_, ?_⟩
    · apply List.mem_map.mpr
      refine ⟨a, ?_, by simp [hv]⟩
      have : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    · have hself : qAdd (qOfPoly v) (qOfPoly v) = qZero := by
        funext j k
        exact bxor_self _
      rw [hself]
      intro j
      exact inSpan_zero linXorMod _)
  obtain ⟨hlen,hpos,_⟩ := noDup_outputs_of_valid hc
  obtain ⟨_,_,hout⟩ := collectOutputs_props p.outputs hc
  intro a ha ha4 hw
  have hw' : a ∈ tail.map instDst := by
    simp only [List.map_cons, List.mem_cons] at hw
    exact hw.resolve_left (by omega)
  obtain ⟨n,hn,hnth⟩ := exists_nthDef_of_mem 0 p.outputs ha
  let idx : Fin 16 := ⟨n, by omega⟩
  let cheap := (finList 16).filter (fun j => decide (nthDef 0 p.outputs j.val ≤ 4))
  let outs := idx :: cheap
  have hidx : idx ∉ cheap := by
    intro hi
    have hsmall := of_decide_eq_true (List.mem_filter.mp hi).2
    change nthDef 0 p.outputs n ≤ 4 at hsmall
    omega
  have hnd : NoDup outs := ⟨hidx, noDup_filter _ (noDup_finList 16)⟩
  have hspan : ∀ j ∈ outs, Mixed qs [] (cOutIdx j) := by
    intro j hj
    have hjlt : j.val < p.outputs.length := by rw [hlen]; exact j.isLt
    have hq := hin _ _ (hout _ hjlt) (by
      rcases List.mem_cons.mp hj with rfl | hm
      · exact Or.inr (by simpa only [idx, hnth] using hw')
      · exact Or.inl ⟨hpos _ (nthDef_mem 0 p.outputs j.val hjlt),
          of_decide_eq_true (List.mem_filter.mp hm).2⟩)
    rw [expected_quad j] at hq
    exact hq.resolve_right (fun h => cOutIdx_not_imDimLe_7 j (imDimLe_mono (by decide) h))
  have hd := loomis_whitney_minDim outs qs [] hnd hspan
  have hsizes : 4 < outs.length := by
    -- The output addresses in the cheap tier are precisely the four non-expensive exits.
    have hlenCheap := cheap_output_indices_length p hlen he
    change 4 < 1 + cheap.length
    change cheap.length = 4 at hlenCheap
    omega
  have hqsize : qs.length = 4 := rfl
  have hbound := minDim_mono (show 1 ≤ outs.length - qs.length by omega)
  rw [List.length_nil] at hd
  change 8 ≤ _ at hbound
  omega
