
private theorem mixed_append {qs : List QuadForm} {gs extra : List LinVec} {q : QuadForm}
    (h : Mixed qs gs q) : Mixed qs (gs ++ extra) q := by
  obtain ⟨r, hr, hs⟩ := h
  exact ⟨r, hr, fun j => inSpan_mono linXorMod gs
    (fun x hx => inSpan_mem linXorMod _ (List.mem_append_left _ hx)) (hs j)⟩

private theorem low_read_generators (S : Nat) (m : Mem) (src : List Nat)
    (high : readPredCount isHighQ S m src = 0) :
    ∃ gs : List LinVec, gs.length ≤ 2 * readPredCount isQNonZero S m src ∧
      ∀ a v, a ∈ src → S < a → memGet m a = some v → ImInSpan gs (qOfPoly v) := by
  induction src with
  | nil => exact ⟨[], by simp [readPredCount, sumList], by simp⟩
  | cons s src ih =>
    have tail : readPredCount isHighQ S m src = 0 := by
      unfold readPredCount at *
      rw [sumList_cons] at high
      omega
    obtain ⟨rest, hlen, hr⟩ := ih tail
    let headCost := readPredCount isQNonZero S m [s]
    have hsum : readPredCount isQNonZero S m (s :: src) =
        headCost + readPredCount isQNonZero S m src := by
      simp [headCost, readPredCount, sumList]
    have head : ∃ first : List LinVec, first.length ≤ 2 * headCost ∧
        ∀ v, S < s → memGet m s = some v → ImInSpan first (qOfPoly v) := by
      by_cases h : ∃ v, S < s ∧ memGet m s = some v ∧ isQNonZero v
      · obtain ⟨v, hs, hm, hq⟩ := h
        have rank : ImDimLe (qOfPoly v) 2 := by
          apply Classical.byContradiction
          intro h
          have hh : isHighQ v := h
          simp only [readPredCount, sumList_cons, hm, b2n_decide_pos (show S < s ∧ isHighQ v from ⟨hs,hh⟩)] at high
          omega
        obtain ⟨basis, hb, span⟩ := rank
        refine ⟨basis, ?_, ?_⟩
        · simpa [headCost, readPredCount, sumList_cons, sumList, hm, hs, hq, b2n] using hb
        · intro w _ hw
          rw [hm, Option.some.injEq] at hw
          exact hw ▸ span
      · refine ⟨[], by simp, ?_⟩
        intro v hs hm j
        have hz : qOfPoly v = qZero := Classical.byContradiction (fun hn => h ⟨v,hs,hm,hn⟩)
        rw [hz]
        exact inSpan_zero linXorMod _
    obtain ⟨first, hf, hfirst⟩ := head
    refine ⟨first ++ rest, ?_, ?_⟩
    · rw [List.length_append, hsum]
      omega
    · intro a v ha hb hm j
      rcases List.mem_cons.mp ha with rfl | ht
      · exact inSpan_mono linXorMod first
          (fun x hx => inSpan_mem linXorMod _ (List.mem_append_left _ hx)) (hfirst v hb hm j)
      · exact inSpan_mono linXorMod rest
          (fun x hx => inSpan_mem linXorMod _ (List.mem_append_right _ hx)) (hr a v ht hb hm j)

private theorem cheap_mixed_low_imports (S : Nat) (ops : List Inst) {m f : Mem} {c cf : Nat}
    (hr : runOps m c ops = some (f,cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (high : traceCount isHighQ S m ops = 0)
    {qs : List QuadForm} {gs : List LinVec} {dim : Nat} (hmin : 2 ≤ dim)
    (hq : qs.length ≤ S - 1) (hg : gs.length ≤ dim)
    (hm : ∀ a v, 1 ≤ a → a ≤ S → memGet m a = some v → Mixed qs gs (qOfPoly v)) :
    ∃ qs' gs', qs'.length ≤ S - 1 ∧
      gs'.length ≤ dim + 2 * traceCount isQNonZero S m ops ∧
      ∀ a v, 1 ≤ a → a ≤ S → memGet f a = some v → Mixed qs' gs' (qOfPoly v) := by
  induction ops generalizing m c qs gs dim with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    exact ⟨qs, gs, hq, by simpa [traceCount] using hg, hr.1 ▸ hm⟩
  | cons i ops ih =>
    unfold runOps at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some z =>
      obtain ⟨m', c'⟩ := z
      rw [hs] at hr
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      have hd' := stepInst_preserves_validDeg hd hs
      simp only [traceCount, hs0] at high ⊢
      have htail : traceCount isHighQ S m' ops = 0 := by omega
      by_cases hchange : isMulInst i = true ∧ instDst i ≤ S
      · cases i with
        | copy | add | sub => simp [isMulInst] at hchange
        | mul d s t =>
          obtain ⟨u,v,w,hu,hv,hw,rfl⟩ := stepInst_mul_inv hs
          have hp := (stepInst_srcs_pos hs).1
          have hd1 : 1 ≤ d := hp
          have hd4 : d ≤ S := hchange.2
          obtain ⟨_,_,hquad,_⟩ := polyMulChecked_props (hd _ _ hu) (hd _ _ hv) hw
          let slots := (List.range S).map (· + 1)
          have hmem (a : Nat) (ha : 1 ≤ a) (haS : a ≤ S) : a ∈ slots :=
            List.mem_map.mpr ⟨a-1,List.mem_range.mpr (by omega),by omega⟩
          let qs' := (slots.erase d).map (fun a => qOfPoly ((memGet m a).getD []))
          have hlen : qs'.length ≤ S - 1 := by
            simp [qs', slots, List.length_erase_of_mem (hmem d hd1 hd4)]
          obtain ⟨qf,gf,hqf,hgf,hspan⟩ := ih hr hd' htail (qs := qs') (gs := [lOfPoly u,lOfPoly v])
            hmin hlen (by simpa using hmin) (by
              intro a x ha1 ha4 hx
              by_cases he : a = d
              · subst a
                rw [memGet_memSet_eq] at hx
                cases Option.some.inj hx
                refine ⟨qZero, inSpan_zero quadXorMod _, ?_⟩
                rw [qadd_zero, hquad]
                intro j
                rw [iota_wedge]
                exact inSpan_add linXorMod _ (inSpan_vScale _ _ (inSpan_mem linXorMod _ (by simp)))
                  (inSpan_vScale _ _ (inSpan_mem linXorMod _ (by simp)))
              · rw [memGet_memSet_ne _ _ he] at hx
                refine ⟨qOfPoly x, inSpan_mem quadXorMod _ ?_, ?_⟩
                · apply List.mem_map.mpr
                  exact ⟨a, (List.mem_erase_of_ne he).mpr (hmem a ha1 ha4), by simp [hx]⟩
                · change ImInSpan _ (quadXorMod.add (qOfPoly x) (qOfPoly x))
                  rw [quadXorMod.add_self (qOfPoly x)]
                  intro j
                  exact inSpan_zero linXorMod _)
          exact ⟨qf,gf,hqf,by omega,hspan⟩
      · let count := readPredCount isQNonZero S m (instSrcs i)
        obtain ⟨extra, hExtra, hspanExtra⟩ := low_read_generators S m (instSrcs i) (by omega)
        have extend : ∀ a v, 1 ≤ a → a ≤ S → memGet m' a = some v → Mixed qs (gs ++ extra) (qOfPoly v) := by
          intro a v ha1 ha4 hv
          by_cases he : a = instDst i
          · subst a
            have hn : isMulInst i = false := by
              cases hh : isMulInst i
              · rfl
              · exact False.elim (hchange ⟨hh,ha4⟩)
            apply mixed_of_step hs _ hn hv
            intro s w hmem hw
            by_cases hS : s ≤ S
            · exact mixed_append (hm s w ((stepInst_srcs_pos hs).2 s hmem).1 hS hw)
            · refine ⟨qZero, inSpan_zero quadXorMod _, ?_⟩
              rw [qadd_zero]
              intro j
              exact inSpan_mono linXorMod extra
                (fun x hx => inSpan_mem linXorMod _ (List.mem_append_right _ hx))
                (hspanExtra s w hmem (by omega) hw j)
          · rw [stepInst_other_eq hs he] at hv
            exact mixed_append (hm a v ha1 ha4 hv)
        have hlen : (gs ++ extra).length ≤ dim + 2 * count := by
          rw [List.length_append]
          change extra.length ≤ 2 * count at hExtra
          omega
        obtain ⟨qf,gf,hqf,hgf,hspan⟩ := ih hr hd' htail (by omega) hq hlen extend
        dsimp only [count] at hgf
        exact ⟨qf,gf,hqf,by omega,hspan⟩

/-- With a full output tier, at most two slow quadratic source occurrences
    cannot all have alternating rank at most two. -/
theorem full_tier_has_high_read (S : Nat) (hS : 1 ≤ S ∧ S ≤ 16) (p : Program)
    (hv : ValidMatmul4x4 p) (he : exitReadsAbove S p = 16 - S)
    (hq : traceCount isQNonZero S (List.zip p.inputs (symbolicInputs 4)) p.ops ≤ 2) :
    1 ≤ traceCount isHighQ S (List.zip p.inputs (symbolicInputs 4)) p.ops := by
  apply Classical.byContradiction
  intro h
  have high : traceCount isHighQ S (List.zip p.inputs (symbolicInputs 4)) p.ops = 0 := by omega
  obtain ⟨_,_,_,f,cf,hr,hc⟩ := unpack_valid p hv
  obtain ⟨hlen,hpos,_⟩ := noDup_outputs_of_valid hc
  let outs := (finList 16).filter (fun idx => decide (nthDef 0 p.outputs idx.val ≤ S))
  have hlenOut : outs.length = S := cheap_output_indices_length_at S hS.2 p hlen he
  obtain ⟨qs,gs,hq',hg,hm⟩ := cheap_mixed_low_imports S p.ops hr
    (fun a v hv => (initMem_validDeg_and_qZero p.inputs a v hv).1) high
    (qs := []) (gs := []) (dim := 2) (by decide) (by simp) (by simp)
    (fun a v _ _ hv => by
      rw [(initMem_validDeg_and_qZero p.inputs a v hv).2]
      exact mixed_zero _ _)
  obtain ⟨_,_,hout⟩ := collectOutputs_props p.outputs hc
  have hspan : ∀ idx ∈ outs, Mixed qs gs (cOutIdx idx) := by
    intro idx hi
    have hidx : idx.val < p.outputs.length := by rw [hlen]; exact idx.isLt
    rw [← expected_quad idx]
    exact hm _ _ (hpos _ (nthDef_mem 0 p.outputs idx.val hidx))
      (of_decide_eq_true (List.mem_filter.mp hi).2) (hout _ hidx)
  have hLW := loomis_whitney_minDim outs qs gs (noDup_filter _ (noDup_finList 16)) hspan
  rw [hlenOut] at hLW
  have hd := minDim_mono (show 1 ≤ S - qs.length by omega)
  change 8 ≤ _ at hd
  omega

