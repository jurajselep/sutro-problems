
open Matmul4x4.Proofs.CopyCharge

private theorem high_missed_count (S : Nat) (u : Fin 32) (addr : Nat)
    (hS : S < addr) (ops : List Inst) :
    ∀ {m f : Mem} {c cf : Nat} (out : List Nat),
      runOps m c ops = some (f,cf) →
      (∀ a v, memGet m a = some v → ValidDeg v) →
      pureAt u addr m → traceNonMulQZHits addr m ops = 0 →
      (collectEssMulWedgesExact m ops out).countP (hasU u) ≤
        (highMulDirections S m ops).countP (fun x => decide (x = unitVec u)) := by
  induction ops with
  | nil => simp [collectEssMulWedgesExact, highMulDirections]
  | cons inst rest ih =>
    intro m f c cf out hrun hvd hp hzero
    unfold runOps at hrun
    cases hs : stepInst m c inst with
    | none => rw [hs] at hrun; contradiction
    | some mc =>
      rcases mc with ⟨next, cn⟩
      rw [hs] at hrun
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      simp only [traceNonMulQZHits, hs0] at hzero
      have hstep : (if isMulInst inst then 0 else addrQZHits addr m (instSrcs inst)) = 0 := by omega
      have htail : traceNonMulQZHits addr next rest = 0 := by omega
      have hb := ih out hrun (stepInst_preserves_validDeg hvd hs) (pure_step hs hvd hp hstep) htail
      cases inst with
      | copy | add | sub =>
        simpa only [collectEssMulWedgesExact, highMulDirections, hs0, isMulInst,
          Bool.false_eq_true, ite_false, List.nil_append] using hb
      | mul d s t =>
        obtain ⟨v,w,z,hm,hn,_,rfl⟩ := stepInst_mul_inv hs
        simp only [collectEssMulWedgesExact, highMulDirections, isMulInst, ite_true, hs0,
          hm, hn, memGet_memSet_eq, List.countP_append]
        split
        · rw [List.countP_cons]
          split
          · rename_i hu
            change (lOfPoly v u || lOfPoly w u) = true at hu
            have found : unitVec u ∈ highReadDirections S m (instSrcs (.mul d s t)) := by
              rcases Bool.or_eq_true_iff.mp hu with h | h
              · obtain ⟨ha,hq,hl⟩ := hp s v hm h
                simpa only [hl] using mem_highReadDirections (by simp [instSrcs] :
                  s ∈ instSrcs (.mul d s t)) hm (ha.symm ▸ hS) hq
              · obtain ⟨ha,hq,hl⟩ := hp t w hn h
                simpa only [hl] using mem_highReadDirections (by simp [instSrcs] :
                  t ∈ instSrcs (.mul d s t)) hn (ha.symm ▸ hS) hq
            have hcount : 1 ≤ (highReadDirections S m (instSrcs (.mul d s t))).countP
                (fun x => decide (x = unitVec u)) := by
              by_contra h
              have hz : (highReadDirections S m (instSrcs (.mul d s t))).countP
                  (fun x => decide (x = unitVec u)) = 0 := by omega
              exact (List.countP_eq_zero.mp hz _ found) (by simp)
            omega
          · omega
        · omega

/-- An untouched high input occupies at least four source occurrences in the
    high-address multiplication operand log. -/
theorem repeated_high_supply (S : Nat) (p : Program) {f : Mem} {cf : Nat}
    (hin : p.inputs.length = 32) (hpos : ∀ a ∈ p.inputs, a ≥ 1)
    (hnd : NoDup p.inputs)
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (hshort : traceNonMulQZero S (List.zip p.inputs (symbolicInputs 4)) p.ops < 32-S) :
    ∃ e : LinVec, 4 ≤ (highMulDirections S (List.zip p.inputs (symbolicInputs 4)) p.ops).countP
      (fun x => decide (x = e)) := by
  let m := List.zip p.inputs (symbolicInputs 4)
  let high := p.inputs.filter (fun a => decide (S < a))
  have hl : 32-S ≤ high.length := by
    have h := countGt_ge_sub S p.inputs hpos hnd
    rw [hin, ← filter_gt_len_eq_countGt] at h
    exact h
  have hgt : ∀ a ∈ high, S < a := fun a ha => of_decide_eq_true (mem_filter_imp _ ha).2
  have hmiss : ∃ a ∈ high, traceNonMulQZHits a m p.ops = 0 := by
    by_contra h
    have hb := sumList_nonMulHits_le S p.ops (noDup_filter _ hnd) hgt m
    have hsum := sumList_le (fun _ : Nat => 1) (fun a => traceNonMulQZHits a m p.ops) high (by
      intro a ha
      by_contra he
      exact h ⟨a,ha,by omega⟩)
    rw [sumList_const, Nat.one_mul] at hsum
    change sumList (fun a => traceNonMulQZHits a m p.ops) high ≤ traceNonMulQZero S m p.ops at hb
    exact (by omega : False)
  obtain ⟨a,ha,hzero⟩ := hmiss
  obtain ⟨i,hi,he⟩ := exists_nthDef_of_mem 0 p.inputs (mem_filter_imp _ ha).1
  have hi32 : i < 32 := by omega
  let u : Fin 32 := ⟨i,hi32⟩
  have hp := pure_init p.inputs hin u
  change pureAt u (nthDef 0 p.inputs i) m at hp
  rw [he] at hp
  have hvd : ∀ a v, memGet m a = some v → ValidDeg v :=
    fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1
  have hfour := wedges_filter_hasU_ge_4 u (collectEssMulWedgesExact m p.ops p.outputs)
    (ExactProducts.spans_outputs p hr hc)
  rw [← List.countP_eq_length_filter] at hfour
  exact ⟨unitVec u, hfour.trans (high_missed_count S u a (hgt a ha) p.ops p.outputs hr hvd hp hzero)⟩
