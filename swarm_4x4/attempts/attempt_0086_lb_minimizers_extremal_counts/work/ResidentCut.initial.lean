import Matmul4x4.Proofs.LoomisWhitney

namespace Matmul4x4.Proofs.ResidentCut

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

private theorem mixed_of_step {qs : List QuadForm} {gs : List LinVec} {m m' : Mem}
    {c c' : Nat} {i : Inst}
    (hr : stepInst m c i = some (m',c'))
    (hread : ∀ a v, a ∈ instSrcs i → memGet m a = some v → Mixed qs gs (qOfPoly v))
    (hn : isMulInst i = false) {v : Poly} (hv : memGet m' (instDst i) = some v) :
    Mixed qs gs (qOfPoly v) := by
  cases i with
  | mul => contradiction
  | copy d s =>
    obtain ⟨w, hw, rfl⟩ := stepInst_copy_inv hr
    simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
    subst v
    exact hread s _ (by simp [instSrcs]) hw
  | add d s t =>
    obtain ⟨u, w, hu, hw, rfl⟩ := stepInst_add_inv hr
    simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
    subst v
    rw [qOfPoly_polyAdd]
    exact mixed_add (hread s _ (by simp [instSrcs]) hu) (hread t _ (by simp [instSrcs]) hw)
  | sub d s t =>
    obtain ⟨u, w, hu, hw, rfl⟩ := stepInst_sub_inv hr
    simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
    subst v
    rw [qOfPoly_polySub]
    exact mixed_add (hread s _ (by simp [instSrcs]) hu) (hread t _ (by simp [instSrcs]) hw)

private def OtherQuads (d : Nat) (m : Mem) : List QuadForm :=
  ([1,2,3,4].filter (· != d)).map (fun a => qOfPoly ((memGet m a).getD []))

private theorem other_len {d : Nat} (h : 1 ≤ d ∧ d ≤ 4) (m : Mem) :
    (OtherQuads d m).length = 3 := by
  have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> rfl

private theorem cheap_mixed (ops : List Inst) {m f : Mem} {c cf : Nat}
    (hr : runOps m c ops = some (f,cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hcost : traceCount isQNonZero 4 m ops = 0)
    {qs : List QuadForm} {gs : List LinVec} (hq : qs.length ≤ 3) (hg : gs.length ≤ 2)
    (hm : ∀ a v, 1 ≤ a → a ≤ 4 → memGet m a = some v → Mixed qs gs (qOfPoly v)) :
    ∃ qs' gs', qs'.length ≤ 3 ∧ gs'.length ≤ 2 ∧
      ∀ a v, 1 ≤ a → a ≤ 4 → memGet f a = some v → Mixed qs' gs' (qOfPoly v) := by
  induction ops generalizing m c qs gs with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    exact ⟨qs, gs, hq, hg, hr.1 ▸ hm⟩
  | cons i ops ih =>
    unfold runOps at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some z =>
      obtain ⟨m', c'⟩ := z
      rw [hs] at hr
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      have hd' := stepInst_preserves_validDeg hd hs
      simp only [traceCount, hs0] at hcost
      have hhead : readPredCount isQNonZero 4 m (instSrcs i) = 0 := by omega
      have htail : traceCount isQNonZero 4 m' ops = 0 := by omega
      by_cases hchange : isMulInst i = true ∧ instDst i ≤ 4
      · cases i with
        | copy | add | sub => simp [isMulInst] at hchange
        | mul d s t =>
          obtain ⟨u,v,w,hu,hv,hw,rfl⟩ := stepInst_mul_inv hs
          have hp := (stepInst_srcs_pos hs).1
          have hd1 : 1 ≤ d := hp
          have hd4 : d ≤ 4 := hchange.2
          obtain ⟨_,_,hquad,_⟩ := polyMulChecked_props (hd _ _ hu) (hd _ _ hv) hw
          apply ih hr hd' htail (qs := OtherQuads d m) (gs := [lOfPoly u,lOfPoly v])
            (by rw [other_len ⟨hd1,hd4⟩]; omega) (by simp)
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
              refine ⟨a, List.mem_filter.mpr ⟨?_, by simp [he]⟩, by simp [hx]⟩
              have : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
              rcases this with rfl | rfl | rfl | rfl <;> simp
            · have hz : qAdd (qOfPoly x) (qOfPoly x) = qZero := by
                funext u v
                exact bxor_self (qOfPoly x u v)
              rw [hz]
              intro j
              exact inSpan_zero linXorMod _
      · apply ih hr hd' htail hq hg
        intro a v ha1 ha4 hv
        by_cases he : a = instDst i
        · subst a
          have hn : isMulInst i = false := by
            cases hh : isMulInst i
            · rfl
            · exact False.elim (hchange ⟨hh,ha4⟩)
          apply mixed_of_step hs _ hn hv
          intro s w hmem hw
          rcases q_of_read hmem hw hhead with h4 | hz
          · exact hm s w ((stepInst_srcs_pos hs).2 s hmem).1 h4 hw
          · rw [hz]
            exact mixed_zero _ _
        · rw [stepInst_other_eq hs he] at hv
          exact hm a v ha1 ha4 hv

private theorem expected_quad (idx : Fin 16) :
    qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val) = cOutIdx idx := by
  have : idx.val = 4 * (idx.val / 4) + idx.val % 4 := by omega
  conv => lhs; rw [this]
  exact qOfPoly_expected ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩

/-- With all four cheap cells committed to final outputs, one quadratic
    operand must have arrived from above the cheap tier. -/
theorem exit_or_spill (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    13 ≤ exitReadsAbove 4 p +
      traceCount isQNonZero 4 (List.zip p.inputs (symbolicInputs 4)) p.ops := by
  let m := List.zip p.inputs (symbolicInputs 4)
  obtain ⟨hlen,hpos,hnd⟩ := noDup_outputs_of_valid hc
  have hmin : 12 ≤ exitReadsAbove 4 p := by
    have h := countGt_ge_sub 4 p.outputs hpos hnd
    unfold exitReadsAbove
    omega
  apply Classical.byContradiction
  intro h
  have hzero : traceCount isQNonZero 4 m p.ops = 0 := by dsimp only [m]; omega
  have he : exitReadsAbove 4 p = 12 := by omega
  let outs := (finList 16).filter (fun idx => decide (nthDef 0 p.outputs idx.val ≤ 4))
  have hlenOut : outs.length = 4 := by
    have hsum := filter_partition_length
      (fun idx : Fin 16 => decide (nthDef 0 p.outputs idx.val ≤ 4))
      (fun idx : Fin 16 => decide (nthDef 0 p.outputs idx.val > 4))
      (finList 16) (by intro idx _; by_cases hh : nthDef 0 p.outputs idx.val ≤ 4 <;> simp [hh, show (4 < nthDef 0 p.outputs idx.val) ↔ ¬ nthDef 0 p.outputs idx.val ≤ 4 by omega])
    have hf : ((finList 16).filter (fun idx : Fin 16 => decide (nthDef 0 p.outputs idx.val > 4))).length = exitReadsAbove 4 p := by
      have hmap : (finList 16).map (fun idx => nthDef 0 p.outputs idx.val) = p.outputs := by
        have ext : ∀ (xs ys : List Nat), xs.length = ys.length →
            (∀ i < xs.length, nthDef 0 xs i = nthDef 0 ys i) → xs = ys := by
          intro xs
          induction xs with
          | nil => intro ys h _; cases ys <;> simp_all
          | cons x xs ih =>
            intro ys h hget
            cases ys with
            | nil => simp at h
            | cons y ys =>
              have hxy : x = y := hget 0 (by simp)
              have ht := ih ys (by simpa using h) (fun i hi => hget (i+1) (by simpa using Nat.succ_lt_succ hi))
              simp [hxy, ht]
        apply ext
        · simp [length_finList, hlen]
        · intro i hi
          have hi' : i < 16 := by simpa [length_finList] using hi
          exact nthDef_finList_map 0 _ ⟨i,hi'⟩
      calc
        _ = (((finList 16).map (fun idx => nthDef 0 p.outputs idx.val)).filter
              (fun a => decide (a > 4))).length := by rw [List.filter_map, List.length_map]; rfl
        _ = exitReadsAbove 4 p := by rw [hmap]; exact filter_gt_len_eq_countGt 4 p.outputs
    rw [length_finList, hf, he] at hsum
    dsimp only [outs]
    omega
  obtain ⟨qs,gs,hq,hg,hm⟩ := cheap_mixed p.ops hr
    (fun a v hv => (initMem_validDeg_and_qZero p.inputs a v hv).1) hzero
    (qs := []) (gs := []) (by decide) (by decide)
    (fun a v _ _ hv => by rw [(initMem_validDeg_and_qZero p.inputs a v hv).2]; exact mixed_zero _ _)
  obtain ⟨_,_,hout⟩ := collectOutputs_props p.outputs hc
  have hspan : ∀ idx ∈ outs, Mixed qs gs (cOutIdx idx) := by
    intro idx hi
    have hidx : idx.val < p.outputs.length := by rw [hlen]; exact idx.isLt
    rw [← expected_quad idx]
    exact hm _ _ (hpos _ (nthDef_mem 0 p.outputs idx.val hidx))
      (of_decide_eq_true (List.mem_filter.mp hi).2) (hout _ hidx)
  have hLW := loomis_whitney_minDim outs qs gs (noDup_filter _ (noDup_finList 16)) hspan
  rw [hlenOut] at hLW
  have hcases : 4 - qs.length = 1 ∨ 4 - qs.length = 2 ∨ 4 - qs.length = 3 ∨ 4 - qs.length = 4 := by omega
  have hD : 8 ≤ minDimLW (4 - qs.length) := by rcases hcases with h | h | h | h <;> rw [h] <;> decide
  omega

private theorem before_seventh (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    ∃ seg1 i tail, p.ops = seg1 ++ i :: tail ∧
      (unwrittenOutIdxs p.outputs (i :: tail)).length = 6 ∧
      (unwrittenOutIdxs p.outputs tail).length = 7 := by
  obtain ⟨pre, rest, he, h6, _⟩ := exists_output_split p hr hc 6 (by decide)
  obtain ⟨hlen,_,hnd⟩ := noDup_outputs_of_valid hc
  have go : ∀ ops : List Inst, (unwrittenOutIdxs p.outputs ops).length = 6 →
      ∃ mid i tail, ops = mid ++ i :: tail ∧
        (unwrittenOutIdxs p.outputs (i :: tail)).length = 6 ∧
        (unwrittenOutIdxs p.outputs tail).length = 7 := by
    intro ops
    induction ops with
    | nil =>
      intro h
      have he : unwrittenOutIdxs p.outputs [] = finList 16 := by simp [unwrittenOutIdxs]
      rw [he, length_finList] at h
      contradiction
    | cons i tail ih =>
      intro h
      have hstep := unwrittenOutIdxs_step_le hlen hnd i tail
      have hmono : (unwrittenOutIdxs p.outputs (i :: tail)).length ≤
          (unwrittenOutIdxs p.outputs tail).length := by
        apply noDup_sublist_le ⟨0,by decide⟩ (noDup_filter _ (noDup_finList 16))
        intro idx hi
        obtain ⟨hx, hy⟩ := List.mem_filter.mp hi
        have hn : nthDef 0 p.outputs idx.val ∉ (i :: tail).map instDst := of_decide_eq_true hy
        exact List.mem_filter.mpr ⟨hx, decide_eq_true (fun ht => hn (List.mem_cons_of_mem _ ht))⟩
      by_cases hnew : (unwrittenOutIdxs p.outputs tail).length = 7
      · exact ⟨[], i, tail, rfl, h, hnew⟩
      · obtain ⟨mid, j, rem, hr, ha, hb⟩ := ih (by omega)
        exact ⟨i :: mid, j, rem, by rw [hr]; rfl, ha, hb⟩
  obtain ⟨mid,i,tail,hr,ha,hb⟩ := go rest h6
  exact ⟨pre ++ mid,i,tail,by rw [he,hr,List.append_assoc],ha,hb⟩

private theorem mixed_nil {gs : List LinVec} {q : QuadForm} (h : Mixed [] gs q) :
    ImInSpan gs q := by
  obtain ⟨r, ⟨b,hb,rfl⟩, hq⟩ := h
  simpa only [comb, quadXorMod, qadd_zero] using hq

private theorem mix_of_im {gs : List LinVec} {q : QuadForm} (h : ImInSpan gs q) :
    Mixed [] gs q :=
  ⟨qZero, inSpan_zero quadXorMod _, by rwa [qadd_zero]⟩

private theorem overlap (S : Nat) (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hlen_in : p.inputs.length = 32)
    (hpos_in : ∀ a ∈ p.inputs, a ≥ 1)
    (hnd_in : NoDup p.inputs)
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    let initMem := List.zip p.inputs (symbolicInputs 4)
    ∃ W1 W2 Q2 q_eff : Nat,
      minDimLW 7 ≤ S + W1 ∧
      q_eff ≤ S + Q2 ∧
      minDimLW (10 - q_eff) + q_eff ≤ S + Q2 + W2 ∧
      Q2 ≤ traceCount isQNonZero S initMem p.ops ∧
      W1 + W2 + 2 * (32 - S) ≤ 3 * traceNonMulQZero S initMem p.ops + traceMulQZero S initMem p.ops := by
  let initMem := List.zip p.inputs (symbolicInputs 4)
  obtain ⟨seg1, i, tail, hops_eq, hlen_unw1, hlen_unwTail⟩ := before_seventh p hrun hcol
  let seg2 := i :: tail
  have hlen_wr2 : (writtenOutIdxs p.outputs seg2).length = 10 := by
    have hp := outIdxs_partition_len p.outputs seg2
    change (unwrittenOutIdxs p.outputs seg2).length = 6 at hlen_unw1
    omega
  have hrun_sp : runOps initMem 0 (seg1 ++ seg2) = some (finalMem, opsCost) := by rw [← hops_eq]; exact hrun
  obtain ⟨mem_mid, cost_mid, hrun1, hrun2⟩ := runOps_append seg1 seg2 hrun_sp
  obtain ⟨hlen_out, _, hnth_out⟩ := collectOutputs_props p.outputs hcol
  rw [expectedMatmulOutputs4_len] at hlen_out
  let inGtS := p.inputs.filter (fun a => decide (a > S))
  let written1 := writtenAfter [] seg1
  let g1 (a : Nat) : Nat :=
    b2n (decide (traceUnwNonMulHits a initMem [] seg1 + traceUnwMulHits a initMem [] seg1 > 0))
  let g2 (a : Nat) : Nat :=
    b2n (decide (traceUnwNonMulHits a mem_mid written1 seg2 + traceUnwMulHits a mem_mid written1 seg2 > 0))
  -- Segment 1 bound:
  obtain ⟨gs1, hgs1_len, hgs1_im⟩ := seg1_dedup_span S p.inputs seg1 hrun1
  have hspan_prefix : ∀ idx ∈ unwrittenOutIdxs p.outputs tail,
      ∃ q_ext, InSpan quadXorMod [] q_ext ∧ ImInSpan gs1 (qAdd (cOutIdx idx) q_ext) := by
    intro idx hidx
    let a := nthDef 0 p.outputs idx.val
    have hnin : a ∉ tail.map instDst := of_decide_eq_true (mem_filter_imp _ hidx).2
    have hv := hnth_out idx.val (by rw [hlen_out]; exact idx.isLt)
    change memGet finalMem a = _ at hv
    refine ⟨qZero, inSpan_zero quadXorMod [], ?_⟩
    rw [qadd_zero, ← expected_quad idx]
    by_cases he : a = instDst i
    · change runOps mem_mid cost_mid (i :: tail) = _ at hrun2
      unfold runOps at hrun2
      cases hs : stepInst mem_mid cost_mid i with
      | none => simp [hs] at hrun2
      | some z =>
        obtain ⟨next, cost⟩ := z
        rw [hs] at hrun2
        rw [runOps_not_dst_eq tail hrun2 hnin, he] at hv
        have hn : isMulInst i = false := by
          cases i with
          | copy | add | sub => rfl
          | mul d s t =>
            obtain ⟨u,v,w,hu,hv',hw,rfl⟩ := stepInst_mul_inv hs
            simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
            have hd := runOps_preserves_validDeg seg1 hrun1
              (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1)
            have hq := (polyMulChecked_props (hd _ _ hu) (hd _ _ hv') hw).2.2.1
            rw [hv, expected_quad idx] at hq
            exact False.elim (cOutIdx_not_imDimLe_7 idx (hq ▸ imDimLe_mono (by decide) (imDimLe_wedge _ _)))
        exact mixed_nil (mixed_of_step hs (fun a v _ hm => mix_of_im (hgs1_im a v hm)) hn hv)
    · have hn : a ∉ seg2.map instDst := by
        change a ∉ instDst i :: tail.map instDst
        simp [he, hnin]
      rw [runOps_not_dst_eq seg2 hrun2 hn] at hv
      exact hgs1_im _ _ hv
  have hlw1 := loomis_whitney_minDim (unwrittenOutIdxs p.outputs tail) [] gs1
    (noDup_filter _ (noDup_finList 16)) hspan_prefix
  simp only [hlen_unwTail, List.length_nil, Nat.sub_zero] at hlw1
  -- Segment 2 bound:
  obtain ⟨q_eff, gs2, qs2, hqeff_le, hqs2_len, hgs2_len, hgs2_im⟩ :=
    seg2_hybrid_span S p.inputs seg1 seg2 hrun1 hrun2
  have hout2_im : ∀ idx ∈ writtenOutIdxs p.outputs seg2,
      ∃ q_ext, InSpan quadXorMod qs2 q_ext ∧ ImInSpan gs2 (qAdd (cOutIdx idx) q_ext) := by
    intro idx hidx
    have hin2 : nthDef 0 p.outputs idx.val ∈ seg2.map instDst :=
      of_decide_eq_true (mem_filter_imp _ hidx).2
    have hfin := hnth_out idx.val (by rw [hlen_out]; exact idx.isLt)
    have hq_exp : qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val) = cOutIdx idx := by
      have : idx.val = 4 * (idx.val / 4) + idx.val % 4 := by omega
      conv => lhs; rw [this]
      exact qOfPoly_expected ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩
    rw [← hq_exp]
    exact hgs2_im _ _ hfin hin2
  have hlw2 := loomis_whitney_minDim (writtenOutIdxs p.outputs seg2) qs2 gs2
    (noDup_filter _ (noDup_finList 16)) hout2_im
  rw [hlen_wr2, hqs2_len] at hlw2
  -- Couple `W1 + W2` with `3 * N_S + M_S`:
  let W1 := sumList g1 inGtS
  let Q2 := traceCount isQNonZero S mem_mid seg2
  let W2 := sumList g2 inGtS + traceWrNonMulQZero S mem_mid written1 seg2 + traceWrMulQZero S mem_mid written1 seg2
  have hQ2_le : Q2 ≤ traceCount isQNonZero S initMem p.ops := by
    rw [hops_eq, traceCount_append isQNonZero S seg1 seg2 hrun1 hrun2]; omega
  have hwr_nm_le : traceWrNonMulQZero S mem_mid written1 seg2 ≤ traceWrNonMulQZero S initMem [] (seg1 ++ seg2) := by
    clear hlw1 hlw2 hgs2_len hgs1_len
    suffices ∀ (s1 : List Inst) (m : Mem) (c : Nat) (w : List Nat),
        runOps m c s1 = some (mem_mid, cost_mid) →
        traceWrNonMulQZero S mem_mid (writtenAfter w s1) seg2 ≤ traceWrNonMulQZero S m w (s1 ++ seg2) from
      this seg1 initMem 0 [] hrun1
    intro s1; induction s1 with
    | nil =>
      intro m _ w h1; simp only [runOps, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, _⟩; simp [writtenAfter]
    | cons i r ih =>
      intro m c w h1; unfold runOps at h1
      cases hs : stepInst m c i with
      | none => rw [hs] at h1; cases h1
      | some mc =>
        rcases mc with ⟨m', c'⟩; rw [hs] at h1
        obtain ⟨c0, hs0⟩ := stepInst_zero_of_some hs
        have ihr := ih m' c' (instDst i :: w) h1
        simp only [List.cons_append, traceWrNonMulQZero, writtenAfter, hs0] at ihr ⊢
        omega
  have hwr_m_le : traceWrMulQZero S mem_mid written1 seg2 ≤ traceWrMulQZero S initMem [] (seg1 ++ seg2) := by
    clear hlw1 hlw2 hgs2_len hgs1_len
    suffices ∀ (s1 : List Inst) (m : Mem) (c : Nat) (w : List Nat),
        runOps m c s1 = some (mem_mid, cost_mid) →
        traceWrMulQZero S mem_mid (writtenAfter w s1) seg2 ≤ traceWrMulQZero S m w (s1 ++ seg2) from
      this seg1 initMem 0 [] hrun1
    intro s1; induction s1 with
    | nil =>
      intro m _ w h1; simp only [runOps, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, _⟩; simp [writtenAfter]
    | cons i r ih =>
      intro m c w h1; unfold runOps at h1
      cases hs : stepInst m c i with
      | none => rw [hs] at h1; cases h1
      | some mc =>
        rcases mc with ⟨m', c'⟩; rw [hs] at h1
        obtain ⟨c0, hs0⟩ := stepInst_zero_of_some hs
        have ihr := ih m' c' (instDst i :: w) h1
        simp only [List.cons_append, traceWrMulQZero, writtenAfter, hs0] at ihr ⊢
        omega
  have hndS : NoDup inGtS := noDup_filter _ hnd_in
  have hgtS : ∀ a ∈ inGtS, a > S := fun a ha => of_decide_eq_true (mem_filter_imp _ ha).2
  have hlenS_ge : inGtS.length ≥ 32 - S := by
    have heq := filter_gt_len_eq_countGt S p.inputs
    have hge := countGt_ge_sub S p.inputs hpos_in hnd_in
    dsimp [inGtS]; omega
  have hunw_init : ∀ a ∈ inGtS, a ∉ ([] : List Nat) → ∃ v, memGet initMem a = some v ∧ isQZero v := by
    intro a ha _
    have hain : a ∈ p.inputs := (mem_filter_imp _ ha).1
    have hsym : (symbolicInputs 4).length = 32 := rfl
    obtain ⟨v, hv⟩ := memGet_zip_of_mem_keys (by rw [hlen_in, hsym]) hain
    exact ⟨v, hv, (initMem_validDeg_and_qZero p.inputs a v hv).2⟩
  obtain ⟨hub_nm, hub_m⟩ := wr_add_unw_le_traceQZero S p.ops hndS hgtS initMem [] hunw_init
  have hper_in : ∀ a ∈ inGtS,
      g1 a + g2 a + 2 ≤ 3 * traceUnwNonMulHits a initMem [] p.ops + traceUnwMulHits a initMem [] p.ops := by
    intro a ha
    have hain : a ∈ p.inputs := (mem_filter_imp _ ha).1
    obtain ⟨idx, hidx, rfl⟩ := exists_nthDef_of_mem 0 p.inputs hain
    rw [hlen_in] at hidx
    have h4 := unw_input_4read p hlen_in hrun hcol ⟨idx, hidx⟩
    obtain ⟨hsp_nm, hsp_m⟩ := traceUnwHits_append seg1 seg2 (nthDef 0 p.inputs idx) [] hrun1 hrun2
    rw [← hops_eq] at hsp_nm hsp_m
    let u_nm1 := traceUnwNonMulHits (nthDef 0 p.inputs idx) initMem [] seg1
    let u_m1 := traceUnwMulHits (nthDef 0 p.inputs idx) initMem [] seg1
    let u_nm2 := traceUnwNonMulHits (nthDef 0 p.inputs idx) mem_mid written1 seg2
    let u_m2 := traceUnwMulHits (nthDef 0 p.inputs idx) mem_mid written1 seg2
    have hg1_ub1 : g1 (nthDef 0 p.inputs idx) ≤ 1 := b2n_le_one _
    have hg2_ub1 : g2 (nthDef 0 p.inputs idx) ≤ 1 := b2n_le_one _
    have hg1_ub : g1 (nthDef 0 p.inputs idx) ≤ u_nm1 + u_m1 := by
      dsimp [g1, u_nm1, u_m1]
      by_cases hp : u_nm1 + u_m1 > 0
      · rw [b2n_decide_pos hp]; omega
      · rw [b2n_decide_neg hp]; omega
    have hg2_ub : g2 (nthDef 0 p.inputs idx) ≤ u_nm2 + u_m2 := by
      dsimp [g2, u_nm2, u_m2]
      by_cases hp : u_nm2 + u_m2 > 0
      · rw [b2n_decide_pos hp]; omega
      · rw [b2n_decide_neg hp]; omega
    dsimp only [g1, g2, u_nm1, u_m1, u_nm2, u_m2, initMem, written1] at *
    omega
  have hsum_in := sumList_le _ _ inGtS hper_in
  rw [sumList_add, sumList_add, sumList_const 2 inGtS, sumList_add] at hsum_in
  have h3mul : ∀ xs : List Nat,
      sumList (fun a => 3 * traceUnwNonMulHits a initMem [] p.ops) xs =
      3 * sumList (fun a => traceUnwNonMulHits a initMem [] p.ops) xs := by
    intro xs; induction xs with | nil => rfl | cons _ tl ih => simp only [sumList_cons, ih]; omega
  rw [h3mul] at hsum_in
  rw [← hops_eq] at hwr_nm_le hwr_m_le
  dsimp only [W1, W2, Q2, g1, g2, inGtS, initMem, written1] at *
  refine ⟨W1, W2, Q2, q_eff, ?_, hqeff_le, ?_, hQ2_le, ?_⟩
  · dsimp only [W1, g1, inGtS, initMem]; omega
  · dsimp only [W2, Q2, g2, inGtS, initMem, written1]; omega
  · dsimp only [W1, W2, g1, g2, inGtS, initMem, written1]; omega

/-- If at most two quadratic reads arrive from above four, counting the next
    final output at the cut increases the operand-arrival requirement. -/
theorem overlap_small (p : Program) {f : Mem} {cf : Nat}
    (hlen : p.inputs.length = 32) (hpos : ∀ a ∈ p.inputs, a ≥ 1)
    (hnd : NoDup p.inputs)
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (hq : traceCount isQNonZero 4 (List.zip p.inputs (symbolicInputs 4)) p.ops ≤ 2) :
    let m := List.zip p.inputs (symbolicInputs 4)
    96 ≤ 3 * traceNonMulQZero 4 m p.ops + traceMulQZero 4 m p.ops +
      2 * traceCount isQNonZero 4 m p.ops := by
  dsimp only
  obtain ⟨W1,W2,Q2,e,h1,he,h2,hQ,ht⟩ := overlap 4 p hlen hpos hnd hr hc
  change 24 ≤ 4 + W1 at h1
  have hcases : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 := by omega
  rcases hcases with h | h | h | h | h | h | h <;>
    rw [h] at h2 he <;> simp [minDimLW] at h2 <;> omega

private theorem cheap_mixed_at (S : Nat) (ops : List Inst) {m f : Mem} {c cf : Nat}
    (hr : runOps m c ops = some (f,cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hcost : traceCount isQNonZero S m ops = 0)
    {qs : List QuadForm} {gs : List LinVec} {dim : Nat} (hmin : 2 ≤ dim)
    (hq : qs.length ≤ S - 1) (hg : gs.length ≤ dim)
    (hm : ∀ a v, 1 ≤ a → a ≤ S → memGet m a = some v → Mixed qs gs (qOfPoly v)) :
    ∃ qs' gs', qs'.length ≤ S - 1 ∧ gs'.length ≤ dim ∧
      ∀ a v, 1 ≤ a → a ≤ S → memGet f a = some v → Mixed qs' gs' (qOfPoly v) := by
  induction ops generalizing m c qs gs with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    exact ⟨qs, gs, hq, hg, hr.1 ▸ hm⟩
  | cons i ops ih =>
    unfold runOps at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some z =>
      obtain ⟨m', c'⟩ := z
      rw [hs] at hr
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      have hd' := stepInst_preserves_validDeg hd hs
      simp only [traceCount, hs0] at hcost
      have htail : traceCount isQNonZero S m' ops = 0 := by omega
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
          apply ih hr hd' htail (qs := qs') (gs := [lOfPoly u,lOfPoly v])
            hlen (by simpa using hmin)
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
            · have hz : qAdd (qOfPoly x) (qOfPoly x) = qZero := by
                funext u v
                exact bxor_self (qOfPoly x u v)
              rw [hz]
              intro j
              exact inSpan_zero linXorMod _
      · apply ih hr hd' htail hq hg
        intro a v ha1 ha4 hv
        by_cases he : a = instDst i
        · subst a
          have hn : isMulInst i = false := by
            cases hh : isMulInst i
            · rfl
            · exact False.elim (hchange ⟨hh,ha4⟩)
          apply mixed_of_step hs _ hn hv
          have hhead : readPredCount isQNonZero S m (instSrcs i) = 0 := by
            omega
          intro s w hmem hw
          rcases q_of_read hmem hw hhead with h4 | hz
          · exact hm s w ((stepInst_srcs_pos hs).2 s hmem).1 h4 hw
          · rw [hz]
            exact mixed_zero _ _
        · rw [stepInst_other_eq hs he] at hv
          exact hm a v ha1 ha4 hv

private theorem cheap_output_indices_length_at (S : Nat) (hS : S ≤ 16) (p : Program) (hlen : p.outputs.length = 16)
  (he : exitReadsAbove S p = 16 - S) :
  ((finList 16).filter (fun idx => decide (nthDef 0 p.outputs idx.val ≤ S))).length = S := by
  let outs := (finList 16).filter (fun idx => decide (nthDef 0 p.outputs idx.val ≤ S))
  change outs.length = S
  have hsum := filter_partition_length
    (fun idx : Fin 16 => decide (nthDef 0 p.outputs idx.val ≤ S))
    (fun idx : Fin 16 => decide (nthDef 0 p.outputs idx.val > S))
    (finList 16) (by intro idx _; by_cases hh : nthDef 0 p.outputs idx.val ≤ S <;> simp [hh, show (S < nthDef 0 p.outputs idx.val) ↔ ¬ nthDef 0 p.outputs idx.val ≤ S by omega])
  have hf : ((finList 16).filter (fun idx : Fin 16 => decide (nthDef 0 p.outputs idx.val > S))).length = exitReadsAbove S p := by
    have hmap : (finList 16).map (fun idx => nthDef 0 p.outputs idx.val) = p.outputs := by
      have ext : ∀ (xs ys : List Nat), xs.length = ys.length →
          (∀ i < xs.length, nthDef 0 xs i = nthDef 0 ys i) → xs = ys := by
        intro xs
        induction xs with
        | nil => intro ys h _; cases ys <;> simp_all
        | cons x xs ih =>
          intro ys h hget
          cases ys with
          | nil => simp at h
          | cons y ys =>
            have hxy : x = y := hget 0 (by simp)
            have ht := ih ys (by simpa using h) (fun i hi => hget (i+1) (by simpa using Nat.succ_lt_succ hi))
            simp [hxy, ht]
      apply ext
      · simp [length_finList, hlen]
      · intro i hi
        have hi' : i < 16 := by simpa [length_finList] using hi
        exact nthDef_finList_map 0 _ ⟨i,hi'⟩
    calc
      _ = (((finList 16).map (fun idx => nthDef 0 p.outputs idx.val)).filter
            (fun a => decide (a > S))).length := by rw [List.filter_map, List.length_map]; rfl
      _ = exitReadsAbove S p := by rw [hmap]; exact filter_gt_len_eq_countGt S p.outputs
  rw [length_finList, hf, he] at hsum
  dsimp only [outs]
  omega

private theorem minDim_mono {a b : Nat} (hab : a ≤ b) : minDimLW a ≤ minDimLW b := by
  simp only [minDimLW, beq_iff_eq]
  repeat' first | omega | split

/-- The last product into a full output tier leaves one wedge and at
    most S-1 arbitrary generators. An import is needed to fill the tier. -/
theorem exit_or_spill_at (S : Nat) (hS : 1 ≤ S ∧ S ≤ 16) (p : Program)
    {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    17 - S ≤ exitReadsAbove S p +
      traceCount isQNonZero S (List.zip p.inputs (symbolicInputs 4)) p.ops := by
  obtain ⟨hlen,hpos,hnd⟩ := noDup_outputs_of_valid hc
  have hcap := countGt_ge_sub S p.outputs hpos hnd
  change _ ≤ exitReadsAbove S p at hcap
  apply Classical.byContradiction
  intro hn
  have he : exitReadsAbove S p = 16 - S := by omega
  have hzero : traceCount isQNonZero S (List.zip p.inputs (symbolicInputs 4)) p.ops = 0 := by omega
  let outs := (finList 16).filter (fun idx => decide (nthDef 0 p.outputs idx.val ≤ S))
  have hlenOut : outs.length = S := cheap_output_indices_length_at S hS.2 p hlen he
  obtain ⟨qs,gs,hq,hg,hm⟩ := cheap_mixed_at S p.ops hr
    (fun a v hv => (initMem_validDeg_and_qZero p.inputs a v hv).1) hzero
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

end Matmul4x4.Proofs.ResidentCut
