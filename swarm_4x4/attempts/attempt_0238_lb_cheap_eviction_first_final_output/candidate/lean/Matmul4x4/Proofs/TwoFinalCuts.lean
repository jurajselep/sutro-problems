import Matmul4x4.Proofs.LoomisWhitney

namespace Matmul4x4.Proofs.TwoFinalCuts

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Matmul4x4.Proofs.LoomisWhitney Classical

set_option maxHeartbeats 3000000

private def Mixed (qs : List QuadForm) (gs : List LinVec) (q : QuadForm) :=
  ∃ r, InSpan quadXorMod qs r ∧ ImInSpan gs (qAdd q r)

private theorem mixed_of_im {qs : List QuadForm} {gs : List LinVec} {q : QuadForm}
    (h : ImInSpan gs q) : Mixed qs gs q := by
  refine ⟨qZero, inSpan_zero quadXorMod _, ?_⟩
  have hz : qAdd q qZero = q := by funext i j; exact bxor_false (q i j)
  exact hz.symm ▸ h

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


private theorem expected_quad (idx : Fin 16) :
    qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val) = cOutIdx idx := by
  have : idx.val = 4 * (idx.val / 4) + idx.val % 4 := by omega
  conv => lhs; rw [this]
  exact qOfPoly_expected ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩


private theorem next_permanent_write {outputs : List Nat} (hlen : outputs.length = 16)
    (hnd : NoDup outputs) (k : Nat) (ops suffix : List Inst)
    (hstart : (unwrittenOutIdxs outputs (ops ++ suffix)).length ≤ k)
    (hend : k < (unwrittenOutIdxs outputs suffix).length) :
    ∃ pre i tail, ops = pre ++ i :: tail ∧
      (unwrittenOutIdxs outputs (i :: (tail ++ suffix))).length = k ∧
      (unwrittenOutIdxs outputs (tail ++ suffix)).length = k + 1 := by
  induction ops with
  | nil => simp only [List.nil_append] at hstart; omega
  | cons i tail ih =>
    change (unwrittenOutIdxs outputs (i :: (tail ++ suffix))).length ≤ k at hstart
    have hstep := unwrittenOutIdxs_step_le hlen hnd i (tail ++ suffix)
    have hmono : (unwrittenOutIdxs outputs (i :: (tail ++ suffix))).length ≤
        (unwrittenOutIdxs outputs (tail ++ suffix)).length := by
      apply noDup_sublist_le ⟨0,by decide⟩ (noDup_filter _ (noDup_finList 16))
      intro idx hi
      obtain ⟨hx, hy⟩ := List.mem_filter.mp hi
      have hn : nthDef 0 outputs idx.val ∉ (i :: (tail ++ suffix)).map instDst :=
        of_decide_eq_true hy
      exact List.mem_filter.mpr ⟨hx, decide_eq_true (fun ht => hn (List.mem_cons_of_mem _ ht))⟩
    by_cases hnew : (unwrittenOutIdxs outputs (tail ++ suffix)).length = k + 1
    · exact ⟨[],i,tail,rfl,by omega,hnew⟩
    · obtain ⟨pre,j,rest,he,hk,hs⟩ := ih (by omega)
      exact ⟨i :: pre,j,rest,by rw [he]; rfl,hk,hs⟩


/-- Each entering operand comes from scratch or pays for a read in this interval. -/
private theorem interval_span (S : Nat) (p : Program) (pre interval : List Inst)
    (hlen : p.inputs.length = 32) (hnd : NoDup p.inputs)
    {m f : Mem} {c cf : Nat}
    (hp : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c))
    (hi : runOps m c interval = some (f,cf)) :
    ∃ (qs : List QuadForm) (gs : List LinVec),
      qs.length ≤ S + traceCount isQNonZero S m interval ∧
      gs.length + qs.length ≤ S + traceCount isQNonZero S m interval +
        traceCount isQZero S m interval ∧
      ∀ a v, memGet f a = some v → ((1 ≤ a ∧ a ≤ S) ∨ a ∈ interval.map instDst) →
        Mixed qs gs (qOfPoly v) := by
  obtain ⟨q, gs, qs, hq, hqs, hgs, hm⟩ :=
    seg2_hybrid_span_with_scratch S p.inputs pre interval hp hi
  let inputs := p.inputs.filter (fun a => decide (a > S))
  let written := writtenAfter [] pre
  let g (a : Nat) := b2n (decide (traceUnwNonMulHits a m written interval +
    traceUnwMulHits a m written interval > 0))
  have hper (a : Nat) : g a ≤ traceUnwNonMulHits a m written interval +
      traceUnwMulHits a m written interval := by
    dsimp [g]
    by_cases h : 0 < traceUnwNonMulHits a m written interval + traceUnwMulHits a m written interval
    · rw [b2n_decide_pos h]; omega
    · rw [b2n_decide_neg h]; omega
  have hg := sumList_le _ _ inputs (fun a _ => hper a)
  rw [sumList_add] at hg
  have hsplit := wr_add_unw_le_traceQZero S interval
    (noDup_filter _ hnd : NoDup inputs)
    (fun a ha => of_decide_eq_true (mem_filter_imp _ ha).2) m written (by
      intro a ha hn
      have hnot : a ∉ pre.map instDst := fun h =>
        hn ((mem_writtenAfter_iff [] pre a).mpr (Or.inl h))
      rw [runOps_not_dst_eq pre hp hnot]
      obtain ⟨v,hv⟩ := memGet_zip_of_mem_keys
        (show p.inputs.length = (symbolicInputs 4).length from hlen)
        (mem_filter_imp _ ha).1
      exact ⟨v,hv,(initMem_validDeg_and_qZero p.inputs a v hv).2⟩)
  have hpartition := traceQZero_eq_nonMul_add_mul S interval m
  have himport := collectSeg2Hyb_len_le S interval m []
  dsimp [inputs, written, g] at hg hsplit
  exact ⟨qs,gs,by omega,by omega,hm.1⟩

private theorem boundary_span {p : Program} {f before after : Mem} {cf c c' : Nat}
    {i : Inst} {tail : List Inst} {qs : List QuadForm} {gs : List LinVec}
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (hd : ∀ a v, memGet before a = some v → ValidDeg v)
    (hs : stepInst before c i = some (after,c'))
    (ht : runOps after c' tail = some (f,cf))
    (hspan : ∀ a v, a ∈ instSrcs i → memGet before a = some v → Mixed qs gs (qOfPoly v))
    (idx : Fin 16) (hfinal : nthDef 0 p.outputs idx.val ∉ tail.map instDst)
    (hdst : nthDef 0 p.outputs idx.val = instDst i) :
    Mixed qs gs (cOutIdx idx) := by
  obtain ⟨hlen, _, houts⟩ := collectOutputs_props p.outputs hc
  have hv := houts idx.val (by rw [hlen, expectedMatmulOutputs4_len]; exact idx.isLt)
  rw [runOps_not_dst_eq tail ht hfinal, hdst] at hv
  have hn : isMulInst i = false := by
    cases i with
    | copy | add | sub => rfl
    | mul d s t =>
      obtain ⟨u,w,v,hu,hw,hv',rfl⟩ := stepInst_mul_inv hs
      simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
      have hq := (polyMulChecked_props (hd _ _ hu) (hd _ _ hw) hv').2.2.1
      rw [hv, expected_quad idx] at hq
      exact False.elim (cOutIdx_not_imDimLe_7 idx (hq ▸ imDimLe_mono (by decide) (imDimLe_wedge _ _)))
  rw [← expected_quad idx]
  exact mixed_of_step hs hspan hn hv

private theorem cut_at {outs : List Nat} (hlen : outs.length = 16) (hnd : NoDup outs)
    (k : Nat) (hk : k < 16) (ops : List Inst)
    (hstart : (unwrittenOutIdxs outs ops).length ≤ k) :
    ∃ pre i tail, ops = pre ++ i :: tail ∧
      (unwrittenOutIdxs outs (i :: tail)).length = k ∧
      (unwrittenOutIdxs outs tail).length = k + 1 := by
  have he : unwrittenOutIdxs outs [] = finList 16 := by simp [unwrittenOutIdxs]
  have hend : k < (unwrittenOutIdxs outs []).length := by rw [he, length_finList]; exact hk
  simpa using next_permanent_write hlen hnd k ops [] (by simpa using hstart) hend

private theorem absent {outs : List Nat} {ops : List Inst} {idx : Fin 16}
    (h : idx ∈ unwrittenOutIdxs outs ops) :
    nthDef 0 outs idx.val ∉ ops.map instDst :=
  of_decide_eq_true (List.mem_filter.mp h).2

private theorem in_absent {outs : List Nat} {ops : List Inst} {idx : Fin 16}
    (h : nthDef 0 outs idx.val ∉ ops.map instDst) : idx ∈ unwrittenOutIdxs outs ops :=
  List.mem_filter.mpr ⟨mem_finList _, decide_eq_true h⟩

private theorem prefix_rank {p : Program} {f m n : Mem} {cf c d : Nat}
    {pre tail : List Inst} {i : Inst}
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (hp : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c))
    (hs : stepInst m c i = some (n,d))
    (ht : runOps n d tail = some (f,cf))
    (hin : p.inputs.length = 32) (hnd : NoDup p.inputs)
    (hk : (unwrittenOutIdxs p.outputs tail).length = 3) :
    12 ≤ traceCount isQZero 4 (List.zip p.inputs (symbolicInputs 4)) pre := by
  obtain ⟨gs, hlen, hgs⟩ := seg1_dedup_span 4 p.inputs pre hp
  obtain ⟨hlenout, _, houts⟩ := collectOutputs_props p.outputs hc
  have hd := runOps_preserves_validDeg pre hp
    (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1)
  have hr : runOps m c (i :: tail) = some (f,cf) := by simp [runOps, hs, ht]
  have hlw := loomis_whitney_minDim (unwrittenOutIdxs p.outputs tail) [] gs
    (noDup_filter _ (noDup_finList 16)) (by
    intro idx hi
    have ha := absent hi
    by_cases he : nthDef 0 p.outputs idx.val = instDst i
    · exact boundary_span hc hd hs ht (fun a v _ hv => mixed_of_im (hgs a v hv)) idx ha he
    · have hn : nthDef 0 p.outputs idx.val ∉ (i :: tail).map instDst := by simp [he,ha]
      have hv := houts idx.val (by rw [hlenout, expectedMatmulOutputs4_len]; exact idx.isLt)
      rw [runOps_not_dst_eq (i :: tail) hr hn] at hv
      rw [← expected_quad idx]
      exact mixed_of_im (hgs _ _ hv))
  simp only [hk, List.length_nil, Nat.sub_zero] at hlw
  change 16 ≤ gs.length at hlw
  let inp := p.inputs.filter (fun a => decide (a > 4))
  let init := List.zip p.inputs (symbolicInputs 4)
  have hper (a : Nat) : b2n (decide (traceUnwNonMulHits a init [] pre +
      traceUnwMulHits a init [] pre > 0)) ≤ traceUnwNonMulHits a init [] pre +
      traceUnwMulHits a init [] pre := by
    by_cases h : 0 < traceUnwNonMulHits a init [] pre + traceUnwMulHits a init [] pre
    · rw [b2n_decide_pos h]; omega
    · rw [b2n_decide_neg h]; omega
  have hg := sumList_le _ _ inp (fun a _ => hper a)
  rw [sumList_add] at hg
  have hcharge := wr_add_unw_le_traceQZero 4 pre
    (noDup_filter _ hnd : NoDup inp) (fun a ha => of_decide_eq_true (mem_filter_imp _ ha).2)
    init [] (by
      intro a ha _
      obtain ⟨v,hv⟩ := memGet_zip_of_mem_keys
        (show p.inputs.length = (symbolicInputs 4).length from hin)
        (mem_filter_imp _ ha).1
      exact ⟨v,hv,(initMem_validDeg_and_qZero p.inputs a v hv).2⟩)
  have hpartition := traceQZero_eq_nonMul_add_mul 4 pre init
  dsimp [inp, init] at hg hcharge hpartition
  omega

private noncomputable def block (outs : List Nat) (start stop : List Inst) : List (Fin 16) :=
  (unwrittenOutIdxs outs stop).filter (fun idx => decide (idx ∉ unwrittenOutIdxs outs start))

private theorem block_len (outs : List Nat) (front stop : List Inst) :
    (block outs (front ++ stop) stop).length + (unwrittenOutIdxs outs (front ++ stop)).length =
      (unwrittenOutIdxs outs stop).length := by
  let xs := unwrittenOutIdxs outs (front ++ stop)
  let ys := unwrittenOutIdxs outs stop
  have hsub : ∀ idx ∈ xs, idx ∈ ys := by
    intro idx hx
    apply in_absent
    intro hm
    exact absent hx (by simp [hm])
  have hEq : ys.filter (fun idx => decide (idx ∈ xs)) = xs := by
    change ((finList 16).filter (fun idx => decide (nthDef 0 outs idx.val ∉ stop.map instDst))).filter
      (fun idx => decide (idx ∈ xs)) =
      (finList 16).filter (fun idx => decide (nthDef 0 outs idx.val ∉ (front ++ stop).map instDst))
    rw [List.filter_filter]
    congr 1
    funext idx
    by_cases hx : nthDef 0 outs idx.val ∉ (front ++ stop).map instDst
    · have hm : idx ∈ xs := in_absent hx
      have hy : nthDef 0 outs idx.val ∉ stop.map instDst := absent (hsub idx hm)
      simp only [decide_eq_true hm, decide_eq_true hx, decide_eq_true hy]
      rfl
    · have hm : idx ∉ xs := fun h => hx (absent h)
      simp only [decide_eq_false hm, decide_eq_false hx, Bool.false_and]
  have h := filter_partition_length (fun idx => decide (idx ∉ xs))
     (fun idx => decide (idx ∈ xs)) ys (by
       intro idx _
       by_cases hh : idx ∈ xs <;> simp [hh])
  rw [hEq] at h
  exact h.symm

private theorem block_mem {outs : List Nat} {front stop : List Inst} {idx : Fin 16}
    (hi : idx ∈ block outs (front ++ stop) stop) :
    nthDef 0 outs idx.val ∉ stop.map instDst ∧ nthDef 0 outs idx.val ∈ front.map instDst := by
  obtain ⟨h1,h2⟩ := List.mem_filter.mp hi
  refine ⟨absent h1, ?_⟩
  apply Classical.byContradiction
  intro hn
  apply (of_decide_eq_true h2)
  apply in_absent
  simp [hn,absent h1]

private theorem split_step {m f : Mem} {c cf : Nat} {i : Inst} {tail : List Inst}
    (h : runOps m c (i :: tail) = some (f,cf)) :
    ∃ n d, stepInst m c i = some (n,d) ∧ runOps n d tail = some (f,cf) := by
  simp only [runOps] at h
  cases hs : stepInst m c i with
  | none => simp [hs] at h
  | some res =>
    obtain ⟨n,d⟩ := res
    exact ⟨n,d,rfl,by simpa only [hs] using h⟩

private theorem step_count_le {m f : Mem} {c cf : Nat} {i : Inst} {tail : List Inst}
    (h : runOps m c (i :: tail) = some (f,cf)) :
    readPredCount isQNonZero 4 m (instSrcs i) ≤ traceCount isQNonZero 4 m (i :: tail) := by
  obtain ⟨n,d,hs,_⟩ := split_step h
  obtain ⟨_,hs0⟩ := stepInst_zero_of_some hs
  simp [traceCount,hs0]

private def need (n q : Nat) : Nat :=
  if n = 5 then (if q = 0 then 8 else 0)
  else if n = 6 then (if q = 0 then 12 else if q = 1 then 8 else 0)
  else if n = 7 then (if q = 0 then 15 else if q = 1 then 12 else 8)
  else if n = 8 then (if q = 0 then 16 else if q = 1 then 15 else 12)
  else if n = 9 then (if q = 0 then 19 else if q = 1 then 16 else 15)
  else 0

private theorem need_bound (n q e w : Nat) (hq : q ≤ 2) (he : e ≤ 4 + q)
    (hd : minDimLW (n-e) + e ≤ 4+q+w) : need n q ≤ w := by
  have hcases : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 := by omega
  have hqcases : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  by_cases h5 : n = 5
  · subst n
    rcases hqcases with rfl | rfl | rfl <;> rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [need, minDimLW] at * <;> omega
  by_cases h6 : n = 6
  · subst n
    rcases hqcases with rfl | rfl | rfl <;> rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [need, minDimLW] at * <;> omega
  by_cases h7 : n = 7
  · subst n
    rcases hqcases with rfl | rfl | rfl <;> rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [need, minDimLW] at * <;> omega
  by_cases h8 : n = 8
  · subst n
    rcases hqcases with rfl | rfl | rfl <;> rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [need, minDimLW] at * <;> omega
  by_cases h9 : n = 9
  · subst n
    rcases hqcases with rfl | rfl | rfl <;> rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [need, minDimLW] at * <;> omega
  simp [need, h5, h6, h7, h8, h9]

private theorem runOps_join {m n f : Mem} {c d cf : Nat} {pre tail : List Inst}
    (hpre : runOps m c pre = some (n,d))
    (htail : runOps n d tail = some (f,cf)) :
    runOps m c (pre ++ tail) = some (f,cf) := by
  induction pre generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hpre
    obtain ⟨rfl,rfl⟩ := hpre
    exact htail
  | cons i pre ih =>
    simp only [List.cons_append, runOps] at hpre ⊢
    cases hs : stepInst m c i with
    | none => simp [hs] at hpre
    | some next =>
      obtain ⟨n',c'⟩ := next
      rw [hs] at hpre
      exact ih hpre

private theorem pair_rank {p : Program} {f m n : Mem} {cf c d : Nat}
    {pre front tail : List Inst} {i : Inst} {k : Nat}
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (hin : p.inputs.length = 32) (hnd : NoDup p.inputs)
    (hpre : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c))
    (hfront : runOps m c front = some (n,d))
    (htail : runOps n d (i :: tail) = some (f,cf))
    (hstart : (unwrittenOutIdxs p.outputs (front ++ i :: tail)).length = 2)
    (hcut : (unwrittenOutIdxs p.outputs (i :: tail)).length = k)
    (hnext : (unwrittenOutIdxs p.outputs tail).length = k+1)
    (hQ : traceCount isQNonZero 4 m (front ++ i :: tail) ≤ 2) :
    let qMid := traceCount isQNonZero 4 m front
    let qEnd := traceCount isQNonZero 4 n (i :: tail)
    let bad := if readPredCount isQNonZero 4 n (instSrcs i) = 0 then 0 else 1
    need (k + 1 - bad - 2) qMid + need (16-k) qEnd ≤
      traceCount isQZero 4 m (front ++ i :: tail) := by
  have hjoin : runOps (List.zip p.inputs (symbolicInputs 4)) 0 (pre ++ front) = some (n,d) := runOps_join hpre hfront
  have htrq := traceCount_append isQNonZero 4 front (i :: tail) hfront htail
  have htrw := traceCount_append isQZero 4 front (i :: tail) hfront htail
  obtain ⟨q1,g1,hq1,hg1,hspan1⟩ := interval_span 4 p pre front hin hnd hpre hfront
  obtain ⟨q2,g2,hq2,hg2,hspan2⟩ := interval_span 4 p (pre ++ front) (i :: tail) hin hnd hjoin htail
  obtain ⟨nout, _, houts⟩ := collectOutputs_props p.outputs hc
  have ho (idx : Fin 16) := houts idx.val (by rw [nout,expectedMatmulOutputs4_len]; exact idx.isLt)
  let bad := if readPredCount isQNonZero 4 n (instSrcs i) = 0 then 0 else 1
  let stop := if readPredCount isQNonZero 4 n (instSrcs i) = 0 then tail else i :: tail
  let mid := block p.outputs (front ++ i :: tail) stop
  have hmidlen : mid.length = k + 1 - bad - 2 := by
    by_cases hz : readPredCount isQNonZero 4 n (instSrcs i) = 0
    · have h := block_len p.outputs (front ++ [i]) tail
      simp only [List.append_assoc, List.singleton_append, hstart, hnext] at h
      simp only [mid, stop, bad, ite_eq_left hz, Nat.sub_zero]
      omega
    · have h := block_len p.outputs front (i :: tail)
      rw [hstart,hcut] at h
      simp only [mid, stop, bad, ite_eq_right hz]
      omega
  have hmid : ∀ idx ∈ mid, Mixed q1 g1 (cOutIdx idx) := by
    intro idx hi
    by_cases hz : readPredCount isQNonZero 4 n (instSrcs i) = 0
    · have hm : idx ∈ block p.outputs ((front ++ [i]) ++ tail) tail := by
        simpa only [mid,stop,ite_eq_left hz,List.append_assoc,List.singleton_append] using hi
      obtain ⟨ha, hb⟩ := block_mem hm
      obtain ⟨n',d',hs,ht⟩ := split_step htail
      by_cases he : nthDef 0 p.outputs idx.val = instDst i
      · have hd := runOps_preserves_validDeg (pre ++ front) hjoin
          (fun a v hv => (initMem_validDeg_and_qZero p.inputs a v hv).1)
        apply boundary_span hc hd hs ht _ idx ha he
        intro a v ha' hv
        rcases q_of_read ha' hv hz with hl | hzero
        · exact hspan1 a v hv (Or.inl ⟨((stepInst_srcs_pos hs).2 a ha').1, hl⟩)
        · rw [hzero]
          exact mixed_of_im (fun _ => inSpan_zero linXorMod _)
      · have hv := ho idx
        rw [runOps_not_dst_eq (i :: tail) htail (by simp [he,ha])] at hv
        have hwrite : nthDef 0 p.outputs idx.val ∈ front.map instDst := by
          rw [List.map_append,List.map_singleton,List.mem_append,List.mem_singleton] at hb
          exact hb.resolve_right he
        rw [← expected_quad idx]
        exact hspan1 _ _ hv (Or.inr hwrite)
    · have hm : idx ∈ block p.outputs (front ++ i :: tail) (i :: tail) := by
        simpa only [mid,stop,ite_eq_right hz] using hi
      obtain ⟨ha,hb⟩ := block_mem hm
      have hv := ho idx
      rw [runOps_not_dst_eq (i :: tail) htail ha] at hv
      rw [← expected_quad idx]
      exact hspan1 _ _ hv (Or.inr hb)
  have h1 := loomis_whitney_minDim mid q1 g1 (noDup_filter _ (noDup_filter _ (noDup_finList 16))) hmid
  rw [hmidlen] at h1
  let ends := writtenOutIdxs p.outputs (i :: tail)
  have hendlen : ends.length = 16-k := by
    have h := outIdxs_partition_len p.outputs (i :: tail)
    rw [hcut] at h
    dsimp [ends]
    omega
  have h2 := loomis_whitney_minDim ends q2 g2 (noDup_filter _ (noDup_finList 16)) (by
    intro idx hi
    have ha := of_decide_eq_true (List.mem_filter.mp hi).2
    rw [← expected_quad idx]
    exact hspan2 _ _ (ho idx) (Or.inr ha))
  rw [hendlen] at h2
  have hleft := need_bound _ _ _ _ (show traceCount isQNonZero 4 m front ≤ 2 by omega)
    hq1 (by omega : minDimLW (k+1-bad-2-q1.length) + q1.length ≤
      4 + traceCount isQNonZero 4 m front + traceCount isQZero 4 m front)
  have hright := need_bound _ _ _ _ (show traceCount isQNonZero 4 n (i :: tail) ≤ 2 by omega)
    hq2 (by omega : minDimLW (16-k-q2.length) + q2.length ≤
      4 + traceCount isQNonZero 4 n (i :: tail) + traceCount isQZero 4 n (i :: tail))
  dsimp only
  change need (k+1-bad-2) _ + _ ≤ _
  omega

def loss (q : Nat) : Nat := if q = 0 then 43 else if q = 1 then 42 else 39

private def cutCheck (q a b c x y z : Nat) : Bool :=
  decide (a + x ≤ b → b + y ≤ c → c + z ≤ q →
    loss q ≤ 12 + max (need (6-x) a + need 9 (q-a))
      (max (need (7-y) b + need 8 (q-b)) (need (8-z) c + need 7 (q-c))))

set_option maxRecDepth 4096 in
private theorem cutCheck_all :
    (finList 3).all (fun q => (finList 3).all (fun a => (finList 3).all (fun b =>
      (finList 3).all (fun c => (finList 2).all (fun x => (finList 2).all (fun y =>
        (finList 2).all (fun z => cutCheck q.val a.val b.val c.val x.val y.val z.val))))))) = true := by
  decide

private theorem cut_arithmetic (q a b c x y z w : Nat)
    (hq : q ≤ 2) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (ha : a + x ≤ b) (hb : b + y ≤ c) (hc : c + z ≤ q)
    (h8 : need (6-x) a + need 9 (q-a) ≤ w)
    (h9 : need (7-y) b + need 8 (q-b) ≤ w)
    (h10 : need (8-z) c + need 7 (q-c) ≤ w) : loss q ≤ 12+w := by
  have h0 := forall_fin_of_all _ cutCheck_all ⟨q,by omega⟩
  have h1 := forall_fin_of_all _ h0 ⟨a,by omega⟩
  have h2 := forall_fin_of_all _ h1 ⟨b,by omega⟩
  have h3 := forall_fin_of_all _ h2 ⟨c,by omega⟩
  have h4 := forall_fin_of_all _ h3 ⟨x,by omega⟩
  have h5 := forall_fin_of_all _ h4 ⟨y,by omega⟩
  have h6 := forall_fin_of_all _ h5 ⟨z,by omega⟩
  have hh := of_decide_eq_true h6 ha hb hc
  exact Nat.le_trans hh (Nat.add_le_add_left (Nat.max_le.mpr ⟨h8, Nat.max_le.mpr ⟨h9,h10⟩⟩) _)

private noncomputable def badRead (m : Mem) (i : Inst) : Nat :=
  if readPredCount isQNonZero 4 m (instSrcs i) = 0 then 0 else 1

private theorem bad_le (m : Mem) (i : Inst) :
    badRead m i ≤ readPredCount isQNonZero 4 m (instSrcs i) := by
  unfold badRead
  split <;> omega

private theorem bad_small (m : Mem) (i : Inst) : badRead m i ≤ 1 := by
  unfold badRead
  split <;> omega

private theorem cons_count {m n f : Mem} {c d cf : Nat} {i : Inst} {t : List Inst}
    (hs : stepInst m c i = some (n,d)) (_ : runOps n d t = some (f,cf)) :
    traceCount isQNonZero 4 m (i :: t) =
      readPredCount isQNonZero 4 m (instSrcs i) + traceCount isQNonZero 4 n t := by
  obtain ⟨_,hs0⟩ := stepInst_zero_of_some hs
  simp [traceCount,hs0]

/-- Probe the eighth, ninth and tenth permanent writes as possible second cuts.
    For each pair, the read budget is the sum over three disjoint intervals. -/
theorem small_quadratic_budget (p : Program) {f : Mem} {cf : Nat}
    (hin : p.inputs.length = 32) (hnd : NoDup p.inputs)
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (hq : traceCount isQNonZero 4 (List.zip p.inputs (symbolicInputs 4)) p.ops ≤ 2) :
    loss (traceCount isQNonZero 4 (List.zip p.inputs (symbolicInputs 4)) p.ops) ≤
      traceCount isQZero 4 (List.zip p.inputs (symbolicInputs 4)) p.ops := by
  obtain ⟨nout,_,ndout⟩ := noDup_outputs_of_valid hc
  obtain ⟨pre0, rest, he0, h2, _⟩ := exists_output_split p hr hc 2 (by decide)
  obtain ⟨pre1,i3,t3,he3,h3a,h3b⟩ := cut_at nout ndout 2 (by decide) rest (by omega)
  let pre := pre0 ++ pre1
  have he : p.ops = pre ++ i3 :: t3 := by simp [pre,he0,he3,List.append_assoc]
  rw [he] at hr hq ⊢
  obtain ⟨m,c,hpre,ht⟩ := runOps_append pre (i3 :: t3) hr
  obtain ⟨m3,c3,hs3,ht3⟩ := split_step ht
  have hw := prefix_rank hc hpre hs3 ht3 hin hnd h3b
  obtain ⟨s8,i8,t8,he8,h8a,h8b⟩ := cut_at nout ndout 7 (by decide) t3 (by omega)
  obtain ⟨s9,i9,t9,he9,h9a,h9b⟩ := cut_at nout ndout 8 (by decide) t8 (by omega)
  obtain ⟨s10,i10,t10,he10,h10a,h10b⟩ := cut_at nout ndout 9 (by decide) t9 (by omega)
  let a := i3 :: s8
  let b := a ++ i8 :: s9
  let e := b ++ i9 :: s10
  have ha : i3 :: t3 = a ++ i8 :: t8 := by simp [a,he8]
  have hb : i3 :: t3 = b ++ i9 :: t9 := by simp [b,ha,he9,List.append_assoc]
  have hd : i3 :: t3 = e ++ i10 :: t10 := by simp [e,hb,he10,List.append_assoc]
  obtain ⟨m8,c8,haRun,ht8⟩ := runOps_append a (i8 :: t8) (ha ▸ ht)
  obtain ⟨m9,c9,hbRun,ht9⟩ := runOps_append b (i9 :: t9) (hb ▸ ht)
  obtain ⟨m10,c10,heRun,ht10⟩ := runOps_append e (i10 :: t10) (hd ▸ ht)
  have qAll := traceCount_append isQNonZero 4 pre (i3 :: t3) hpre ht
  have wAll := traceCount_append isQZero 4 pre (i3 :: t3) hpre ht
  have qt : traceCount isQNonZero 4 m (i3 :: t3) ≤ 2 := by omega
  have qa := traceCount_append isQNonZero 4 a (i8 :: t8) haRun ht8
  have qb := traceCount_append isQNonZero 4 b (i9 :: t9) hbRun ht9
  have qe := traceCount_append isQNonZero 4 e (i10 :: t10) heRun ht10
  have r8 := pair_rank hc hin hnd hpre haRun ht8 (ha ▸ h3a) h8a h8b (ha ▸ qt)
  have r9 := pair_rank hc hin hnd hpre hbRun ht9 (hb ▸ h3a) h9a h9b (hb ▸ qt)
  have r10 := pair_rank hc hin hnd hpre heRun ht10 (hd ▸ h3a) h10a h10b (hd ▸ qt)
  dsimp only at r8 r9 r10
  rw [← ha] at qa r8
  rw [← hb] at qb r9
  rw [← hd] at qe r10
  have hmono {pref s : List Inst} {before stop : Mem} {c' k' : Nat} {i : Inst}
      (hp : runOps m c pref = some (before,c'))
      (hs : runOps m c (pref ++ i :: s) = some (stop,k')) :
      traceCount isQNonZero 4 m pref + badRead before i ≤
        traceCount isQNonZero 4 m (pref ++ i :: s) := by
    obtain ⟨mid,dm,hm,ht'⟩ := runOps_append pref (i :: s) hs
    rw [hp] at hm
    cases hm
    obtain ⟨_,_,hstep,hrun⟩ := split_step ht'
    have hq' := traceCount_append isQNonZero 4 pref (i :: s) hp ht'
    have hc' := cons_count hstep hrun
    have hh := bad_le before i
    omega
  have hab := hmono haRun hbRun
  have hbe := hmono hbRun heRun
  change traceCount isQNonZero 4 m a + badRead m8 i8 ≤ traceCount isQNonZero 4 m b at hab
  change traceCount isQNonZero 4 m b + badRead m9 i9 ≤ traceCount isQNonZero 4 m e at hbe
  have hend := Nat.le_trans (bad_le m10 i10) (step_count_le ht10)
  let q := traceCount isQNonZero 4 m (i3 :: t3)
  have hca : q - traceCount isQNonZero 4 m a = traceCount isQNonZero 4 m8 (i8 :: t8) := by dsimp [q]; omega
  have hcb : q - traceCount isQNonZero 4 m b = traceCount isQNonZero 4 m9 (i9 :: t9) := by dsimp [q]; omega
  have hce : q - traceCount isQNonZero 4 m e = traceCount isQNonZero 4 m10 (i10 :: t10) := by dsimp [q]; omega
  have hresult := cut_arithmetic q _ _ _ _ _ _ _ qt
    (bad_small m8 i8) (bad_small m9 i9) (bad_small m10 i10)
    hab hbe (by dsimp [q]; omega)
    (by rw [hca]; simpa only [show 7+1-(if readPredCount isQNonZero 4 m8 (instSrcs i8) = 0 then 0 else 1)-2 =
      6-badRead m8 i8 by unfold badRead; omega] using r8)
    (by rw [hcb]; simpa only [show 8+1-(if readPredCount isQNonZero 4 m9 (instSrcs i9) = 0 then 0 else 1)-2 =
      7-badRead m9 i9 by unfold badRead; omega] using r9)
    (by rw [hce]; simpa only [show 9+1-(if readPredCount isQNonZero 4 m10 (instSrcs i10) = 0 then 0 else 1)-2 =
      8-badRead m10 i10 by unfold badRead; omega] using r10)
  have hmon : loss (traceCount isQNonZero 4 (List.zip p.inputs (symbolicInputs 4)) (pre ++ i3 :: t3)) ≤ loss q := by
    dsimp only [q, loss]
    repeat' first | omega | split
  omega

/-- Outputs that a block must supply at its right endpoint. A previously
    finalized output also counts when it still occupies a cheap cell there. -/
noncomputable def intervalTargets (S : Nat) (outs : List Nat) (body suffix : List Inst) :
    List (Fin 16) :=
  (unwrittenOutIdxs outs suffix).filter (fun idx =>
    decide (nthDef 0 outs idx.val ≤ S ∨ nthDef 0 outs idx.val ∈ body.map instDst))

noncomputable def prefixInputs (S : Nat) (inputs : List Nat) (pre : List Inst) : Nat :=
  let m := List.zip inputs (symbolicInputs 4)
  sumList (fun a => b2n (decide
    (traceUnwNonMulHits a m [] pre + traceUnwMulHits a m [] pre > 0)))
    (inputs.filter (fun a => decide (a > S)))

private theorem prefix_inputs_le {p : Program} {m : Mem} {c : Nat}
    (S : Nat) (pre : List Inst) (hlen : p.inputs.length = 32) (hnd : NoDup p.inputs)
    (_ : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c)) :
    prefixInputs S p.inputs pre ≤
      traceCount isQZero S (List.zip p.inputs (symbolicInputs 4)) pre := by
  let initial := List.zip p.inputs (symbolicInputs 4)
  let high := p.inputs.filter (fun a => decide (a > S))
  let hits (a : Nat) := traceUnwNonMulHits a initial [] pre + traceUnwMulHits a initial [] pre
  have hle := sumList_le _ _ high (fun a _ => show b2n (decide (hits a > 0)) ≤ hits a by
    by_cases hh : hits a > 0
    · rw [b2n_decide_pos hh]; omega
    · rw [b2n_decide_neg hh]; omega)
  change sumList (fun a => b2n (decide (hits a > 0))) high ≤ sumList hits high at hle
  unfold hits at hle
  rw [sumList_add] at hle
  have hpay := wr_add_unw_le_traceQZero S pre (noDup_filter _ hnd : NoDup high)
    (fun a ha => of_decide_eq_true (mem_filter_imp _ ha).2) initial [] (by
      intro a ha _
      obtain ⟨v,hv⟩ := memGet_zip_of_mem_keys
        (show p.inputs.length = (symbolicInputs 4).length from hlen)
        (mem_filter_imp _ ha).1
      exact ⟨v,hv,(initMem_validDeg_and_qZero p.inputs _ _ hv).2⟩)
  change prefixInputs S p.inputs pre ≤ traceCount isQZero S initial pre
  unfold prefixInputs
  have hpartition := traceQZero_eq_nonMul_add_mul S pre initial
  dsimp only [initial, high] at hle hpay hpartition ⊢
  omega

private theorem interval_linears_le {p : Program} {m : Mem} {c : Nat}
    (S : Nat) (pre ops : List Inst) (hlen : p.inputs.length = 32) (hnd : NoDup p.inputs)
    (hp : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c)) :
    (intervalLinears S p.inputs pre ops m).length ≤ traceCount isQZero S m ops := by
  let high := p.inputs.filter (fun a => decide (a > S))
  let written := writtenAfter [] pre
  let hits (a : Nat) := traceUnwNonMulHits a m written ops + traceUnwMulHits a m written ops
  have hle := sumList_le _ _ high (fun a _ => show b2n (decide (hits a > 0)) ≤ hits a by
    by_cases hh : hits a > 0
    · rw [b2n_decide_pos hh]; omega
    · rw [b2n_decide_neg hh]; omega)
  change sumList (fun a => b2n (decide (hits a > 0))) high ≤ sumList hits high at hle
  unfold hits at hle
  rw [sumList_add] at hle
  have hpay := wr_add_unw_le_traceQZero S ops (noDup_filter _ hnd : NoDup high)
    (fun a ha => of_decide_eq_true (mem_filter_imp _ ha).2) m written (by
      intro a ha hn
      rw [runOps_not_dst_eq pre hp (fun h =>
        hn ((mem_writtenAfter_iff [] pre a).mpr (Or.inl h)))]
      obtain ⟨v,hv⟩ := memGet_zip_of_mem_keys
        (show p.inputs.length = (symbolicInputs 4).length from hlen)
        (mem_filter_imp _ ha).1
      exact ⟨v,hv,(initMem_validDeg_and_qZero p.inputs _ _ hv).2⟩)
  have hb := intervalLinears_le S p.inputs pre ops m
  have hw := collectSeg2WrQZ_len_le S ops m written []
  have hpartition := traceQZero_eq_nonMul_add_mul S ops m
  dsimp only [high, written] at hle hpay hb hw
  omega

/-- Each charged linear obligation is bounded by the actual source reads
    in its own block, so the three bounds fit one global read budget. -/
theorem disjoint_entry_linear_budget {p : Program} {m n final : Mem} {c d cf : Nat}
    (S : Nat) (pre middle suffix : List Inst) (hlen : p.inputs.length = 32)
    (hnd : NoDup p.inputs)
    (hp : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c))
    (hm : runOps m c middle = some (n,d))
    (ht : runOps n d suffix = some (final,cf)) :
    prefixInputs S p.inputs pre + (intervalLinears S p.inputs pre middle m).length +
      (intervalLinears S p.inputs (pre ++ middle) suffix n).length ≤
      traceCount isQZero S (List.zip p.inputs (symbolicInputs 4)) (pre ++ middle ++ suffix) := by
  have h₀ := prefix_inputs_le S pre hlen hnd hp
  have h₁ := interval_linears_le S pre middle hlen hnd hp
  have h₂ := interval_linears_le S (pre ++ middle) suffix hlen hnd (runOps_join hp hm)
  rw [List.append_assoc, traceCount_append isQZero S pre (middle ++ suffix) hp (runOps_join hm ht),
    traceCount_append isQZero S middle suffix hm ht]
  omega

/-- The exact target support inside the rectangle, with an independent
    allowance for external quadratic directions. -/
def EntryRank (targets : List (Fin 16)) (hybrids budget : Nat) : Prop :=
  ∃ e : Nat, ∃ rows cols : List Nat,
    e ≤ hybrids ∧ rows.length ≤ 4 ∧ cols.length ≤ 4 ∧ NoDup rows ∧ NoDup cols ∧
    (∀ i ∈ rows, i < 4) ∧ (∀ j ∈ cols, j < 4) ∧
    targets.length ≤ e + (targetPairs targets rows cols).length ∧
    4 * rows.length + 4 * cols.length + e ≤ budget

private theorem entry_rank_of_span (targets : List (Fin 16)) (qs : List QuadForm)
    (gs : List LinVec) {H B : Nat} (hq : qs.length ≤ H)
    (hb : gs.length + qs.length ≤ B) (hnd : NoDup targets)
    (hspan : ∀ idx ∈ targets, Mixed qs gs (cOutIdx idx)) : EntryRank targets H B := by
  obtain ⟨rows,cols,hr,hc,hnr,hnc,hpr,hpc,ht,hg⟩ :=
    loomis_whitney_target_quotient targets qs gs hnd hspan
  exact ⟨qs.length,rows,cols,hq,hr,hc,hnr,hnc,hpr,hpc,ht,by omega⟩

private theorem interval_target_rank {p : Program} {m n final : Mem} {c d cf : Nat}
    (S : Nat) (pre body suffix : List Inst)
    (hp : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c))
    (hb : runOps m c body = some (n,d))
    (ht : runOps n d suffix = some (final,cf))
    (hc : collectOutputs final cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    EntryRank (intervalTargets S p.outputs body suffix)
      (intervalHybrids S m body).length
      ((intervalHybrids S m body).length + (intervalLinears S p.inputs pre body m).length) := by
  obtain ⟨e, gs, qs, he, heq, hbudget, hspan, _⟩ :=
    interval_entry_span S p.inputs pre body hp hb
  obtain ⟨hlen, _, hv⟩ := collectOutputs_props p.outputs hc
  obtain ⟨hlen', hpos, _⟩ := noDup_outputs_of_valid hc
  apply entry_rank_of_span _ qs gs (heq.symm ▸ he) (heq.symm ▸ hbudget)
    (noDup_filter _ (noDup_filter _ (noDup_finList 16)))
  intro idx hi
  obtain ⟨ha, hcharge⟩ := List.mem_filter.mp hi
  have hvalue := hv idx.val (by rw [hlen,expectedMatmulOutputs4_len]; exact idx.isLt)
  rw [runOps_not_dst_eq suffix ht (absent ha)] at hvalue
  rw [← expected_quad idx]
  apply hspan _ _ hvalue
  rcases of_decide_eq_true hcharge with hcheap | hw
  · refine Or.inl ⟨?_,hcheap⟩
    apply hpos
    exact nthDef_mem 0 p.outputs idx.val (by rw [hlen']; exact idx.isLt)
  · exact Or.inr hw

/-- Two after-write cuts give three rank requirements with disjoint
    inventories. A projected operand is charged once per interval. -/
theorem disjoint_entry_ranks {p : Program} {m n final : Mem} {c d cf : Nat}
    (S : Nat) (pre middle suffix : List Inst)
    (hp : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c))
    (hm : runOps m c middle = some (n,d))
    (ht : runOps n d suffix = some (final,cf))
    (hc : collectOutputs final cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    let t₀ := unwrittenOutIdxs p.outputs (middle ++ suffix)
    let t₁ := intervalTargets S p.outputs middle suffix
    let t₂ := intervalTargets S p.outputs suffix []
    let h₁ := (intervalHybrids S m middle).length
    let h₂ := (intervalHybrids S n suffix).length
    let w₀ := prefixInputs S p.inputs pre
    let w₁ := (intervalLinears S p.inputs pre middle m).length
    let w₂ := (intervalLinears S p.inputs (pre ++ middle) suffix n).length
    EntryRank t₀ 0 (S + w₀) ∧ EntryRank t₁ h₁ (h₁ + w₁) ∧ EntryRank t₂ h₂ (h₂ + w₂) := by
  dsimp only
  obtain ⟨gs, hg, hspan⟩ := seg1_dedup_span S p.inputs pre hp
  change gs.length ≤ S + prefixInputs S p.inputs pre at hg
  obtain ⟨hlen, _, hv⟩ := collectOutputs_props p.outputs hc
  have htail := runOps_join hm ht
  refine ⟨?_, interval_target_rank S pre middle suffix hp hm ht hc,
    interval_target_rank S (pre ++ middle) suffix [] (runOps_join hp hm) ht (by simp [runOps]) hc⟩
  apply entry_rank_of_span _ [] gs (Nat.le_refl _) (by simpa using hg)
    (noDup_filter _ (noDup_finList 16))
  intro idx hi
  have hvalue := hv idx.val (by rw [hlen,expectedMatmulOutputs4_len]; exact idx.isLt)
  rw [runOps_not_dst_eq (middle ++ suffix) htail (absent hi)] at hvalue
  rw [← expected_quad idx]
  exact mixed_of_im (hspan _ _ hvalue)

/-- Every pair of distinct permanent-write ordinals has a corresponding
    ordered split, with the boundary writes assigned to the earlier blocks. -/
theorem split_after_permanent_pair (p : Program) {f : Mem} {cf a b : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ 16) :
    ∃ pre middle suffix, p.ops = pre ++ middle ++ suffix ∧
      (unwrittenOutIdxs p.outputs (middle ++ suffix)).length = a ∧
      (unwrittenOutIdxs p.outputs suffix).length = b := by
  obtain ⟨hlen, _, hnd⟩ := noDup_outputs_of_valid hc
  obtain ⟨initial, rest, he, hstart, _⟩ := exists_output_split p hr hc (a-1) (by omega)
  obtain ⟨left, i, tail, he₁, _, ha'⟩ :=
    cut_at hlen hnd (a-1) (by omega) rest (by omega)
  obtain ⟨mid, j, post, he₂, _, hb'⟩ :=
    cut_at hlen hnd (b-1) (by omega) tail (by omega)
  refine ⟨initial ++ left ++ [i],mid ++ [j],post,?_,?_,by omega⟩
  · simp [he, he₁, he₂, List.append_assoc]
  · simpa [← he₂, List.append_assoc, show a-1+1 = a by omega] using ha'

end Matmul4x4.Proofs.TwoFinalCuts
