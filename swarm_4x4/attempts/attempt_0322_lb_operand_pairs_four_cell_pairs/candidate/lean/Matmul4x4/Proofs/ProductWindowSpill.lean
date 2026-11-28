import Matmul4x4.Proofs.CheapScan
import Matmul4x4.Proofs.ResidentCut

namespace Matmul4x4.Proofs.ProductWindowSpill

open Classical Matmul4x4.Spec Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime
open Matmul4x4.Proofs.FourUse Matmul4x4.Proofs.TierDecomp Matmul4x4.Proofs.Pigeonhole
open Matmul4x4.Proofs.CheapScan Matmul4x4.Proofs.CopyCharge Matmul4x4.Proofs.LoomisWhitney

noncomputable def liveLow (S : Nat) (m : Mem) (live : List Nat) : List Nat :=
  (dedupNat live).filter (fun a => decide (S < a ∧ isLowCell m a))

private theorem mem_liveLow {S m live a} :
    a ∈ liveLow S m live ↔ a ∈ live ∧ S < a ∧ isLowCell m a := by
  simp [liveLow, mem_dedupNat]

private theorem liveLow_nodup (S m live) : (liveLow S m live).Nodup :=
  (dedup_nodup live).filter _
where
  dedup_nodup (xs : List Nat) : (dedupNat xs).Nodup := by
    have convert (ys : List Nat) : NoDup ys → ys.Nodup := by
      induction ys with
      | nil => simp
      | cons a ys ih => intro h; exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
    exact convert _ (noDup_dedupNat xs)

private noncomputable def lowSources (S : Nat) (m : Mem) (ss : List Nat) :=
  ss.filter (fun a => match memGet m a with
    | some v => decide (S < a ∧ isLowQ v)
    | none => false)

private theorem mem_lowSources {S m ss a} :
    a ∈ lowSources S m ss ↔
      a ∈ ss ∧ S < a ∧ ∃ v, memGet m a = some v ∧ isLowQ v := by
  unfold lowSources
  cases h : memGet m a <;> simp [h]

private theorem lowSources_length (S : Nat) (m : Mem) (ss : List Nat) :
    (lowSources S m ss).length = readPredCount isLowQ S m ss := by
  induction ss with
  | nil => rfl
  | cons a ss ih =>
    unfold lowSources at ih ⊢
    unfold readPredCount at ih ⊢
    rw [List.filter_cons, sumList_cons, ← ih]
    cases h : memGet m a with
    | none => simp
    | some v =>
      by_cases ha : S < a ∧ isLowQ v <;>
        simp [ha, b2n, Nat.add_comm]

private theorem liveOrRead {m next : Mem} {c c' S : Nat} {i : Inst} {live : List Nat}
    (hs : stepInst m c i = some (next,c')) :
    liveLow S m (stepQLiveExact m next i live) ⊆
      liveLow S next live ++ lowSources S m (instSrcs i) := by
  intro a ha
  obtain ⟨hl, hS, v, hv, hlow⟩ := mem_liveLow.mp ha
  have stay (hlive : a ∈ live) (hne : a ≠ instDst i) :
      a ∈ liveLow S next live ++ lowSources S m (instSrcs i) := by
    apply List.mem_append_left
    exact mem_liveLow.mpr ⟨hlive, hS, v, (stepInst_other_eq hs hne).trans hv, hlow⟩
  have read (hsrc : a ∈ qnzSrcs m (instSrcs i)) :
      a ∈ liveLow S next live ++ lowSources S m (instSrcs i) := by
    apply List.mem_append_right
    exact mem_lowSources.mpr ⟨(List.mem_filter.mp hsrc).1,hS,v,hv,hlow⟩
  cases i with
  | mul d s t =>
    obtain ⟨hin,hne⟩ := List.mem_filter.mp hl
    exact stay hin (of_decide_eq_true hne)
  | copy d s | add d s t | sub d s t =>
    simp only [stepQLiveExact, instDst] at hl
    split at hl
    · split at hl
      · split at hl
        · obtain ⟨hin,hne⟩ := List.mem_filter.mp hl
          exact stay hin (of_decide_eq_true hne)
        · rcases List.mem_append.mp hl with hr | hr
          · exact read hr
          · obtain ⟨hin,hne⟩ := List.mem_filter.mp hr
            exact stay hin (of_decide_eq_true hne)
      · obtain ⟨hin,hne⟩ := List.mem_filter.mp hl
        exact stay hin (of_decide_eq_true hne)
    · rename_i hd
      exact stay hl (fun h => hd (decide_eq_true ((show a = d from h) ▸ hl)))

/-- Count live nonzero product writes to a slow destination. Liveness follows
    the same backwards quadratic trace as the exact endpoint graph. -/
noncomputable def spilledProducts (S : Nat) : Mem → List Inst → List Nat → Nat
  | _, [], _ => 0
  | m, i :: rest, out =>
    match stepInst m 0 i with
    | none => 0
    | some (next, _) =>
      (if S < instDst i then essMulDelta m next (qLiveExactBefore next rest out) i else 0)
      + spilledProducts S next rest out

private theorem spills_trace (S : Nat) (ops : List Inst) {m f : Mem} {c cf : Nat}
    (out : List Nat) (hr : runOps m c ops = some (f, cf))
    (hdeg : ∀ a v, memGet m a = some v → ValidDeg v) :
    (liveLow S m (qLiveExactBefore m ops out)).length + spilledProducts S m ops out ≤
      (liveLow S f out).length + traceCount isLowQ S m ops := by
  induction ops generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl,rfl⟩ := hr
    simp [qLiveExactBefore, spilledProducts, traceCount]
  | cons i rest ih =>
    simp only [runOps] at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some mc =>
      obtain ⟨next, nc⟩ := mc
      rw [hs] at hr
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      have htail := ih hr (stepInst_preserves_validDeg hdeg hs)
      simp only [qLiveExactBefore, spilledProducts, traceCount, hs0]
      let live := qLiveExactBefore next rest out
      have hbase := (liveLow_nodup S m (stepQLiveExact m next i live)).length_le_of_subset
        (liveOrRead (S := S) (live := live) hs)
      rw [List.length_append, lowSources_length] at hbase
      change (liveLow S m (stepQLiveExact m next i live)).length +
        ((if S < instDst i then essMulDelta m next live i else 0) +
          spilledProducts S next rest out) ≤
        (liveLow S f out).length +
          (readPredCount isLowQ S m (instSrcs i) + traceCount isLowQ S next rest)
      by_cases hcount : S < instDst i ∧ essMulDelta m next live i ≠ 0
      · cases i with
        | copy | add | sub => simp [essMulDelta] at hcount
        | mul d s t =>
          obtain ⟨u,v,w,hu,hv,hw,hn⟩ := stepInst_mul_inv hs
          have hd : memGet next d = some w := by rw [hn, memGet_memSet_eq]
          have he : d ∈ live ∧ qOfPoly w ≠ qZero := by
            apply Classical.byContradiction
            intro contra
            simp [essMulDelta, hu, hv, hd, contra] at hcount
          have hS : S < d := hcount.1
          have hq := (polyMulChecked_props (hdeg _ _ hu) (hdeg _ _ hv) hw).2.2.1
          have hdmem : d ∈ liveLow S next live :=
            mem_liveLow.mpr ⟨he.1,hS,w,hd,he.2,by rw [hq]; exact imDimLe_wedge _ _⟩
          have hsub : d :: liveLow S m (stepQLiveExact m next (.mul d s t) live) ⊆
              liveLow S next live := by
            intro a ha
            rcases List.mem_cons.mp ha with rfl | ha
            · exact hdmem
            obtain ⟨hbefore,hTier,z,hz,hlo⟩ := mem_liveLow.mp ha
            obtain ⟨hL,hne⟩ := List.mem_filter.mp hbefore
            exact mem_liveLow.mpr ⟨hL,hTier,z,(stepInst_other_eq hs (of_decide_eq_true hne)).trans hz,hlo⟩
          have hnd : (d :: liveLow S m (stepQLiveExact m next (.mul d s t) live)).Nodup := by
            apply List.nodup_cons.mpr
            refine ⟨?_,liveLow_nodup _ _ _⟩
            intro hm
            have hf := (List.mem_filter.mp (mem_liveLow.mp hm).1).2
            simp [instDst] at hf
          have hlen := hnd.length_le_of_subset hsub
          simp only [List.length_cons] at hlen
          simp only [instDst, ite_eq_left hS, essMulDelta, hu,hv,hd, decide_eq_true he, ite_true]
          change (liveLow S next live).length + _ ≤ _ at htail
          omega
      · have hz : (if S < instDst i then essMulDelta m next live i else 0) = 0 := by
          by_cases hS : S < instDst i
          · rw [ite_eq_left hS]
            exact Classical.byContradiction (fun hn => hcount ⟨hS,hn⟩)
          · simp [hS]
        rw [hz]
        change (liveLow S next live).length + _ ≤ _ at htail
        omega

/-- A low-rank value currently live above the tier and each future live
product write above the tier both need distinct low-rank source reads. -/
theorem suffix_spills_le_reads (S : Nat) (p : Program)
    {m f : Mem} {c cf : Nat} {ops : List Inst}
    (hr : runOps m c ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (hdeg : ∀ a v, memGet m a = some v → ValidDeg v) :
    (liveLow S m (qLiveExactBefore m ops p.outputs)).length +
      spilledProducts S m ops p.outputs ≤ traceCount isLowQ S m ops := by
  obtain ⟨hlen, _, hout⟩ := collectOutputs_props p.outputs hc
  rw [expectedMatmulOutputs4_len] at hlen
  have hfinal : liveLow S f p.outputs = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    obtain ⟨ha,_,v,hm,_,hl⟩ := mem_liveLow.mp ha
    obtain ⟨j,hj,rfl⟩ := exists_nthDef_of_mem 0 p.outputs ha
    have hv' := hout j hj
    rw [hm, Option.some.injEq] at hv'
    subst v
    have hj16 : j < 16 := hlen ▸ hj
    have hidx : j = 4 * (j / 4) + j % 4 := by omega
    have hq : qOfPoly (nthDef [] (expectedMatmulOutputs 4) j) = cOutIdx ⟨j,hj16⟩ := by
      conv => lhs; rw [hidx]
      exact qOfPoly_expected ⟨j/4, by omega⟩ ⟨j%4, by omega⟩
    rw [hq] at hl
    exact cOutIdx_not_imDimLe_7 _ (imDimLe_mono (by decide : 2 ≤ 7) hl)
  simpa [hfinal] using spills_trace S ops p.outputs hr hdeg

theorem program_spills_le_reads (S : Nat) (p : Program) (hv : ValidMatmul4x4 p) :
    let m := List.zip p.inputs (symbolicInputs 4)
    spilledProducts S m p.ops p.outputs ≤ traceCount isLowQ S m p.ops := by
  intro m
  obtain ⟨_,_,_,f,cf,hr,hc⟩ := unpack_valid p hv
  have h := suffix_spills_le_reads S p hr hc
    (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1)
  dsimp only [m]
  omega

private theorem spills_suffix (S : Nat) (pre rest : List Inst) (out : List Nat)
    {m cut : Mem} {c cc : Nat} (hr : runOps m c pre = some (cut,cc)) :
    spilledProducts S cut rest out ≤ spilledProducts S m (pre ++ rest) out := by
  induction pre generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    rw [hr.1, List.nil_append]
    exact Nat.le_refl _
  | cons i pre ih =>
    simp only [runOps] at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some mc =>
      obtain ⟨next,nc⟩ := mc
      rw [hs] at hr
      obtain ⟨_,hs0⟩ := stepInst_zero_of_some hs
      exact Nat.le_trans (ih hr) (by
        simp only [List.cons_append, spilledProducts, hs0]
        omega)

/-- Each window brackets a live product write and has at least S distinct
    operand directions used on both sides. Windows have disjoint instructions. -/
inductive ProductWindows (S : Nat) (out : List Nat) :
    List Mem → Mem → Nat → List Inst → Nat → Prop
  | done (past : List Mem) (m : Mem) (c : Nat) (rest : List Inst) :
      ProductWindows S out past m c rest 0
  | more {past : List Mem} {m beforeWrite cut exit : Mem} {c bc cc ec : Nat}
      {before after rest : List Inst} {d s t : Nat} {v : Poly}
      {xs : List LinVec} {count : Nat}
      (hbefore : runOps m c before = some (beforeWrite,bc))
      (hwrite : stepInst beforeWrite bc (.mul d s t) = some (cut,cc))
      (hvalue : memGet cut d = some v) (hq : isQNonZero v)
      (hlive : d ∈ qLiveExactBefore cut (after ++ rest) out)
      (hafter : runOps cut cc after = some (exit,ec))
      (distinct : xs.Nodup) (full : S ≤ xs.length)
      (crossing : ∀ x ∈ xs,
        (∃ b ∈ operandBoundaries m before, OperandAvailable S b x) ∧
        (∃ b ∈ operandBoundaries cut after, OperandAvailable S b x))
      (next : ProductWindows S out
        (operandHistory (beforeWrite :: operandHistory past m before) cut after)
        exit ec rest count) :
      ProductWindows S out past m c (before ++ (.mul d s t :: (after ++ rest))) (count+1)

/-- Each product window charges either a slow essential product or an
    actual return of a missing direction, including cheap recomputation. -/
theorem ProductWindows.le_spills_add_returns {S : Nat} {out : List Nat}
    {past : List Mem} {m : Mem} {c : Nat} {ops : List Inst} {count : Nat}
    (h : ProductWindows S out past m c ops count) :
    count ≤ spilledProducts S m ops out + operandReturns S past m ops := by
  induction h with
  | done => exact Nat.zero_le _
  | @more past m beforeWrite cut exit c bc cc ec before after rest d s t v xs count
      hbefore hwrite hvalue hq hlive hafter hnd hfull hcross _ ih =>
    obtain ⟨_,hwrite0⟩ := stepInst_zero_of_some hwrite
    have hspill := spills_suffix S before (.mul d s t :: (after ++ rest)) out hbefore
    have htail := spills_suffix S after rest out hafter
    simp only [spilledProducts, hwrite0] at hspill
    rw [operandReturns_append S past before _ hbefore]
    simp only [operandReturns, hwrite0]
    rw [operandReturns_append S (beforeWrite :: operandHistory past m before) after rest hafter]
    by_cases hd : S < d
    · obtain ⟨u,w,z,hu,hw,_,_⟩ := stepInst_mul_inv hwrite
      simp only [instDst, ite_eq_left hd, essMulDelta, hu, hw, hvalue,
        decide_eq_true (show d ∈ qLiveExactBefore cut (after ++ rest) out ∧ qOfPoly v ≠ qZero
          from ⟨hlive,hq⟩), ite_true] at hspill
      omega
    · have hpos := (stepInst_srcs_pos hwrite).1
      have hhist := (operandHistory_contains past before hbefore).2
      have hreturn := occupied_product_return S (beforeWrite :: operandHistory past m before)
        cut after xs hnd hfull ⟨hpos,Nat.le_of_not_gt hd⟩ hvalue hq (by
          intro x hx
          obtain ⟨⟨b,hb,hv⟩,hl⟩ := hcross x hx
          exact ⟨⟨b,List.mem_cons_of_mem _ (List.mem_cons.mpr (hhist b hb)),hv⟩,hl⟩)
      omega

/-- Charge product windows against the same Hall tokens as distinct exact
    operands, plus the available quadratic reads above the tier. -/
theorem valid_program_window_budget (S : Nat) (p : Program) (hv : ValidMatmul4x4 p) :
    let m := List.zip p.inputs (symbolicInputs 4)
    ∀ (xs : List LinVec) (count : Nat), xs.Nodup →
      (∀ x ∈ xs, ∃ w ∈ collectEssMulWedgesExact m p.ops p.outputs, x = w.1 ∨ x = w.2) →
      ProductWindows S p.outputs [] m 0 p.ops count →
      2 * (xs.length + count) + traceAddSubQZero m p.ops ≤
        2 * (S + traceMulQZero S m p.ops + traceNonMulQZero 0 m p.ops +
          cancellationReads m p.ops + traceCount isLowQ S m p.ops) := by
  intro m xs count hnd hxs hw
  obtain ⟨_,_,_,f,cf,hr,_⟩ := unpack_valid p hv
  obtain ⟨cc,hmem,hcost⟩ := hall_cover_returns S p hr
  have hlen := hnd.length_le_of_subset (l₂ := cc) (by
    intro x hx
    obtain ⟨w,hw,he⟩ := hxs x hx
    rcases he with rfl | rfl
    · exact (hmem w hw).1
    · exact (hmem w hw).2)
  have hwindow := hw.le_spills_add_returns
  have hspills := program_spills_le_reads S p hv
  dsimp only [m] at *
  omega

/-- The demand can also be counted at overlapping windows if the Hall budget
    leaves no returns at all. -/
def FullCrossing (S : Nat) (past : List Mem) (cut : Mem) (rest : List Inst) : Prop :=
  ∃ xs : List LinVec, xs.Nodup ∧ S ≤ xs.length ∧
    ∀ x ∈ xs,
      (∃ b ∈ cut :: past, OperandAvailable S b x) ∧
      (∃ b ∈ operandBoundaries cut rest, OperandAvailable S b x)

noncomputable def pressuredProducts (S : Nat) : List Mem → Mem → List Inst → List Nat → Nat
  | _, _, [], _ => 0
  | past, m, i :: rest, out =>
    match stepInst m 0 i with
    | none => 0
    | some (cut, _) =>
      (if FullCrossing S (m :: past) cut rest
        then essMulDelta m cut (qLiveExactBefore cut rest out) i else 0)
      + pressuredProducts S (m :: past) cut rest out

theorem pressuredProducts_le_spills (S : Nat) (ops : List Inst) (past : List Mem)
    (m : Mem) (out : List Nat) (hz : operandReturns S past m ops = 0) :
    pressuredProducts S past m ops out ≤ spilledProducts S m ops out := by
  induction ops generalizing m past with
  | nil => exact Nat.zero_le _
  | cons i rest ih =>
    cases hs : stepInst m 0 i with
    | none => simp [pressuredProducts, spilledProducts, hs]
    | some mc =>
      obtain ⟨cut,cc⟩ := mc
      simp only [operandReturns, hs] at hz
      have htail : operandReturns S (m :: past) cut rest = 0 := by omega
      have hle := ih (m :: past) cut htail
      simp only [pressuredProducts, spilledProducts, hs]
      by_cases hhi : S < instDst i
      · rw [ite_eq_left hhi]
        split <;> omega
      · have hhead : (if FullCrossing S (m :: past) cut rest then
            essMulDelta m cut (qLiveExactBefore cut rest out) i else 0) = 0 := by
          split
          · rename_i hc
            cases i with
            | copy | add | sub => rfl
            | mul d s t =>
              obtain ⟨u,v,w,hu,hv,_,hmem⟩ := stepInst_mul_inv hs
              have hd : memGet cut d = some w := by rw [hmem, memGet_memSet_eq]
              by_cases hq : isQNonZero w
              · obtain ⟨xs,hnd,hfull,hx⟩ := hc
                have hpos : 0 < d := (stepInst_srcs_pos hs).1
                have hcheap : d ≤ S := Nat.le_of_not_gt hhi
                have hret := occupied_product_return S (m :: past) cut rest xs hnd hfull
                  ⟨hpos,hcheap⟩ hd hq hx
                omega
              · have hqz : qOfPoly w = qZero := Classical.byContradiction hq
                simp [essMulDelta, hu,hv,hd,hqz]
          · rfl
        rw [hhead, ite_eq_right hhi]
        simpa using hle

/-- Saturating the operand cover leaves no recomputation or reload credits.
    Every overlapping fifth obligation then needs a distinct slow quadratic read. -/
theorem valid_program_saturated_budget (S : Nat) (p : Program) (hv : ValidMatmul4x4 p) :
    let m := List.zip p.inputs (symbolicInputs 4)
    ∀ (xs : List LinVec), xs.Nodup →
      (∀ x ∈ xs, ∃ w ∈ collectEssMulWedgesExact m p.ops p.outputs, x = w.1 ∨ x = w.2) →
      2 * (S + traceMulQZero S m p.ops + traceNonMulQZero 0 m p.ops +
        cancellationReads m p.ops) ≤ 2 * xs.length + traceAddSubQZero m p.ops →
      pressuredProducts S [] m p.ops p.outputs ≤ traceCount isLowQ S m p.ops := by
  intro m xs hnd hxs hsat
  obtain ⟨_,_,_,f,cf,hr,_⟩ := unpack_valid p hv
  obtain ⟨cc,hmem,hcost⟩ := hall_cover_returns S p hr
  have hlen := hnd.length_le_of_subset (l₂ := cc) (by
    intro x hx
    obtain ⟨w,hw,he⟩ := hxs x hx
    rcases he with rfl | rfl
    · exact (hmem w hw).1
    · exact (hmem w hw).2)
  have hzero : operandReturns S [] m p.ops = 0 := by dsimp only [m] at *; omega
  exact Nat.le_trans (pressuredProducts_le_spills S p.ops [] m p.outputs hzero)
    (program_spills_le_reads S p hv)

private theorem read_rank_split (S : Nat) (m : Mem) (src : List Nat) :
    readPredCount isLowQ S m src + readPredCount isHighQ S m src ≤
      readPredCount isQNonZero S m src := by
  induction src with
  | nil => exact Nat.zero_le _
  | cons a src ih =>
    simp only [readPredCount, sumList_cons]
    unfold readPredCount at ih
    cases hv : memGet m a with
    | none => simpa using ih
    | some v =>
      dsimp only []
      by_cases ha : S < a
      · by_cases hq : qOfPoly v = qZero
        · have hdim : ImDimLe (qOfPoly v) 2 := by rw [hq]; exact imDimLe_mono (by decide) imDimLe_zero
          rw [b2n_decide_neg (show ¬ (S < a ∧ isLowQ v) from fun h => h.2.1 hq),
            b2n_decide_neg (show ¬ (S < a ∧ isHighQ v) from fun h => h.2 hdim),
            b2n_decide_neg (show ¬ (S < a ∧ isQNonZero v) from fun h => h.2 hq)]
          omega
        · rw [b2n_decide_pos (show S < a ∧ isQNonZero v from ⟨ha,hq⟩)]
          by_cases hdim : ImDimLe (qOfPoly v) 2
          · rw [b2n_decide_pos (show S < a ∧ isLowQ v from ⟨ha,hq,hdim⟩),
              b2n_decide_neg (show ¬ (S < a ∧ isHighQ v) from fun h => h.2 hdim)]
            omega
          · rw [b2n_decide_neg (show ¬ (S < a ∧ isLowQ v) from fun h => hdim h.2.2),
              b2n_decide_pos (show S < a ∧ isHighQ v from ⟨ha,hdim⟩)]
            omega
      · simpa [ha,b2n] using ih

private theorem trace_rank_split (S : Nat) (m : Mem) (ops : List Inst) :
    traceCount isLowQ S m ops + traceCount isHighQ S m ops ≤
      traceCount isQNonZero S m ops := by
  induction ops generalizing m with
  | nil => exact Nat.zero_le _
  | cons i ops ih =>
    have h := read_rank_split S m (instSrcs i)
    simp only [traceCount]
    cases hs : stepInst m 0 i with
    | none => simpa using h
    | some mc =>
      obtain ⟨next,c⟩ := mc
      have hnext := ih next
      dsimp only []
      omega

/-- A weak cheap cell reserves one suffix import. Live slow low-rank
values at the cut and future slow product writes use only the remaining
quadratic reads. -/
theorem suffix_spills_reserving_import (p : Program) {m f : Mem} {c cf : Nat}
    {ops : List Inst} (hr : runOps m c ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (he : exitReadsAbove 4 p = 12)
    (hdeg : ∀ a v, memGet m a = some v → ValidDeg v)
    {d k : Nat} (hd1 : 1 ≤ d) (hd4 : d ≤ 4)
    (hsmall : ImDimLe (qOfPoly ((memGet m d).getD [])) k)
    (hbudget : max 2 k + 2 * traceCount isQNonZero 4 m ops ≤ 7) :
    (liveLow 4 m (qLiveExactBefore m ops p.outputs)).length +
        spilledProducts 4 m ops p.outputs + 1 ≤ traceCount isQNonZero 4 m ops := by
  have hlo := suffix_spills_le_reads 4 p hr hc hdeg
  have hhi := ResidentCut.suffix_requires_high_import p hr hc he hdeg hd1 hd4 hsmall hbudget
  have hsum := trace_rank_split 4 m ops
  omega

/-- At a cheap product write with four crossing operand intervals, a missing
operand must return and a high-rank import is still required in the suffix.
The return counts a reload or an actual recomputation in the same way. -/
theorem cheap_product_cut_charges_return_and_import (p : Program) {m cut f : Mem}
    {c cc cf d s t : Nat} {tail : List Inst} {past : List Mem} {xs : List LinVec}
    {v : Poly} (hs : stepInst m c (.mul d s t) = some (cut,cc))
    (hrest : runOps cut cc tail = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (hdeg : ∀ a w, memGet m a = some w → ValidDeg w)
    (he : exitReadsAbove 4 p = 12)
    (hd : d ≤ 4) (hv : memGet cut d = some v) (hvq : isQNonZero v)
    (hq : traceCount isQNonZero 4 cut tail ≤ 2)
    (hnd : xs.Nodup) (hfull : 4 ≤ xs.length)
    (hcross : ∀ x ∈ xs,
      (∃ b ∈ cut :: m :: past, OperandAvailable 4 b x) ∧
      (∃ b ∈ operandBoundaries cut tail, OperandAvailable 4 b x)) :
    1 ≤ operandReturns 4 (m :: past) cut tail ∧ 1 ≤ traceCount isHighQ 4 cut tail := by
  have hdpos : 1 ≤ d := (stepInst_srcs_pos hs).1
  refine ⟨occupied_product_return 4 (m :: past) cut tail xs hnd hfull
    ⟨hdpos,hd⟩ hv hvq hcross, ?_⟩
  apply ResidentCut.suffix_requires_high_import p hrest hc he
    (stepInst_preserves_validDeg hdeg hs) hdpos hd (k := 2) ?_ (by simp; omega)
  obtain ⟨u,w,z,hu,hw,hprod,hset⟩ := stepInst_mul_inv hs
  rw [hset, memGet_memSet_eq, Option.getD_some,
    (polyMulChecked_props (hdeg _ _ hu) (hdeg _ _ hw) hprod).2.2.1]
  exact imDimLe_wedge _ _

/-- With four cheap outputs and at most two slow quadratic reads, reserve one
of those reads for a high-rank import. Disjoint pressured windows use only the
remaining low-rank reads or Hall credits for actual returns. -/
theorem valid_program_window_budget_reserving_import (p : Program) (hv : ValidMatmul4x4 p)
    (he : exitReadsAbove 4 p = 12)
    (hq : traceCount isQNonZero 4 (List.zip p.inputs (symbolicInputs 4)) p.ops ≤ 2) :
    let m := List.zip p.inputs (symbolicInputs 4)
    ∀ (xs : List LinVec) (count : Nat), xs.Nodup →
      (∀ x ∈ xs, ∃ w ∈ collectEssMulWedgesExact m p.ops p.outputs, x = w.1 ∨ x = w.2) →
      ProductWindows 4 p.outputs [] m 0 p.ops count →
      2 * (xs.length + count + 1) + traceAddSubQZero m p.ops ≤
        2 * (4 + traceMulQZero 4 m p.ops + traceNonMulQZero 0 m p.ops +
          cancellationReads m p.ops + traceCount isQNonZero 4 m p.ops) := by
  intro m xs count hnd hxs hw
  have hwindow := valid_program_window_budget 4 p hv xs count hnd hxs hw
  have hhigh := ResidentCut.two_imports_require_high p hv he hq
  have hsplit := trace_rank_split 4 m p.ops
  dsimp only [m] at *
  omega

/-- When all Hall credits are already used for distinct operands, even
overlapping pressured product windows must use a separate low-rank read
per product. One of the two slow quadratic reads is unavailable to them. -/
theorem valid_program_saturated_budget_reserving_import (p : Program) (hv : ValidMatmul4x4 p)
    (he : exitReadsAbove 4 p = 12)
    (hq : traceCount isQNonZero 4 (List.zip p.inputs (symbolicInputs 4)) p.ops ≤ 2) :
    let m := List.zip p.inputs (symbolicInputs 4)
    ∀ (xs : List LinVec), xs.Nodup →
      (∀ x ∈ xs, ∃ w ∈ collectEssMulWedgesExact m p.ops p.outputs, x = w.1 ∨ x = w.2) →
      2 * (4 + traceMulQZero 4 m p.ops + traceNonMulQZero 0 m p.ops +
        cancellationReads m p.ops) ≤ 2 * xs.length + traceAddSubQZero m p.ops →
      pressuredProducts 4 [] m p.ops p.outputs + 1 ≤ traceCount isQNonZero 4 m p.ops := by
  intro m xs hnd hxs hsat
  have hwindow := valid_program_saturated_budget 4 p hv xs hnd hxs hsat
  have hhigh := ResidentCut.two_imports_require_high p hv he hq
  have hsplit := trace_rank_split 4 m p.ops
  dsimp only [m] at *
  omega

private theorem read_high_pos {S : Nat} {m : Mem} {src : List Nat} {a : Nat} {v : Poly}
    (h : a ∈ src) (ha : S < a) (hv : memGet m a = some v) (hh : isHighQ v) :
    1 ≤ readPredCount isHighQ S m src := by
  induction src with
  | nil => simp at h
  | cons b src ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp only [readPredCount, sumList_cons, hv, b2n_decide_pos (show S < a ∧ isHighQ v from ⟨ha, hh⟩)]
      omega
    · have hp := ih h
      unfold readPredCount at hp ⊢
      simp only [sumList_cons]
      omega

/-- With four cheap outputs, the sole slow quadratic source is high rank,
    so it cannot be the read back of an essential product. -/
theorem one_quadratic_read_no_spills (p : Program) (hv : ValidMatmul4x4 p)
    (he : exitReadsAbove 4 p = 12)
    (hq : traceCount isQNonZero 4 (List.zip p.inputs (symbolicInputs 4)) p.ops = 1) :
    traceCount isLowQ 4 (List.zip p.inputs (symbolicInputs 4)) p.ops = 0 := by
  obtain ⟨_,_,_,f,cf,hr,hc⟩ := unpack_valid p hv
  obtain ⟨pre,reader,tail,mid,mc,heq,hpre,hpre0,hread⟩ :=
    ResidentCut.locate_quadratic_read hr hq
  rw [heq] at hr hq ⊢
  obtain ⟨mid',mc',hpre',hrest⟩ := runOps_append pre (reader :: tail) hr
  rw [hpre] at hpre'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hpre')
  have hsum := traceCount_append isQNonZero 4 _ _ hpre hrest
  have hrest1 : traceCount isQNonZero 4 mid (reader :: tail) = 1 := by omega
  obtain ⟨_,_,_,_,_,a,v,ha,hgt,hv,hrank⟩ :=
    ResidentCut.unique_quadratic_reader_fills_cheap p hc he hpre hrest hpre0 hrest1 hread
  have hh : isHighQ v := fun hh => hrank (imDimLe_mono (by decide : 2 ≤ 5) hh)
  have hhit := read_high_pos ha hgt hv hh
  have hhi := traceCount_append isHighQ 4 _ _ hpre hrest
  have htail : 1 ≤ traceCount isHighQ 4 mid (reader :: tail) := by
    simp only [traceCount]
    omega
  have hsplit := trace_rank_split 4 (List.zip p.inputs (symbolicInputs 4)) (pre ++ reader :: tail)
  omega

end Matmul4x4.Proofs.ProductWindowSpill
