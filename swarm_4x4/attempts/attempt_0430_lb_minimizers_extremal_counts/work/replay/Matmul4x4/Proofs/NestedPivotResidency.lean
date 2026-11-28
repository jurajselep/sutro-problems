import Matmul4x4.Proofs.EvictionCharge

namespace Matmul4x4.Proofs.NestedPivotResidency

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.CutwidthM1
open Matmul4x4.Proofs.FourUse Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.DependencyPaths Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.LoomisWhitney

def permanent (post : List Inst) (outs : List Nat) : List Nat :=
  outs.filter (fun a => decide (a ∉ post.map instDst))

noncomputable def operands (post : List Inst) (outs : List Nat) : List Nat :=
  (liveTau post outs).filter (fun a => decide (a ∉ permanent post outs))

def count (keep : Nat → Bool) (xs : List Nat) : Nat :=
  (xs.filter keep).length

def low (a : Nat) : Bool := decide (1 ≤ a ∧ a ≤ 4)
def middle (a : Nat) : Bool := decide (5 ≤ a ∧ a ≤ 9)

private theorem count_le {xs ys : List Nat} (keep : Nat → Bool)
    (nd : NoDup xs) (sub : xs ⊆ ys) : count keep xs ≤ count keep ys := by
  apply Nat.le_trans (m := count keep (dedupNat ys))
  · apply noDup_sublist_le 0 (noDup_filter _ nd)
    intro a ha
    obtain ⟨hx, hk⟩ := List.mem_filter.mp ha
    exact List.mem_filter.mpr ⟨(mem_dedupNat _).mpr (sub hx), hk⟩
  · apply noDup_sublist_le 0 (noDup_filter _ (noDup_dedupNat _))
    intro a ha
    obtain ⟨hx, hk⟩ := List.mem_filter.mp ha
    exact List.mem_filter.mpr ⟨(mem_dedupNat _).mp hx, hk⟩

private theorem count_append (keep : Nat → Bool) (xs ys : List Nat) :
    count keep (xs ++ ys) = count keep xs + count keep ys := by
  simp [count]

private theorem perm_live {a : Nat} {post : List Inst} {outs : List Nat}
    (ha : a ∈ permanent post outs) : a ∈ liveTau post outs :=
  (mem_dedupNat _).mpr (List.mem_append_right _ ha)

private theorem operand_read {a : Nat} {post : List Inst} {outs : List Nat}
    (ha : a ∈ operands post outs) : a ∈ readBeforeWrite post := by
  obtain ⟨hl, hn⟩ := List.mem_filter.mp ha
  exact (List.mem_append.mp ((mem_dedupNat _).mp hl)).elim id
    (fun hp => False.elim (of_decide_eq_true hn hp))

theorem live_partition (keep : Nat → Bool) (post : List Inst) (outs : List Nat)
    (nd : NoDup outs) :
    count keep (liveTau post outs) = count keep (permanent post outs) +
      count keep (operands post outs) := by
  let live := liveTau post outs
  let final := permanent post outs
  let test := fun a => decide (a ∈ final)
  have part := filter_partition_length test (fun a => decide (a ∉ final))
    (live.filter keep) (by intro a _; by_cases h : a ∈ final <;> simp [test, h])
  have eqFinal : ((live.filter keep).filter test).length = count keep final := by
    apply Nat.le_antisymm
    · apply noDup_sublist_le 0 (noDup_filter _ (noDup_filter _ (noDup_dedupNat _)))
      intro a ha
      obtain ⟨hk, hf⟩ := List.mem_filter.mp ha
      exact List.mem_filter.mpr ⟨of_decide_eq_true hf, (List.mem_filter.mp hk).2⟩
    · apply noDup_sublist_le 0 (noDup_filter _ (noDup_filter _ nd))
      intro a ha
      obtain ⟨hf, hk⟩ := List.mem_filter.mp ha
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨perm_live hf, hk⟩, decide_eq_true hf⟩
  change count keep live = _
  unfold count
  rw [eqFinal] at part
  simpa only [count, operands, List.filter_filter, Bool.and_comm] using part

private theorem cap (lo hi : Nat) (xs : List Nat) (nd : NoDup xs) :
    count (fun a => decide (lo ≤ a ∧ a < hi)) xs ≤ hi - lo := by
  let band := xs.filter (fun a => decide (lo ≤ a ∧ a < hi))
  change band.length ≤ hi - lo
  have inBand (i : Nat) (h : i < band.length) : lo ≤ nthDef 0 band i ∧ nthDef 0 band i < hi :=
    of_decide_eq_true (List.mem_filter.mp (nthDef_mem 0 band i h)).2
  apply inj_le (hi - lo) band.length (fun i => nthDef 0 band i - lo)
  · intro i hi'
    have h := inBand i hi'
    omega
  · intro i j hi' hj' eq
    have h₁ := inBand i hi'
    have h₂ := inBand j hj'
    exact nthDef_inj_of_noDup 0 band (noDup_filter _ nd) i j hi' hj' (by omega)

private theorem pivot_is_read (p : Program) {i : Inst} {tail : List Inst}
    {m next f : Mem} {c cn cf : Nat}
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hs : stepInst m c i = some (next,cn))
    (ht : runOps next cn tail = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (hm : isMulInst i = true) (hl : instDst i ∈ liveAt tail p.outputs) :
    instDst i ∈ readBeforeWrite tail := by
  rcases List.mem_append.mp hl with hread | hfinal
  · exact hread
  obtain ⟨ho, hn⟩ := List.mem_filter.mp hfinal
  obtain ⟨j,hj,haddr⟩ := exists_nthDef_of_mem 0 p.outputs ho
  obtain ⟨hlen,_,hget⟩ := collectOutputs_props p.outputs hc
  rw [expectedMatmulOutputs4_len] at hlen
  let idx : Fin 16 := ⟨j, by omega⟩
  have hv := hget j hj
  rw [haddr, runOps_not_dst_eq tail ht (of_decide_eq_true hn)] at hv
  have heq : qOfPoly (nthDef [] (expectedMatmulOutputs 4) j) = cOutIdx idx := by
    let row : Fin 4 := ⟨j / 4, by omega⟩
    let col : Fin 4 := ⟨j % 4, by omega⟩
    have he : 4 * row.val + col.val = j := by dsimp [row, col]; omega
    simp only [cOutIdx, idx]
    change _ = cOut row col
    simpa only [he] using qOfPoly_expected row col
  cases i with
  | copy | add | sub => contradiction
  | mul d s t =>
    obtain ⟨u,w,v,hu,hw,hprod,rfl⟩ := stepInst_mul_inv hs
    simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
    have hq := (polyMulChecked_props (hd _ _ hu) (hd _ _ hw) hprod).2.2.1
    rw [hv, heq] at hq
    exact False.elim (cOutIdx_not_imDimLe_7 idx (hq ▸ imDimLe_mono (by decide) (imDimLe_wedge _ _)))

private theorem noDup_of_nodup {xs : List Nat} (h : xs.Nodup) : NoDup xs := by
  induction xs with
  | nil => exact trivial
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp h
    exact ⟨ha, ih ht⟩

private theorem filled (lo width : Nat) (xs : List Nat) (nd : NoDup xs)
    (hfill : ∀ a, lo ≤ a → a < lo + width → a ∈ xs) :
    count (fun a => decide (lo ≤ a ∧ a < lo + width)) xs = width := by
  let keep := fun a => decide (lo ≤ a ∧ a < lo + width)
  let band := List.range' lo width
  have hmem (a : Nat) (h : a ∈ band) : lo ≤ a ∧ a < lo + width := by
    obtain ⟨i, hi, he⟩ := List.mem_range'.mp h
    omega
  have hsub : band ⊆ xs := fun a h => hfill a (hmem a h).1 (hmem a h).2
  have lower := count_le keep (noDup_of_nodup List.nodup_range') hsub
  have hfilter : band.filter keep = band :=
    List.filter_eq_self.mpr (fun a h => decide_eq_true (hmem a h))
  change (band.filter keep).length ≤ _ at lower
  rw [hfilter, List.length_range'] at lower
  have upper := cap lo (lo + width) xs nd
  have hupper : count keep xs ≤ width := by simpa [keep] using upper
  exact Nat.le_antisymm hupper lower

open Matmul4x4.Proofs.EvictionCharge

private theorem quadResident_iff (m : Mem) (a : Nat) :
    quadResident m a = true ↔ qOfPoly ((memGet m a).getD []) ≠ qZero := by
  simp [quadResident]

/-- These counts use actual read ports, including repeated reads of one address. -/
noncomputable def quadReads (m : Mem) : List Inst → List Nat
  | [] => []
  | i :: tail => match stepInst m 0 i with
    | none => []
    | some (next, _) => (instSrcs i).filter (quadResident m) ++ quadReads next tail

private theorem quadReads_cons {m next : Mem} {i : Inst} {c cn : Nat}
    (step : stepInst m c i = some (next,cn)) (tail : List Inst) :
    quadReads m (i :: tail) =
      (instSrcs i).filter (quadResident m) ++ quadReads next tail := by
  obtain ⟨_, h⟩ := stepInst_zero_of_some step
  simp [quadReads,h]

private theorem quadReads_append {m n : Mem} {c cn : Nat} {a : List Inst}
    (run : runOps m c a = some (n,cn)) (b : List Inst) :
    quadReads m (a ++ b) = quadReads m a ++ quadReads n b := by
  induction a generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    rfl
  | cons i a ih =>
    simp only [runOps] at run
    cases hs : stepInst m c i with
    | none => simp [hs] at run
    | some st =>
      obtain ⟨next, cost⟩ := st
      rw [hs] at run
      rw [List.cons_append, quadReads_cons hs, quadReads_cons hs, ih run, List.append_assoc]

private theorem before_overwrite_quad {m f : Mem} {c cf : Nat} {ops : List Inst}
    (run : runOps m c ops = some (f,cf)) {a : Nat}
    (ha : a ∈ readBeforeWrite ops) (hq : quadResident m a = true) :
    a ∈ quadReads m ops := by
  induction ops generalizing m c with
  | nil => simp [readBeforeWrite] at ha
  | cons i tail ih =>
    simp only [runOps] at run
    cases hs : stepInst m c i with
    | none => simp [hs] at run
    | some st =>
      obtain ⟨next, cn⟩ := st
      rw [hs] at run
      rw [quadReads_cons hs]
      rcases List.mem_append.mp ha with hsrc | htail
      · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hsrc,hq⟩)
      · obtain ⟨hr, hne⟩ := List.mem_filter.mp htail
        have he : memGet next a = memGet m a := stepInst_other_eq hs (of_decide_eq_true hne)
        exact List.mem_append_right _ (ih run hr (by simpa only [quadResident_iff, he] using hq))

private theorem pivot_linear_sources {m n : Mem} {c cn : Nat} {i : Inst}
    (step : stepInst m c i = some (n,cn)) (mul : isMulInst i = true)
    (deg : ∀ a v, memGet m a = some v → ValidDeg v)
    (quad : quadResident n (instDst i) = true) :
    (instSrcs i).length = 2 ∧ NoDup (instSrcs i) ∧
      ∀ a ∈ instSrcs i, quadResident m a = false := by
  cases i with
  | copy | add | sub => contradiction
  | mul d a b =>
    obtain ⟨v,w,r,hv,hw,hr,rfl⟩ := stepInst_mul_inv step
    have q : qOfPoly r ≠ qZero := by
      simpa only [quadResident_iff, instDst, memGet_memSet_eq, Option.getD_some] using quad
    obtain ⟨_,_,wed,hpure⟩ := polyMulChecked_props (deg _ _ hv) (deg _ _ hw) hr
    have ne : a ≠ b := by
      intro e
      subst b
      rw [hv,Option.some.injEq] at hw
      subst w
      exact q (by rw [wed,wedge_self])
    obtain ⟨qv,qw⟩ := hpure q
    refine ⟨rfl, ⟨by simpa using ne, by simp [NoDup]⟩, ?_⟩
    intro x hx
    simp only [instSrcs,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · simp [quadResident,hv,qv]
    · simp [quadResident,hw,qw]

private theorem permanent_quad (p : Program) {m f : Mem} {c cf : Nat} {post : List Inst}
    (run : runOps m c post = some (f,cf))
    (col : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    {a : Nat} (ha : a ∈ permanent post p.outputs) :
    quadResident m a = true := by
  obtain ⟨hout, hn⟩ := List.mem_filter.mp ha
  obtain ⟨j,hj,had⟩ := exists_nthDef_of_mem 0 p.outputs hout
  obtain ⟨hlen,_,hget⟩ := collectOutputs_props p.outputs col
  rw [expectedMatmulOutputs4_len] at hlen
  let idx : Fin 16 := ⟨j, by omega⟩
  let row : Fin 4 := ⟨j / 4, by omega⟩
  let ccol : Fin 4 := ⟨j % 4, by omega⟩
  have hindex : 4 * row.val + ccol.val = j := by dsimp [row,ccol]; omega
  have hv := hget j hj
  rw [had, runOps_not_dst_eq post run (of_decide_eq_true hn)] at hv
  have eq : qOfPoly (nthDef [] (expectedMatmulOutputs 4) j) = cOutIdx idx := by
    change _ = cOut row ccol
    simpa only [hindex] using qOfPoly_expected row ccol
  have neq : cOutIdx idx ≠ qZero := by
    intro he
    exact cOutIdx_not_imDimLe_7 idx (he ▸ imDimLe_mono (by decide) imDimLe_zero)
  simp [quadResident,hv,eq,neq]

private theorem noDup_join {xs ys : List Nat} (a : NoDup xs) (b : NoDup ys)
    (disjoint : ∀ t ∈ xs, t ∉ ys) : NoDup (xs ++ ys) := by
  induction xs with
  | nil => exact b
  | cons x xs ih =>
    refine ⟨?_, ih a.2 (fun t ht => disjoint t (List.Mem.tail _ ht))⟩
    intro h
    exact (List.mem_append.mp h).elim a.1 (disjoint x (List.Mem.head _))

/-- One cut supplies both bands' permanent-output, quadratic-operand and
pivot-source counts. The new quadratic version pays its own read. -/
theorem tight_typed_nested_cut (p : Program) (valid : ValidMatmul4x4 p)
    (budget : opsReadsAbove 25 p + exitReadsAbove 25 p ≤ 10) :
    ∃ pre i tail m c, p.ops = pre ++ i :: tail ∧
      runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c) ∧
      let final := permanent (i :: tail) p.outputs
      let need := operands (i :: tail) p.outputs
      let z := need.filter (quadResident m)
      (instSrcs i).length = 2 ∧
      3 ≤ final.length + z.length ∧
      count low final + count low need = 4 ∧
      count middle final + count middle need = 5 ∧
      count low final + count low z + count low (instSrcs i) ≤ 4 ∧
      count middle final + count middle z + count middle (instSrcs i) ≤ 5 ∧
      count low final + count low z + count low (instSrcs i) +
        count middle final + count middle z + count middle (instSrcs i) ≤ 9 ∧
      ∀ keep : Nat → Bool,
        count keep (quadReads (List.zip p.inputs (symbolicInputs 4)) pre) +
        count keep z + (if keep (instDst i) then 1 else 0) ≤
          count keep (quadReads (List.zip p.inputs (symbolicInputs 4)) p.ops) := by
  classical
  obtain ⟨pre,i,tail,m,c,next,cn,f,cf,splitOps,hr,hs,ht,_,_,_,_,hm,old,_,live,fill,_,_,
    hz,hseed,_⟩ := tight_boundary p valid 25 (by decide) (by omega)
  obtain ⟨_,_,_,f',cf',hr',col'⟩ := unpack_valid p valid
  rw [splitOps] at hr'
  obtain ⟨m',c',hp',ht'⟩ := runOps_append pre (i :: tail) hr'
  rw [hr] at hp'
  cases hp'
  simp only [runOps, hs, ht, Option.some.injEq, Prod.mk.injEq] at ht'
  obtain ⟨rfl,rfl⟩ := ht'
  obtain ⟨_,_,nd⟩ := noDup_outputs_of_valid col'
  have deg := runOps_preserves_validDeg pre hr
    (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1)
  have hpost : runOps m c (i :: tail) = some (f,cf) := by
    simpa only [runOps, hs] using ht
  obtain ⟨two, ndsrc, hsrc⟩ := pivot_linear_sources hs hm deg hseed
  let final := permanent (i :: tail) p.outputs
  let need := operands (i :: tail) p.outputs
  let z := need.filter (quadResident m)
  have srcNeed : instSrcs i ⊆ need := by
    intro a ha
    have notFinal : a ∉ final := by
      intro hp
      have h := permanent_quad p hpost col' hp
      rw [hsrc a ha] at h
      contradiction
    exact List.mem_filter.mpr
      ⟨(mem_dedupNat _).mpr (mem_liveAt_of_src _ _ ha),decide_eq_true notFinal⟩
  have subset : instSrcs i ++ z ⊆ need := by
    intro a ha
    exact (List.mem_append.mp ha).elim (fun h => srcNeed h) (fun h => (List.mem_filter.mp h).1)
  have ndneed : NoDup need := noDup_filter _ (noDup_dedupNat _)
  have ndjoin : NoDup (instSrcs i ++ z) := noDup_join ndsrc (noDup_filter _ ndneed)
    (by intro a ha hz'; have hq := (List.mem_filter.mp hz').2; rw [hsrc a ha] at hq; contradiction)
  have zcap (keep : Nat → Bool) :
      count keep z + count keep (instSrcs i) ≤ count keep need := by
    have h := count_le keep ndjoin subset
    rw [count_append] at h
    omega
  have zrank : 3 ≤ final.length + z.length := by
    have part := live_partition (quadResident m) (i :: tail) p.outputs nd
    have hle := List.length_filter_le (p := quadResident m) final
    change count (quadResident m) (liveTau (i :: tail) p.outputs) =
      count (quadResident m) final + z.length at part
    change count (quadResident m) final ≤ final.length at hle
    change 3 ≤ count (quadResident m) (liveTau (i :: tail) p.outputs) at hz
    omega
  have hfill (a : Nat) (h₁ : 1 ≤ a) (h₂ : a ≤ 25) : a ∈ liveTau (i :: tail) p.outputs :=
    (mem_dedupNat _).mpr (fill a h₁ h₂)
  have hlow : count low final + count low need = 4 := by
    rw [← live_partition low _ _ nd]
    unfold low
    have h := filled 1 4 (liveTau (i :: tail) p.outputs) (noDup_dedupNat _)
      (fun a ha hb => hfill a ha (by omega))
    simpa only [low, show ∀ a : Nat, (1 ≤ a ∧ a < 1 + 4) ↔ (1 ≤ a ∧ a ≤ 4) by omega] using h
  have hmid : count middle final + count middle need = 5 := by
    rw [← live_partition middle _ _ nd]
    unfold middle
    have h := filled 5 5 (liveTau (i :: tail) p.outputs) (noDup_dedupNat _)
      (fun a ha hb => hfill a (by omega) (by omega))
    simpa only [middle, show ∀ a : Nat, (5 ≤ a ∧ a < 5 + 5) ↔ (5 ≤ a ∧ a ≤ 9) by omega] using h
  have xlow := zcap low
  have xmid := zcap middle
  have lc : count low final + count low z + count low (instSrcs i) ≤ 4 := by omega
  have mc : count middle final + count middle z + count middle (instSrcs i) ≤ 5 := by omega
  have sumc : count low final + count low z + count low (instSrcs i) +
      count middle final + count middle z + count middle (instSrcs i) ≤ 9 := by omega
  refine ⟨pre,i,tail,m,c,splitOps,hr,two,zrank,hlow,hmid,lc,mc,sumc,?_⟩
  intro keep
  change count keep (quadReads (List.zip p.inputs (symbolicInputs 4)) pre) +
      count keep z + (if keep (instDst i) then 1 else 0) ≤
      count keep (quadReads (List.zip p.inputs (symbolicInputs 4)) p.ops)
  have dstRead := pivot_is_read p deg hs ht col' hm live
  have dstPort := before_overwrite_quad ht dstRead hseed
  have dstNo : instDst i ∉ z := by
    intro h
    have hq := (List.mem_filter.mp h).2
    rw [hsrc _ old] at hq
    contradiction
  have zs : z ⊆ quadReads next tail := by
    intro a ha
    obtain ⟨hn,hq⟩ := List.mem_filter.mp ha
    have ne : a ≠ instDst i := fun h => dstNo (h ▸ ha)
    have hin := operand_read hn
    rcases List.mem_append.mp hin with h | h
    · rw [hsrc _ h] at hq
      contradiction
    · have he := stepInst_other_eq hs ne
      exact before_overwrite_quad ht (List.mem_filter.mp h).1
        (by simpa only [quadResident_iff, he] using hq)
  have hd := count_le keep (xs := instDst i :: z) (ys := quadReads next tail)
    ⟨dstNo,noDup_filter _ ndneed⟩ (by
      intro a ha
      exact (List.mem_cons.mp ha).elim (fun h => h.symm ▸ dstPort) (fun h => zs h))
  have hd' : count keep z + (if keep (instDst i) then 1 else 0) ≤
      count keep (quadReads next tail) := by
    cases he : keep (instDst i) <;> simp [count, he] at hd ⊢ <;> omega
  rw [splitOps, quadReads_append hr, quadReads_cons hs, count_append, count_append]
  omega

end Matmul4x4.Proofs.NestedPivotResidency
