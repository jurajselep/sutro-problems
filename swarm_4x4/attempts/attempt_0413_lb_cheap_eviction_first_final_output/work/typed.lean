open Matmul4x4.Proofs.EvictionCharge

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
        exact List.mem_append_right _ (ih run hr (by simpa only [quadResident, he] using hq))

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
      simpa [quadResident, instDst, memGet_memSet_eq] using quad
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
    ∃ pre i tail m, p.ops = pre ++ i :: tail ∧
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
    exact (List.mem_append.mp ha).elim srcNeed (fun h => (List.mem_filter.mp h).1)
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
    have h := filled 1 4 (liveTau (i :: tail) p.outputs) (noDup_dedupNat _)
      (fun a ha hb => hfill a ha (by omega))
    simpa only [low, show ∀ a : Nat, (1 ≤ a ∧ a < 1 + 4) ↔ (1 ≤ a ∧ a ≤ 4) by omega] using h
  have hmid : count middle final + count middle need = 5 := by
    rw [← live_partition middle _ _ nd]
    have h := filled 5 5 (liveTau (i :: tail) p.outputs) (noDup_dedupNat _)
      (fun a ha hb => hfill a (by omega) (by omega))
    simpa only [middle, show ∀ a : Nat, (5 ≤ a ∧ a < 5 + 5) ↔ (5 ≤ a ∧ a ≤ 9) by omega] using h
  have xlow := zcap low
  have xmid := zcap middle
  refine ⟨pre,i,tail,m,splitOps,two,zrank,hlow,hmid,by omega,by omega,by omega,?_⟩
  intro keep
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
        (by simpa only [quadResident, he] using hq)
  have hd := count_le keep (xs := instDst i :: z) (ys := quadReads next tail)
    ⟨dstNo,noDup_filter _ ndneed⟩ (by
      intro a ha
      exact (List.mem_cons.mp ha).elim (fun h => h.symm ▸ dstPort) zs)
  have hd' : count keep z + (if keep (instDst i) then 1 else 0) ≤
      count keep (quadReads next tail) := by
    cases he : keep (instDst i) <;> simp [count, he] at hd ⊢ <;> omega
  rw [splitOps, quadReads_append hr, quadReads_cons hs, count_append, count_append]
  omega
