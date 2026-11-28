private theorem output_pivot (i j : Fin 16) :
    evalCOutPivot j.val (cOutIdx i) = (i.val == j.val) := by
  have h := evalCOutPivot_cOutList i.val j.val i.isLt j.isLt
  unfold cOutList at h
  rwa [nthDef_finList_map qZero cOutIdx i] at h

private theorem fresh_of_pivot {p : Program} {m f : Mem} {c cf a : Nat}
    {i : Inst} {tail : List Inst} {idx : Fin 16} {v : Poly}
    (hr : runOps m c (i :: tail) = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (hv : memGet m a = some v)
    (hd : nthDef 0 p.outputs idx.val = instDst i)
    (hbit : evalCOutPivot idx.val (qOfPoly v) = true) :
    (source m a).freshQuad (snapshot p.outputs (i :: tail) m) := by
  have hq : isQNonZero v := by
    intro h
    rw [h,evalCOutPivot_zero] at hbit
    contradiction
  unfold source
  split
  · rename_i k hk
    have he := (slot_eq a k).mp hk
    subst a
    have hn : ¬ locked p.outputs (i :: tail) (k.val + 1) := by
      intro hl
      obtain ⟨j,w,hw,hqw,hj⟩ := get_locked hr hc hl
      rw [hv] at hw
      cases hw
      rw [hqw, output_pivot] at hbit
      have hji : j = idx := Fin.ext (eq_of_beq hbit)
      subst j
      rw [hd] at hj
      exact hl.2 (by simp [← hj])
    simp [Source.freshQuad,snapshot,hn,hv,quadFlag,hq]
  · simp [Source.freshQuad,hv,quadFlag,hq]

/-- An output pivot cannot come from a different permanent output. -/
private theorem final_source_sound {p : Program} {m n f : Mem} {c d cf : Nat}
    {i : Inst} {tail : List Inst}
    (hs : stepInst m c i = some (n,d))
    (ht : runOps n d tail = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (hn : kind i ≠ .mul)
    (hf : locked p.outputs tail (instDst i)) :
    ∃ a ∈ (instSrcs i).map (source m),
      a.freshQuad (snapshot p.outputs (i :: tail) m) := by
  obtain ⟨idx,w,hw,hq,haddr⟩ := get_locked ht hc hf
  have hr : runOps m c (i::tail) = some (f,cf) := by simpa only [runOps,hs] using ht
  have hp : evalCOutPivot idx.val (qOfPoly w) = true := by simp [hq,output_pivot]
  have finish {a : Nat} {v : Poly} (ha : a ∈ instSrcs i) (hv : memGet m a = some v)
      (hbit : evalCOutPivot idx.val (qOfPoly v) = true) :
      ∃ s ∈ (instSrcs i).map (source m),
        s.freshQuad (snapshot p.outputs (i :: tail) m) :=
    ⟨source m a, List.mem_map.mpr ⟨a,ha,rfl⟩, fresh_of_pivot hr hc hv haddr hbit⟩
  have splitBit {u v : Poly}
      (h : evalCOutPivot idx.val (qAdd (qOfPoly u) (qOfPoly v)) = true) :
      evalCOutPivot idx.val (qOfPoly u) = true ∨ evalCOutPivot idx.val (qOfPoly v) = true := by
    rw [evalCOutPivot_add] at h
    cases evalCOutPivot idx.val (qOfPoly u) <;> cases evalCOutPivot idx.val (qOfPoly v) <;> simp_all
  cases i with
  | mul => exact False.elim (hn rfl)
  | copy dst s =>
    obtain ⟨v,hv,rfl⟩ := stepInst_copy_inv hs
    simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hw
    subst w
    exact finish (by simp [instSrcs]) hv hp
  | add dst s t =>
    obtain ⟨u,v,hu,hv,rfl⟩ := stepInst_add_inv hs
    simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hw
    subst w
    rw [qOfPoly_polyAdd] at hp
    rcases splitBit hp with hp | hp
    · exact finish (by simp [instSrcs]) hu hp
    · exact finish (by simp [instSrcs]) hv hp
  | sub dst s t =>
    obtain ⟨u,v,hu,hv,rfl⟩ := stepInst_sub_inv hs
    simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hw
    subst w
    rw [qOfPoly_polySub] at hp
    rcases splitBit hp with hp | hp
    · exact finish (by simp [instSrcs]) hu hp
    · exact finish (by simp [instSrcs]) hv hp

