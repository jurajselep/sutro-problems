private theorem external_source_mem {m before : Mem} {c bc : Nat}
    (pre : List Inst) (reader : Inst) (tail : List Inst) (written : List Nat)
    (hp : runOps m c pre = some (before,bc))
    {a : Nat} {v : Poly} (ha : a ∈ instSrcs reader) (ha4 : 4 < a)
    (hv : memGet before a = some v) (hq : isQNonZero v)
    (hn : a ∉ written ++ pre.map instDst) :
    (qOfPoly v, lOfPoly v) ∈ collectSeg2Hyb 4 m written (pre ++ reader :: tail) := by
  induction pre generalizing m c written with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl,rfl⟩ := hp
    simp only [List.nil_append, collectSeg2Hyb]
    apply List.mem_append_left
    unfold stepHybReads
    exact mem_myFilterMap_of _ ha (by
      rw [hv]
      have hn' : a ∉ written := by simpa using hn
      simp [ha4, hn', hq])
  | cons i pre ih =>
    simp only [runOps] at hp
    cases hs : stepInst m c i with
    | none => simp [hs] at hp
    | some next =>
      obtain ⟨mid,mc⟩ := next
      obtain ⟨_,hs0⟩ := stepInst_zero_of_some hs
      simp only [List.cons_append, collectSeg2Hyb, hs0]
      apply List.mem_append_right
      apply ih (instDst i :: written) (by simpa [hs] using hp)
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hn

