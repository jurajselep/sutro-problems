private theorem internal_read_no_external_forms {m before f : Mem} {c bc cf : Nat}
    (pre : List Inst) {reader : Inst} {tail : List Inst} (written : List Nat)
    (hp : runOps m c pre = some (before,bc))
    (hr : runOps before bc (reader :: tail) = some (f,cf))
    (hpre : traceCount isQNonZero 4 m pre = 0)
    (hrest : traceCount isQNonZero 4 before (reader :: tail) = 1)
    (hread : readPredCount isQNonZero 4 before (instSrcs reader) = 1)
    (hw : ∀ a v, a ∈ instSrcs reader → 4 < a → memGet before a = some v →
      isQNonZero v → a ∈ written ++ pre.map instDst) :
    (collectSeg2Hyb 4 m written (pre ++ reader :: tail)).length = 0 := by
  induction pre generalizing m c written with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl,rfl⟩ := hp
    simp only [List.map_nil, List.append_nil] at hw
    simp only [runOps] at hr
    cases hs : stepInst m c reader with
    | none => simp [hs] at hr
    | some state =>
      obtain ⟨after,ac⟩ := state
      obtain ⟨_,hs0⟩ := stepInst_zero_of_some hs
      simp only [traceCount, hs0, hread] at hrest
      have htail := collectSeg2Hyb_len_le 4 tail after (instDst reader :: written)
      have hstep : stepHybReads 4 written m (instSrcs reader) = [] := by
        unfold stepHybReads
        generalize hsrc : instSrcs reader = srcs at hw ⊢
        induction srcs with
        | nil => rfl
        | cons a srcs ih =>
          have hl := ih (fun a v ha => hw a v (List.mem_cons_of_mem _ ha))
          simp only [myFilterMap]
          cases hv : memGet m a with
          | none => exact hl
          | some v =>
            have hn : ¬ (4 < a ∧ a ∉ written ∧ isQNonZero v) :=
              fun h => h.2.1 (hw a v (by simp) h.1 hv h.2.2)
            simpa [hv, hn] using hl
      simp only [List.nil_append, collectSeg2Hyb, hstep, hs0, List.length_append, List.length_nil]
      omega
  | cons i pre ih =>
    simp only [runOps] at hp
    cases hs : stepInst m c i with
    | none => simp [hs] at hp
    | some state =>
      obtain ⟨mid,mc⟩ := state
      rw [hs] at hp
      obtain ⟨_,hs0⟩ := stepInst_zero_of_some hs
      have he := collectSeg2Hyb_len_le 4 [i] m written
      simp only [traceCount, hs0, List.nil_append, Nat.add_zero, collectSeg2Hyb,
        List.length_append, List.length_nil] at he
      simp only [traceCount, hs0] at hpre
      have hh : (stepHybReads 4 written m (instSrcs i)).length = 0 := by omega
      have ht := ih (instDst i :: written) hp (by omega) (by
        intro a v ha ha4 hv hq
        simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hw a v ha ha4 hv hq)
      simp only [List.cons_append, collectSeg2Hyb, hs0, List.length_append, hh, ht, Nat.add_zero]

