private theorem step_agrees {i : Inst} {m m' n : Mem} {c c' d : Nat}
    (hs : stepInst m c i = some (m',c'))
    (ha : ∀ a ∈ instSrcs i, memGet m a = memGet n a) :
    ∃ n', stepInst n d i = some (n', d + instReadCost i) ∧
      c' = c + instReadCost i ∧
      memGet m' (instDst i) = memGet n' (instDst i) := by
  obtain ⟨hd, hpos⟩ := stepInst_srcs_pos hs
  cases i with
  | copy dst s =>
    have hmem : s ∈ instSrcs (.copy dst s) := by simp [instSrcs]
    obtain ⟨x, hx, hm⟩ := stepInst_copy_inv hs
    have hy := (ha s hmem).symm.trans hx
    obtain ⟨hp,_⟩ := hpos s hmem
    have h1 : ¬ dst < 1 := by simpa [instDst] using hd
    have h2 : ¬ s < 1 := by omega
    refine ⟨memSet n dst x, ?_, ?_, ?_⟩
    · simp [stepInst, instReadCost, hy, h1, h2]
    · simp [stepInst, hx, h1, h2] at hs
      simpa [instReadCost] using hs.2.symm
    · simp [instDst, hm, memGet_memSet_eq]
  | add dst s t =>
    have hs1 : s ∈ instSrcs (.add dst s t) := by simp [instSrcs]
    have ht1 : t ∈ instSrcs (.add dst s t) := by simp [instSrcs]
    obtain ⟨x,y,hx,hy,hm⟩ := stepInst_add_inv hs
    have hn1 := (ha s hs1).symm.trans hx
    have hn2 := (ha t ht1).symm.trans hy
    have h1 : ¬ dst < 1 := by simpa [instDst] using hd
    have h2 : ¬ s < 1 := by have := (hpos s hs1).1; omega
    have h3 : ¬ t < 1 := by have := (hpos t ht1).1; omega
    refine ⟨memSet n dst (polyAdd x y), ?_, ?_, ?_⟩
    · simp [stepInst, instReadCost, hn1, hn2, h1, h2, h3, Nat.add_assoc]
    · simp [stepInst, hx, hy, h1, h2, h3] at hs
      simpa [instReadCost, Nat.add_assoc] using hs.2.symm
    · simp [instDst, hm, memGet_memSet_eq]
  | sub dst s t =>
    have hs1 : s ∈ instSrcs (.sub dst s t) := by simp [instSrcs]
    have ht1 : t ∈ instSrcs (.sub dst s t) := by simp [instSrcs]
    obtain ⟨x,y,hx,hy,hm⟩ := stepInst_sub_inv hs
    have hn1 := (ha s hs1).symm.trans hx
    have hn2 := (ha t ht1).symm.trans hy
    have h1 : ¬ dst < 1 := by simpa [instDst] using hd
    have h2 : ¬ s < 1 := by have := (hpos s hs1).1; omega
    have h3 : ¬ t < 1 := by have := (hpos t ht1).1; omega
    refine ⟨memSet n dst (polySub x y), ?_, ?_, ?_⟩
    · simp [stepInst, instReadCost, hn1, hn2, h1, h2, h3, Nat.add_assoc]
    · simp [stepInst, hx, hy, h1, h2, h3] at hs
      simpa [instReadCost, Nat.add_assoc] using hs.2.symm
    · simp [instDst, hm, memGet_memSet_eq]
  | mul dst s t =>
    have hs1 : s ∈ instSrcs (.mul dst s t) := by simp [instSrcs]
    have ht1 : t ∈ instSrcs (.mul dst s t) := by simp [instSrcs]
    obtain ⟨x,y,z,hx,hy,hz,hm⟩ := stepInst_mul_inv hs
    have hn1 := (ha s hs1).symm.trans hx
    have hn2 := (ha t ht1).symm.trans hy
    have h1 : ¬ dst < 1 := by simpa [instDst] using hd
    have h2 : ¬ s < 1 := by have := (hpos s hs1).1; omega
    have h3 : ¬ t < 1 := by have := (hpos t ht1).1; omega
    refine ⟨memSet n dst z, ?_, ?_, ?_⟩
    · simp [stepInst, instReadCost, hn1, hn2, hz, h1, h2, h3, Nat.add_assoc]
    · simp [stepInst, hx, hy, hz, h1, h2, h3] at hs
      simpa [instReadCost, Nat.add_assoc] using hs.2.symm
    · simp [instDst, hm, memGet_memSet_eq]

private theorem run_agrees (post : List Inst) (outs : List Nat)
    {m n f : Mem} {c d cf : Nat}
    (hr : runOps m c post = some (f,cf))
    (ha : ∀ a ∈ liveAt post outs, memGet m a = memGet n a) :
    ∃ g, runOps n d post = some (g,d + sumList instReadCost post) ∧
      cf = c + sumList instReadCost post ∧
      ∀ a ∈ outs, memGet f a = memGet g a := by
  induction post generalizing m n c d with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl,rfl⟩ := hr
    exact ⟨n,rfl,rfl,fun a h => ha a (mem_liveAt_nil h)⟩
  | cons i rest ih =>
    unfold runOps at hr ⊢
    cases hs : stepInst m c i with
    | none => rw [hs] at hr; contradiction
    | some mc =>
      obtain ⟨m',c'⟩ := mc
      rw [hs] at hr
      obtain ⟨n',hn,hc,hdst⟩ := step_agrees (d := d) hs
        (fun a h => ha a (mem_liveAt_of_src rest outs h))
      rw [hn]
      obtain ⟨g,hg,hgc,hgo⟩ := ih hr (d := d + instReadCost i) (n := n') (by
        intro a hm
        by_cases he : a = instDst i
        · simpa [he] using hdst
        · rw [stepInst_other_eq hs he, stepInst_other_eq hn he]
          exact ha a (mem_liveAt_of_ne_dst rest outs hm he))
      refine ⟨g, ?_, ?_, hgo⟩
      · simpa [sumList, Nat.add_assoc] using hg
      · simp [sumList, hgc, hc, Nat.add_assoc]

private theorem collect_agrees (outs : List Nat) {f g : Mem} {c cf d : Nat} {vs : List Poly}
    (hc : collectOutputs f c outs = some (vs,cf))
    (ha : ∀ a ∈ outs, memGet f a = memGet g a) :
    collectOutputs g d outs = some (vs,d + sumList addrCost outs) := by
  induction outs generalizing c cf d vs with
  | nil =>
    simp only [collectOutputs, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl,rfl⟩ := hc
    rfl
  | cons a rest ih =>
    by_cases hp : a < 1
    · simp [collectOutputs, hp] at hc
    have he := ha a (by simp)
    cases hv : memGet f a with
    | none => simp [collectOutputs, hp, hv] at hc
    | some v =>
      cases ht : collectOutputs f (c + addrCost a) rest with
      | none => simp [collectOutputs, hp, hv, ht] at hc
      | some res =>
        obtain ⟨ws,ct⟩ := res
        simp only [collectOutputs, hp, if_false, hv, ht, Option.some.injEq,
          Prod.mk.injEq] at hc
        obtain ⟨rfl,rfl⟩ := hc
        have hg := ih ht (d := d + addrCost a) (fun b hb => ha b (List.Mem.tail _ hb))
        simp [collectOutputs, hp, ← he, hv, hg, sumList, Nat.add_assoc]

private theorem join_run (pre post : List Inst) {init m f : Mem} {c d cf : Nat}
    (hp : runOps init c pre = some (m,d))
    (hr : runOps m d post = some (f,cf)) :
    runOps init c (pre ++ post) = some (f,cf) := by
  induction pre generalizing init c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl,rfl⟩ := hp
    exact hr
  | cons i rest ih =>
    simp only [List.cons_append, runOps] at hp ⊢
    cases hs : stepInst init c i with
    | none => rw [hs] at hp; contradiction
    | some mc =>
      obtain ⟨n,e⟩ := mc
      rw [hs] at hp ⊢
      exact ih hp

/-- Delete a write whose destination version is never observed before overwrite
    or exit. The saved cost is the cost of that particular instruction. -/
theorem remove_unread_write (p : Program) (hv : ValidMatmul4x4 p)
    (pre post : List Inst) (i : Inst)
    (hp : p.ops = pre ++ i :: post)
    (hdead : instDst i ∉ liveAt post p.outputs) :
    ∃ q : Program, ValidMatmul4x4 q ∧ q.cost + instReadCost i = p.cost := by
  obtain ⟨_,_,_,f,cf,hr,hcol⟩ := unpack_valid p hv
  rw [hp] at hr
  obtain ⟨m,c,hpre,ht⟩ := Matmul4x4.Proofs.LoomisWhitney.runOps_append pre (i :: post) hr
  unfold runOps at ht
  cases hs : stepInst m c i with
  | none => rw [hs] at ht; contradiction
  | some mc =>
    obtain ⟨m',c'⟩ := mc
    rw [hs] at ht
    obtain ⟨g,hg,_,ha⟩ := run_agrees post p.outputs (d := c) ht (n := m) (by
      intro a hl
      exact stepInst_other_eq hs (fun he => hdead (he ▸ hl)))
    let q : Program := { p with ops := pre ++ post }
    have hqrun := join_run pre post hpre hg
    have hqout := collect_agrees p.outputs hcol ha
    have hc : c = sumList instReadCost pre := by
      obtain ⟨_,_,hc,_⟩ := run_agrees pre [] (d := 0) hpre (n := _) (fun _ _ => rfl)
      simpa using hc
    have hqcost : q.cost = c + sumList instReadCost post + sumList addrCost p.outputs := by
      simp only [q, Program.cost, foldl_add_eq_sumList, sumList_append, hc]
    have hsave : q.cost + instReadCost i = p.cost := by
      simp only [hqcost, Program.cost, hp, foldl_add_eq_sumList, sumList_append, sumList_cons, hc]
      omega
    refine ⟨q, ?_, hsave⟩
    unfold ValidMatmul4x4 scoreMatmul
    have hsim : simulate q (symbolicInputs 4) =
        some (expectedMatmulOutputs 4,q.cost) := by
      unfold simulate at *
      -- Reuse the original program's three input checks.
      have hproof := hv
      unfold ValidMatmul4x4 scoreMatmul simulate at hproof
      split at hproof <;> rename_i hlen
      · contradiction
      split at hproof <;> rename_i hpos
      · contradiction
      split at hproof <;> rename_i hdist
      · contradiction
      simp only [q, hlen, hpos, hdist, if_false, hqrun, hqout, hqcost]
    simp [hsim]

