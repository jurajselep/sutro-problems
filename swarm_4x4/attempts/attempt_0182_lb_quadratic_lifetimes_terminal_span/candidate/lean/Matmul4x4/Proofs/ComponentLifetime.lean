import Matmul4x4.Proofs.RankLossResult

namespace Matmul4x4.Proofs.ComponentLifetime

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.SpaceTime
open Matmul4x4.Proofs.TierDecomp Matmul4x4.Proofs.FourUse Matmul4x4.Proofs.CutwidthM1
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.DependencyPaths

/-- One occurrence can be omitted from the cut count if its address is still
    represented by the other occurrences. Both source slots are counted. -/
theorem omit_read (S : Nat) (p : Program) (post : List Inst)
    {m f : Mem} {c cf : Nat}
    (hr : runOps m c post = some (f,cf))
    (hout : ∀ a ∈ p.outputs, 1 ≤ a)
    {left right : List Nat} {a : Nat}
    (hs : allSrcs post ++ p.outputs = left ++ a :: right)
    (ha : a ∈ left ++ right) (hh : S < a) :
    (liveTau post p.outputs).length + 1 ≤
      S + countGt S (allSrcs post) + exitReadsAbove S p := by
  let remaining := dedupNat (left ++ right)
  have hkeep : ∀ b ∈ left ++ a :: right, b ∈ left ++ right := by
    intro b hb
    simp only [List.mem_append, List.mem_cons] at hb ⊢
    rcases hb with h | rfl | h
    · exact Or.inl h
    · simpa only [List.mem_append] using ha
    · exact Or.inr h
  have hsub : ∀ b ∈ liveTau post p.outputs, b ∈ remaining := by
    intro b hb
    apply (mem_dedupNat _).mpr
    apply hkeep
    rw [← hs]
    exact liveAt_sub_allSrcs_append_outs _ _ ((mem_dedupNat _).mp hb)
  have hlen := noDup_sublist_le 0 (noDup_dedupNat (liveAt post p.outputs)) hsub
  change (liveTau post p.outputs).length ≤ remaining.length at hlen
  have hpos : ∀ b ∈ remaining, 1 ≤ b := by
    intro b hb
    have hm := (mem_dedupNat _).mp hb
    have hall : b ∈ allSrcs post ++ p.outputs := by
      rw [hs]
      simp only [List.mem_append, List.mem_cons] at hm ⊢
      exact hm.imp_right Or.inr
    rcases List.mem_append.mp hall with h | h
    · exact allSrcs_pos_of_runOps post hr b h
    · exact hout b h
  have hbound := countGt_ge_sub S remaining hpos (noDup_dedupNat _)
  have hdedup := countGt_dedupNat_le S (left ++ right)
  change countGt S remaining ≤ _ at hdedup
  have hp : countGt S (left ++ right) + 1 = countGt S (allSrcs post) + exitReadsAbove S p := by
    unfold exitReadsAbove
    rw [← countGt_append, hs, countGt_append, countGt_append]
    have he : countGt S (a :: right) = 1 + countGt S right := by
      simp [countGt, sumList, b2n, hh]
    rw [he]
    omega
  omega

/-- The original rank reserve is taken entirely in the suffix. A prefix read
    from a discarded producer, or a removable repeated high read in the suffix,
    therefore contributes an additional occurrence at the same threshold. -/
theorem disjoint_charge (S : Nat) (p : Program) {pre post : List Inst}
    (hp : p.ops = pre ++ post)
    {m f : Mem} {c cf : Nat} (hr : runOps m c post = some (f,cf))
    (hout : ∀ a ∈ p.outputs, 1 ≤ a)
    (hwidth : 35 ≤ (liveTau post p.outputs).length)
    (hevent : (∃ a ∈ allSrcs pre, S < a) ∨
      ∃ left right a, allSrcs post ++ p.outputs = left ++ a :: right ∧
        a ∈ left ++ right ∧ S < a) :
    36 - S ≤ opsReadsAbove S p + exitReadsAbove S p := by
  have htotal : opsReadsAbove S p = countGt S (allSrcs pre) + countGt S (allSrcs post) := by
    unfold opsReadsAbove
    rw [hp, sumList_append, sumList_ops_eq_countGt_allSrcs, sumList_ops_eq_countGt_allSrcs]
  rcases hevent with ⟨a,ha,hh⟩ | ⟨left,right,a,he,ha,hh⟩
  · have hcut := suffix_exit_reads_ge S p post hr hout
    obtain ⟨l,r,hs⟩ := List.append_of_mem ha
    have hprice : 0 < countGt S (allSrcs pre) := by
      rw [hs, countGt_append]
      simp [countGt, sumList, b2n, hh]
      omega
    omega
  · have hcut := omit_read S p post hr hout he ha hh
    omega

/-- A retained projected component is supplied by a cut value in the exact
    read-before-write interface (including an unchanged exit). Otherwise an
    actual suffix multiplication must produce the component. -/
theorem retained_or_produced
    (component : Poly → Nat → Bool) (j : Nat)
    (hadd : ∀ x y, component (polyAdd x y) = portSpace.add (component x) (component y))
    (hsub : ∀ x y, component (polySub x y) = portSpace.add (component x) (component y))
    (post : List Inst) (outs : List Nat)
    {m f : Mem} {c cf : Nat} (hr : runOps m c post = some (f, cf))
    {a : Nat} {v : Poly} (ha : a ∈ outs) (hv : memGet f a = some v)
    (hcomponent : component v j = true) :
    (∃ b ∈ liveAt post outs, ∃ w, memGet m b = some w ∧ component w j = true) ∨
    ((∀ b ∈ liveAt post outs, ∀ w, memGet m b = some w → component w j = false) ∧
      ∃ pre i rest before after cb ca w, post = pre ++ i :: rest ∧
        runOps m c pre = some (before,cb) ∧ stepInst before cb i = some (after,ca) ∧
        isMulInst i = true ∧ memGet after (instDst i) = some w ∧ component w j = true) := by
  classical
  by_cases hret : ∃ b ∈ liveAt post outs, ∃ w, memGet m b = some w ∧ component w j = true
  · exact Or.inl hret
  apply Or.inr
  have hk : ∀ w, component w j ≠ true → component w j = false := by
    intro w hw
    cases he : component w j <;> simp_all
  have hzero : ∀ b ∈ liveAt post outs, ∀ w, memGet m b = some w → component w j = false := by
    intro b hb w hw
    exact hk w (fun hc => hret ⟨b,hb,w,hw,hc⟩)
  refine ⟨hzero, Classical.byContradiction ?_⟩
  intro hnew
  let zeroProject : Poly → Nat → Bool := fun w _ => component w j
  have hspan : ∀ w, component w j = false →
      InSpan portSpace [] (zeroProject w) := by
    intro w hw
    refine ⟨0, by decide, ?_⟩
    funext k
    simpa [zeroProject, comb, portSpace] using hw.symm
  have hza : ∀ x y, zeroProject (polyAdd x y) = portSpace.add (zeroProject x) (zeroProject y) := by
    intro x y
    funext k
    exact congrFun (hadd x y) j
  have hzs : ∀ x y, zeroProject (polySub x y) = portSpace.add (zeroProject x) (zeroProject y) := by
    intro x y
    funext k
    exact congrFun (hsub x y) j
  have hgate : ∀ pre i rest m₁ m₂ c₁ c₂,
      post = pre ++ i :: rest → runOps m c pre = some (m₁,c₁) →
      stepInst m₁ c₁ i = some (m₂,c₂) → MulPorts zeroProject [] i m₁ m₂ := by
    intro pre i rest before after cb ca he hp hs hi w hw
    apply hspan w (hk w _)
    exact fun hc => hnew ⟨pre,i,rest,before,after,cb,ca,w,he,hp,hs,hi,hw,hc⟩
  obtain ⟨hfinal,_⟩ := replay_ports zeroProject hza hzs [] [] (fun _ hm => hm)
    post outs hr hgate (by
      intro b hb w hw
      exact hspan w (hzero b hb w hw))
  obtain ⟨mask, _, he⟩ := hfinal a ha v hv
  have hf := congrFun he j
  change false = component v j at hf
  simp [hcomponent] at hf

/-- A live cut version supplies an actual read before its address is written,
    or it is delivered unchanged at exit. -/
theorem observed_version (post : List Inst) (outs : List Nat)
    {m f : Mem} {c cf a : Nat} (hr : runOps m c post = some (f,cf))
    (hlive : a ∈ liveAt post outs) :
    (∃ pre i rest before cb, post = pre ++ i :: rest ∧
      a ∉ pre.map instDst ∧ runOps m c pre = some (before,cb) ∧
      a ∈ instSrcs i ∧ memGet before a = memGet m a) ∨
    (a ∈ outs ∧ a ∉ post.map instDst ∧ memGet f a = memGet m a) := by
  induction post generalizing m c with
  | nil =>
    simp [liveAt, readBeforeWrite] at hlive
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl,rfl⟩ := hr
    exact Or.inr ⟨hlive, by simp, rfl⟩
  | cons i rest ih =>
    by_cases hs : a ∈ instSrcs i
    · exact Or.inl ⟨[],i,rest,m,c,rfl,by simp,rfl,hs,rfl⟩
    have ht : a ∈ liveAt rest outs ∧ a ≠ instDst i := by
      simp only [liveAt, readBeforeWrite, List.mem_append, List.mem_filter,
        decide_eq_true_eq, List.map_cons, List.mem_cons, hs, false_or] at hlive ⊢
      grind
    unfold runOps at hr
    cases hstep : stepInst m c i with
    | none => rw [hstep] at hr; contradiction
    | some mc =>
      obtain ⟨next,cn⟩ := mc
      rw [hstep] at hr
      have he := stepInst_other_eq hstep ht.2
      rcases ih hr ht.1 with ⟨pre,j,tail,before,cb,hp,hn,hpRun,hs',hm⟩ | ⟨hout,hn,hm⟩
      · refine Or.inl ⟨i :: pre,j,tail,before,cb,by simp [hp],?_,?_,hs',hm.trans he⟩
        · simpa using And.intro ht.2 hn
        · simpa [runOps, hstep] using hpRun
      · exact Or.inr ⟨hout, by simpa using And.intro ht.2 hn, hm.trans he⟩

/-- Two quadratic source slots of a cancellation are two tier charges,
    including when the source addresses coincide. -/
theorem two_quadratic_source_reads (S : Nat) (pre post : List Inst) (i : Inst)
    {init m : Mem} {c cb a b : Nat} {x y : Poly}
    (hp : runOps init c pre = some (m,cb))
    (hs : instSrcs i = [a,b]) (ha : S < a) (hb : S < b)
    (hx : memGet m a = some x) (hy : memGet m b = some y)
    (hqx : isQNonZero x) (hqy : isQNonZero y) :
    2 ≤ traceCount isQNonZero S init (pre ++ i :: post) := by
  induction pre generalizing init c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl,rfl⟩ := hp
    simp [traceCount, readPredCount, hs, hx, hy, ha, hb, hqx, hqy, sumList, b2n]
  | cons k rest ih =>
    unfold runOps at hp
    cases he : stepInst init c k with
    | none => rw [he] at hp; contradiction
    | some mc =>
      obtain ⟨next,cn⟩ := mc
      rw [he] at hp
      obtain ⟨_,hzero⟩ := stepInst_zero_of_some he
      have h := ih hp
      simp only [List.cons_append, traceCount, hzero]
      omega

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
    have h1 : ¬ dst < 1 := by simp only [instDst] at hd; omega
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
    have h1 : ¬ dst < 1 := by simp only [instDst] at hd; omega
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
    have h1 : ¬ dst < 1 := by simp only [instDst] at hd; omega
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
    have h1 : ¬ dst < 1 := by simp only [instDst] at hd; omega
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
        simp only [collectOutputs, hp, ite_false, hv, ht, Option.some.injEq,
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
      rw [hs] at hp
      exact ih hp

private theorem allDistinct_of_nodup {xs : List Nat} (hn : NoDup xs) :
    allDistinct xs = true := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨ha, ht⟩ := hn
    simp [allDistinct, List.contains_eq_mem, ha, ih ht]

/-- Delete a write whose destination version is never observed before overwrite
    or exit. The saved cost is the cost of that particular instruction. -/
theorem remove_unread_write (p : Program) (hv : ValidMatmul4x4 p)
    (pre post : List Inst) (i : Inst)
    (hp : p.ops = pre ++ i :: post)
    (hdead : instDst i ∉ liveAt post p.outputs) :
    ∃ q : Program, ValidMatmul4x4 q ∧ q.cost + instReadCost i = p.cost := by
  obtain ⟨hlen,hpos,hnd,f,cf,hr,hcol⟩ := unpack_valid p hv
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
    have hqout := collect_agrees p.outputs (d := c + sumList instReadCost post) hcol ha
    have hc : c = sumList instReadCost pre := by
      obtain ⟨_,_,hc,_⟩ := run_agrees pre [] (d := 0) hpre (n := _) (fun _ _ => rfl)
      simpa using hc
    have hqcost : q.cost = c + sumList instReadCost post + sumList addrCost p.outputs := by
      simp only [q, Program.cost, foldl_add_eq_sumList, sumList_append, hc, Nat.zero_add]
    have hsave : q.cost + instReadCost i = p.cost := by
      rw [hqcost]
      simp only [Program.cost, hp, foldl_add_eq_sumList, sumList_append, sumList_cons, hc, Nat.zero_add]
      omega
    refine ⟨q, ?_, hsave⟩
    unfold ValidMatmul4x4 scoreMatmul
    have hsim : simulate q (symbolicInputs 4) =
        some (expectedMatmulOutputs 4,q.cost) := by
      unfold simulate
      have hlen' : p.inputs.length = (symbolicInputs 4).length := by rw [hlen]; rfl
      have hpos' : (p.inputs.all (· ≥ 1)) = true := by
        rw [List.all_eq_true]
        exact fun a ha => decide_eq_true (hpos a ha)
      simp [q, hlen', hpos', allDistinct_of_nodup hnd, hqrun, hqout, hqcost]
    simp [hsim]

end Matmul4x4.Proofs.ComponentLifetime
