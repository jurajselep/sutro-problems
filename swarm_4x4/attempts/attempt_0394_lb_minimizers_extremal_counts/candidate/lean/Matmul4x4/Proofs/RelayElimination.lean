import Matmul4x4.Proofs.RankLossResult
import Matmul4x4.Proofs.CutwidthM1

namespace Matmul4x4.Proofs.RelayElimination
open Classical Matmul4x4.Spec
open Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.CutwidthM1 Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.FourUse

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
      try rw [hs] at hp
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


/-- The middle instructions neither observe nor replace the two temporary versions. -/
def untouched (mid : List Inst) (scratch dst : Nat) : Prop :=
  ∀ i ∈ mid, scratch ∉ instSrcs i ∧ dst ∉ instSrcs i ∧
    scratch ≠ instDst i ∧ dst ≠ instDst i

private theorem run_retarget (mid : List Inst) (scratch dst : Nat) (z : Poly)
    {m n f : Mem} {c d cf : Nat}
    (hr : runOps m c mid = some (f,cf)) (hw : untouched mid scratch dst)
    (hs : memGet m scratch = some z) (hd : memGet n dst = some z)
    (ha : ∀ a, a ≠ scratch → a ≠ dst → memGet m a = memGet n a) :
    ∃ g, runOps n d mid = some (g,d + sumList instReadCost mid) ∧
      memGet f scratch = some z ∧ memGet g dst = some z ∧
      ∀ a, a ≠ scratch → a ≠ dst → memGet f a = memGet g a := by
  induction mid generalizing m n c d with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, _⟩ := hr
    exact ⟨n, by simp [runOps, sumList], hs, hd, ha⟩
  | cons i rest ih =>
    simp only [runOps] at hr ⊢
    cases hstep : stepInst m c i with
    | none => simp [hstep] at hr
    | some p =>
      obtain ⟨m', c'⟩ := p
      simp only [hstep] at hr
      obtain ⟨hsr,hdr,hsw,hdw⟩ := hw i (by simp)
      obtain ⟨n', hn, _, he⟩ := step_agrees (d := d) hstep (fun a h =>
        ha a (fun eq => hsr (eq ▸ h)) (fun eq => hdr (eq ▸ h)))
      obtain ⟨g,hg,hgs,hgd,hga⟩ := ih hr (fun j hj => hw j (List.mem_cons_of_mem i hj))
        ((stepInst_other_eq hstep hsw).trans hs) ((stepInst_other_eq hn hdw).trans hd)
        (fun a has had => by
          by_cases h : a = instDst i
          · simpa only [h] using he
          · rw [stepInst_other_eq hstep h, stepInst_other_eq hn h]
            exact ha a has had)
      refine ⟨g, ?_, hgs,hgd,hga⟩
      simp only [hn, sumList_cons, ← Nat.add_assoc]
      exact hg

/-- Write the multiplication directly to the relay's destination. Since the old
    scratch version has no further observer, exactly the copy read is saved. -/
theorem bypass_relay (p : Program) (hv : ValidMatmul4x4 p)
    (pre mid post : List Inst) (scratch dst a b : Nat)
    (hp : p.ops = pre ++ [.mul scratch a b] ++ mid ++ [.copy dst scratch] ++ post)
    (hw : untouched mid scratch dst)
    (hdead : scratch ∉ liveAt post p.outputs) :
    ∃ q : Program, ValidMatmul4x4 q ∧ q.cost + addrCost scratch = p.cost := by
  obtain ⟨hlen,hpos,hnd,f,cf,hr,hcol⟩ := unpack_valid p hv
  rw [hp] at hr
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hr
  obtain ⟨m,c,hpre,hmul⟩ := LoomisWhitney.runOps_append pre _ hr
  simp only [runOps] at hmul
  cases hs : stepInst m c (.mul scratch a b) with
  | none => simp [hs] at hmul
  | some pair =>
    obtain ⟨m',c'⟩ := pair
    simp only [hs] at hmul
    obtain ⟨x,y,z,ha,hb,hz,rfl⟩ := stepInst_mul_inv hs
    obtain ⟨n,d,hm,hcopy⟩ := LoomisWhitney.runOps_append mid _ hmul
    simp only [runOps] at hcopy
    cases hc : stepInst n d (.copy dst scratch) with
    | none => simp [hc] at hcopy
    | some pair =>
      obtain ⟨n',d'⟩ := pair
      simp only [hc] at hcopy
      obtain ⟨hdpos,_⟩ := stepInst_srcs_pos hc
      obtain ⟨_,hmpos⟩ := stepInst_srcs_pos hs
      have hd0 : ¬ dst < 1 := by simp only [instDst] at hdpos; omega
      have ha0 : ¬ a < 1 := by have := (hmpos a (by simp [instSrcs])).1; omega
      have hb0 : ¬ b < 1 := by have := (hmpos b (by simp [instSrcs])).1; omega
      let k := c + instReadCost (.mul dst a b)
      have hnew : stepInst m c (.mul dst a b) = some (memSet m dst z,k) := by
        simp [stepInst, ha,hb,hz,hd0,ha0,hb0,k,instReadCost,Nat.add_assoc]
      obtain ⟨g,hg,hgs,hgd,hga⟩ := run_retarget mid scratch dst z
        (d := k) hm hw (memGet_memSet_eq ..) (memGet_memSet_eq ..)
        (fun t ts td => by rw [memGet_memSet_ne _ _ ts, memGet_memSet_ne _ _ td])
      obtain ⟨v,hvread,rfl⟩ := stepInst_copy_inv hc
      rw [hgs] at hvread
      simp only [Option.some.injEq] at hvread
      subst v
      obtain ⟨out,ho,_,hout⟩ := run_agrees post p.outputs
        (d := k + sumList instReadCost mid) (n := g) hcopy (by
          intro t ht
          by_cases he : t = dst
          · subst t
            rw [memGet_memSet_eq, hgd]
          · rw [memGet_memSet_ne _ _ he]
            exact hga t (fun eq => hdead (eq ▸ ht)) he)
      let q : Program := { p with ops := pre ++ [.mul dst a b] ++ mid ++ post }
      have hqrun : runOps (p.inputs.zip (symbolicInputs 4)) 0 q.ops =
          some (out,k + sumList instReadCost mid + sumList instReadCost post) := by
        simp only [q,List.append_assoc,List.cons_append,List.nil_append]
        apply join_run pre _ hpre
        simp only [runOps,hnew]
        exact join_run mid post hg ho
      have hqout := collect_agrees p.outputs
        (d := k + sumList instReadCost mid + sumList instReadCost post) hcol hout
      have hcostpre : c = sumList instReadCost pre := by
        obtain ⟨_,_,he,_⟩ := run_agrees pre [] (d := 0) hpre (n := _) (fun _ _ => rfl)
        simpa using he
      have hqcost : q.cost = k + sumList instReadCost mid + sumList instReadCost post +
          sumList addrCost p.outputs := by
        simp [q,k,Program.cost,foldl_add_eq_sumList,hcostpre] <;> rfl
      have hsave : q.cost + addrCost scratch = p.cost := by
        rw [hqcost]
        simp only [k,Program.cost,hp,foldl_add_eq_sumList,sumList_append,sumList_cons,
          sumList_nil,hcostpre,Nat.zero_add]
        change _ + (addrCost a + addrCost b) + _ + _ + _ + _ =
          _ + (addrCost a + addrCost b) + _ + addrCost scratch + _ + _
        omega
      refine ⟨q, ?_, hsave⟩
      have hlen' : p.inputs.length = (symbolicInputs 4).length := by rw [hlen]; rfl
      have hpos' : (p.inputs.all (· ≥ 1)) = true := by
        rw [List.all_eq_true]
        exact fun t ht => decide_eq_true (hpos t ht)
      have hsim : simulate q (symbolicInputs 4) = some (expectedMatmulOutputs 4,q.cost) := by
        have hqr := hqrun
        have hqc := hqcost
        dsimp only [q] at hqr hqc
        simp only [simulate,q,hlen',hpos',allDistinct_of_nodup hnd,
          Bool.not_true, Bool.false_eq_true, ite_false, hqr, hqout, hqc]
        rfl
      simp [ValidMatmul4x4, scoreMatmul, hsim]


private theorem run_unwritten (ops : List Inst) {m n : Mem} {c d a : Nat}
    (hr : runOps m c ops = some (n,d)) (ha : a ∉ ops.map instDst) :
    memGet n a = memGet m a := by
  induction ops generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    rw [hr.1]
  | cons i rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at ha
    simp only [runOps] at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some state =>
      obtain ⟨m',c'⟩ := state
      simp only [hs] at hr
      exact (ih hr ha.2).trans (stepInst_other_eq hs ha.1)

/-- When the relay destination is still busy, delay the product to the relay.
    Its original operands must survive the window, and its temporary value
    must be observed only at the relay. -/
theorem delay_to_relay (p : Program) (hv : ValidMatmul4x4 p)
    (pre mid post : List Inst) (scratch dst a b : Nat)
    (hp : p.ops = pre ++ [.mul scratch a b] ++ mid ++ [.copy dst scratch] ++ post)
    (hread : scratch ∉ allSrcs mid)
    (hsw : scratch ∉ mid.map instDst) (haw : a ∉ mid.map instDst)
    (hbw : b ∉ mid.map instDst)
    (hdead : scratch ∉ liveAt post p.outputs) :
    ∃ q : Program, ValidMatmul4x4 q ∧ q.cost + addrCost scratch = p.cost := by
  obtain ⟨hlen,hpos,hnd,f,cf,hr,hcol⟩ := unpack_valid p hv
  rw [hp] at hr
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hr
  obtain ⟨m,c,hpre,hmul⟩ := LoomisWhitney.runOps_append pre _ hr
  simp only [runOps] at hmul
  cases hs : stepInst m c (.mul scratch a b) with
  | none => simp [hs] at hmul
  | some pair =>
    obtain ⟨m',c'⟩ := pair
    simp only [hs] at hmul
    obtain ⟨x,y,z,ha,hb,hz,rfl⟩ := stepInst_mul_inv hs
    obtain ⟨n,d,hm,hcopy⟩ := LoomisWhitney.runOps_append mid _ hmul
    obtain ⟨g,hg,_,hagree⟩ := run_agrees mid (liveAt post p.outputs)
      (n := m) (d := c) hm (by
        intro t ht
        apply memGet_memSet_ne
        intro eq
        subst t
        rcases List.mem_append.mp (liveAt_sub_allSrcs_append_outs mid _ ht) with h | h
        · exact hread h
        · exact hdead h)
    have hn := (run_unwritten mid hm hsw).trans (memGet_memSet_eq ..)
    simp only [runOps] at hcopy
    cases hc : stepInst n d (.copy dst scratch) with
    | none => simp [hc] at hcopy
    | some pair =>
      obtain ⟨n',d'⟩ := pair
      simp only [hc] at hcopy
      obtain ⟨hdpos,_⟩ := stepInst_srcs_pos hc
      obtain ⟨_,hmpos⟩ := stepInst_srcs_pos hs
      have hd0 : ¬ dst < 1 := by simp only [instDst] at hdpos; omega
      have ha0 : ¬ a < 1 := by have := (hmpos a (by simp [instSrcs])).1; omega
      have hb0 : ¬ b < 1 := by have := (hmpos b (by simp [instSrcs])).1; omega
      have hga := (run_unwritten mid hg haw).trans ha
      have hgb := (run_unwritten mid hg hbw).trans hb
      let k := c + sumList instReadCost mid + (addrCost a + addrCost b)
      have hnew : stepInst g (c + sumList instReadCost mid) (.mul dst a b) =
          some (memSet g dst z,k) := by
        simp [stepInst,hga,hgb,hz,hd0,ha0,hb0,k,Nat.add_assoc]
      obtain ⟨v,hvread,rfl⟩ := stepInst_copy_inv hc
      rw [hn] at hvread
      simp only [Option.some.injEq] at hvread
      subst v
      obtain ⟨out,ho,_,hout⟩ := run_agrees post p.outputs
        (d := k) (n := memSet g dst z) hcopy (by
          intro t ht
          by_cases he : t = dst
          · subst t
            simp only [memGet_memSet_eq]
          · rw [memGet_memSet_ne _ _ he, memGet_memSet_ne _ _ he]
            exact hagree t ht)
      let q : Program := { p with ops := pre ++ mid ++ [.mul dst a b] ++ post }
      have hqrun : runOps (p.inputs.zip (symbolicInputs 4)) 0 q.ops =
          some (out,k + sumList instReadCost post) := by
        simp only [q,List.append_assoc,List.cons_append,List.nil_append]
        apply join_run pre _ hpre
        apply join_run mid _ hg
        simpa only [runOps,hnew] using ho
      have hqout := collect_agrees p.outputs (d := k + sumList instReadCost post) hcol hout
      have hcostpre : c = sumList instReadCost pre := by
        obtain ⟨_,_,he,_⟩ := run_agrees pre [] (d := 0) hpre (n := _) (fun _ _ => rfl)
        simpa using he
      have hqcost : q.cost = k + sumList instReadCost post + sumList addrCost p.outputs := by
        simp [q,k,Program.cost,foldl_add_eq_sumList,hcostpre] <;> rfl
      have hsave : q.cost + addrCost scratch = p.cost := by
        rw [hqcost]
        simp only [k,Program.cost,hp,foldl_add_eq_sumList,sumList_append,sumList_cons,
          sumList_nil,hcostpre,Nat.zero_add]
        change _ + _ + (addrCost a + addrCost b) + _ + _ + _ =
          _ + (addrCost a + addrCost b) + _ + addrCost scratch + _ + _
        omega
      refine ⟨q, ?_, hsave⟩
      have hlen' : p.inputs.length = (symbolicInputs 4).length := by rw [hlen]; rfl
      have hpos' : (p.inputs.all (· ≥ 1)) = true := by
        rw [List.all_eq_true]
        exact fun t ht => decide_eq_true (hpos t ht)
      have hsim : simulate q (symbolicInputs 4) = some (expectedMatmulOutputs 4,q.cost) := by
        have hqr := hqrun
        have hqc := hqcost
        dsimp only [q] at hqr hqc
        simp only [simulate,q,hlen',hpos',allDistinct_of_nodup hnd,
          Bool.not_true, Bool.false_eq_true, ite_false, hqr, hqout, hqc]
        rfl
      simp [ValidMatmul4x4, scoreMatmul, hsim]

end Matmul4x4.Proofs.RelayElimination
