import Matmul4x4.Proofs.FourUse
import Matmul4x4.Proofs.CutwidthM1

namespace Matmul4x4.Proofs.QuadraticLifetime

open Spec Algebra SpaceTime TierDecomp Pigeonhole FourUse CutwidthM1

def component (u v : Fin 32) (m : Mem) (a : Nat) : Bool :=
  qOfPoly ((memGet m a).getD []) u v

private def setBit (bits : Nat → Bool) (d : Nat) (b : Bool) : Nat → Bool :=
  fun a => if a = d then b else bits a

private def transition (u v : Fin 32) (inject : Bool) (next : Mem)
    (bits : Nat → Bool) : Inst → Nat → Bool
  | .copy d s => setBit bits d (bits s)
  | .add d s t | .sub d s t => setBit bits d (bxor (bits s) (bits t))
  | .mul d _ _ => setBit bits d (inject && component u v next d)

private def replay (u v : Fin 32) (inject : Bool) :
    List Inst → Mem → (Nat → Bool) → Nat → Bool
  | [], _, bits => bits
  | i :: rest, m, bits =>
      match stepInst m 0 i with
      | none => fun _ => false
      | some (next, _) => replay u v inject rest next (transition u v inject next bits i)

/-- The selected output coefficient routed from the cut, with every new multiplication muted. -/
def retained (u v : Fin 32) (m : Mem) (post : List Inst) (out : Nat) : Bool :=
  replay u v false post m (component u v m) out

/-- The selected output coefficient routed from fresh multiplications with the cut erased. -/
def recomputed (u v : Fin 32) (m : Mem) (post : List Inst) (out : Nat) : Bool :=
  replay u v true post m (fun _ => false) out

private theorem component_step (u v : Fin 32) {m next : Mem} {c c' : Nat} {i : Inst}
    (hs : stepInst m c i = some (next,c')) :
    transition u v true next (component u v m) i = component u v next := by
  funext a
  by_cases h : a = instDst i
  · cases i with
    | copy d s =>
      obtain ⟨x,hx,hm⟩ := stepInst_copy_inv hs
      subst a
      simp [transition, setBit, component, instDst, hm, hx, memGet_memSet_eq]
    | add d s t =>
      obtain ⟨x,y,hx,hy,hm⟩ := stepInst_add_inv hs
      subst a
      simp [transition, setBit, component, instDst, hm, hx, hy, memGet_memSet_eq,
        qOfPoly_polyAdd, qAdd]
    | sub d s t =>
      obtain ⟨x,y,hx,hy,hm⟩ := stepInst_sub_inv hs
      subst a
      simp [transition, setBit, component, instDst, hm, hx, hy, memGet_memSet_eq,
        qOfPoly_polySub, qAdd]
    | mul d s t =>
      subst a
      simp [transition, setBit, instDst]
  · have he := stepInst_other_eq hs h
    cases i <;> simp only [instDst] at h <;> simpa [transition, setBit, h, component] using
      congrArg (fun val : Option Poly => qOfPoly (val.getD []) u v) he.symm

private theorem transition_split (u v : Fin 32) (n : Mem) (a b : Nat → Bool) (i : Inst) :
    transition u v true n (fun d => bxor (a d) (b d)) i = fun d =>
      bxor (transition u v false n a i d) (transition u v true n b i d) := by
  funext d
  cases i <;> simp only [transition, setBit] <;> split
  all_goals try simp [false_bxor]
  all_goals rename_i s t _
  all_goals cases a s <;> cases a t <;> cases b s <;> cases b t <;> rfl

private theorem replay_split (u v : Fin 32) (post : List Inst)
    {m f : Mem} {c cf : Nat} (hr : runOps m c post = some (f,cf))
    (a b : Nat → Bool) (hab : (fun d => bxor (a d) (b d)) = component u v m) :
    ∀ d, component u v f d = bxor (replay u v false post m a d) (replay u v true post m b d) := by
  induction post generalizing m c a b with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    intro d
    exact (congrFun hab d).symm
  | cons i rest ih =>
    simp only [runOps] at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some state =>
      obtain ⟨n,cn⟩ := state
      rw [hs] at hr
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      have hnext := component_step u v hs
      rw [← hab, transition_split] at hnext
      simpa only [replay, hs0] using ih hr _ _ hnext

theorem output_split (u v : Fin 32) (post : List Inst)
    {m f : Mem} {c cf : Nat} (hr : runOps m c post = some (f,cf)) (d : Nat) :
    component u v f d = bxor (retained u v m post d) (recomputed u v m post d) :=
  replay_split u v post hr _ _ (funext fun _ => bxor_false _) d

/-- A read of a cut version occurs before a write to that address. A stable
    output supplies the corresponding exit occurrence. -/
def cutRead (post : List Inst) (out a : Nat) : Prop :=
  (∃ pre i rest, post = pre ++ i :: rest ∧ a ∈ instSrcs i ∧ a ∉ pre.map instDst) ∨
    (a = out ∧ a ∉ post.map instDst)

private theorem cutRead_cons {i : Inst} {rest : List Inst} {out a : Nat}
    (hne : a ≠ instDst i) (h : cutRead rest out a) : cutRead (i :: rest) out a := by
  rcases h with ⟨pre,j,tail,he,hs,hn⟩ | ⟨rfl,hn⟩
  · exact Or.inl ⟨i :: pre,j,tail,by simp [he],hs,by simp [hne,hn]⟩
  · exact Or.inr ⟨rfl, by simp [hne,hn]⟩

private theorem headRead {i : Inst} {rest : List Inst} (out : Nat) {a : Nat}
    (hs : a ∈ instSrcs i) : cutRead (i :: rest) out a :=
  Or.inl ⟨[],i,rest,rfl,hs,by simp⟩

private theorem transition_hit (u v : Fin 32) (inject : Bool) (n : Mem)
    (bits : Nat → Bool) (i : Inst) (a : Nat) (h : transition u v inject n bits i a = true) :
    (a ≠ instDst i ∧ bits a = true) ∨ (∃ s, s ∈ instSrcs i ∧ bits s = true) ∨
      (inject = true ∧ isMulInst i = true ∧ a = instDst i ∧ component u v n a = true) := by
  by_cases he : a = instDst i
  · right
    cases i with
    | mul d s t =>
      subst a
      exact Or.inr (by simpa [transition, setBit, instDst, isMulInst] using h)
    | copy d s =>
      subst a
      exact Or.inl ⟨s, by simp [instSrcs], by simpa [transition, setBit, instDst] using h⟩
    | add d s t | sub d s t =>
      subst a
      simp only [transition, instDst, setBit, ite_true] at h
      left
      cases hs : bits s
      · exact ⟨t, by simp [instSrcs], by simpa [hs, false_bxor] using h⟩
      · exact ⟨s, by simp [instSrcs], hs⟩
  · exact Or.inl ⟨he, by cases i <;> simp only [instDst] at he <;> simpa [transition, setBit, he] using h⟩

/-- A real multiplication in the suffix, identified by its prefix and by its
    physical destination read before overwrite (or its exit occurrence). -/
def production (u v : Fin 32) (m : Mem) (c : Nat) (post : List Inst)
    (out : Nat) (atAddr : Nat → Prop) : Prop :=
  ∃ pre i rest before cb after ca, post = pre ++ i :: rest ∧
    runOps m c pre = some (before,cb) ∧ stepInst before cb i = some (after,ca) ∧
    isMulInst i = true ∧ component u v after (instDst i) = true ∧
    cutRead rest out (instDst i) ∧ atAddr (instDst i)

private theorem replay_origin (u v : Fin 32) (inject : Bool) (post : List Inst)
    {m f : Mem} {c cf : Nat} (hr : runOps m c post = some (f,cf))
    (bits : Nat → Bool) (d : Nat) (h : replay u v inject post m bits d = true) :
    (∃ a, bits a = true ∧ cutRead post d a) ∨
      (inject = true ∧ production u v m c post d (fun _ => True)) := by
  induction post generalizing m c bits with
  | nil => exact Or.inl ⟨d,h,Or.inr ⟨rfl, by simp⟩⟩
  | cons i rest ih =>
    simp only [runOps] at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some state =>
      obtain ⟨n,cn⟩ := state
      rw [hs] at hr
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      simp only [replay, hs0] at h
      rcases ih hr _ h with ⟨a,ha,read⟩ | ⟨hi,pre,j,tail,b,cb,n',cn',he,hpre,hj,hm,hq,huse,_⟩
      · rcases transition_hit u v inject n bits i a ha with ⟨hne,hbit⟩ | ⟨s,hsrc,hbit⟩ |
          ⟨hi,hm,he,hq⟩
        · exact Or.inl ⟨a,hbit,cutRead_cons hne read⟩
        · exact Or.inl ⟨s,hbit,headRead d hsrc⟩
        · subst a
          exact Or.inr ⟨hi,[],i,rest,m,c,n,cn,rfl,rfl,hs,hm,hq,read,trivial⟩
      · exact Or.inr ⟨hi,i::pre,j,tail,b,cb,n',cn',by simp [he],
          by simpa only [runOps,hs] using hpre,hj,hm,hq,huse,trivial⟩

/-- The cut contribution and the fresh contribution form exclusive parity
    branches. Each branch identifies an actual physical occurrence. -/
theorem retained_or_recomputed (u v : Fin 32) (post : List Inst)
    {m f : Mem} {c cf : Nat} (hr : runOps m c post = some (f,cf)) (d : Nat)
    (hout : component u v f d = true) :
    (retained u v m post d = true ∧ recomputed u v m post d = false ∧
      ∃ a, component u v m a = true ∧ cutRead post d a) ∨
    (retained u v m post d = false ∧ recomputed u v m post d = true ∧
      production u v m c post d (fun _ => True)) := by
  have h := (output_split u v post hr d).symm.trans hout
  cases ht : retained u v m post d <;> rw [ht] at h
  · rw [false_bxor] at h
    rcases replay_origin u v true post hr (fun _ => false) d h with ⟨_,bad,_⟩ | ⟨_,hn⟩
    · contradiction
    · exact Or.inr ⟨rfl,h,hn⟩
  · have hf : recomputed u v m post d = false := by
      cases he : recomputed u v m post d
      · rfl
      · rw [he] at h; contradiction
    rcases replay_origin u v false post hr (component u v m) d ht with hn | ⟨bad,_⟩
    · exact Or.inl ⟨rfl,hf,hn⟩
    · contradiction

/-- Tag occurrences with the addresses already written in the suffix.
    A read by an in-place instruction precedes its own write. -/
private def readEvents (S : Nat) (outs written : List Nat) :
    List Inst → List (Nat × Bool)
  | [] => (outs.filter fun a => S < a).map fun a => (a, written.contains a)
  | i :: rest =>
    ((instSrcs i).filter fun a => S < a).map (fun a => (a, written.contains a)) ++
      readEvents S outs (instDst i :: written) rest

private theorem high_length (S : Nat) (xs : List Nat) :
    (xs.filter fun a => S < a).length = countGt S xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases ha : S < a <;> simp [List.filter, countGt, sumList_cons, ha, b2n] at ih ⊢ <;> omega

private theorem events_length (S : Nat) (outs written : List Nat) (ops : List Inst) :
    (readEvents S outs written ops).length = countGt S (allSrcs ops ++ outs) := by
  induction ops generalizing written with
  | nil => simpa [readEvents, allSrcs] using high_length S outs
  | cons i rest ih =>
    simp [readEvents, allSrcs, high_length, countGt_append, ih]

private theorem events_append (S : Nat) (outs written : List Nat) (pre post : List Inst) :
    readEvents S outs (pre.reverse.map instDst ++ written) post ⊆
      readEvents S outs written (pre ++ post) := by
  induction pre generalizing written with
  | nil => simp
  | cons i rest ih =>
    intro x hx
    apply List.mem_append_right
    apply ih (instDst i :: written)
    simpa [List.reverse_cons, List.append_assoc] using hx

private theorem cut_event (S : Nat) (outs written : List Nat) (post : List Inst)
    {a : Nat} (ha : S < a) (hl : a ∈ liveAt post outs) :
    (a, written.contains a) ∈ readEvents S outs written post := by
  induction post generalizing written with
  | nil =>
    have hout : a ∈ outs := by simpa [liveAt, readBeforeWrite] using hl
    simp only [readEvents, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨a, ⟨hout,ha⟩, rfl⟩
  | cons i rest ih =>
    have h : a ∈ instSrcs i ∨ (a ∈ liveAt rest outs ∧ a ≠ instDst i) := by
      simpa [liveAt, readBeforeWrite, List.mem_append, and_or_left, or_assoc,
        and_left_comm, and_comm] using hl
    rcases h with h | ⟨hl,hne⟩
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨a, by simp [h,ha], rfl⟩)
    · apply List.mem_append_right
      simpa [List.contains_cons, hne] using ih (instDst i :: written) hl

private theorem witness_live {post : List Inst} {out a : Nat} {outs : List Nat}
    (ho : out ∈ outs) (h : cutRead post out a) : a ∈ liveAt post outs := by
  rcases h with ⟨pre,i,rest,rfl,hs,hn⟩ | ⟨rfl,hn⟩
  · induction pre with
    | nil => exact mem_liveAt_of_src _ _ hs
    | cons j pre ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hn
      exact mem_liveAt_of_ne_dst _ _ (ih hn.2) hn.1
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨ho, decide_eq_true hn⟩)

private theorem dedup_nodup (xs : List Nat) : (dedupNat xs).Nodup := by
  have aux (ys : List Nat) (h : NoDup ys) : ys.Nodup := by
    induction ys with
    | nil => exact List.Pairwise.nil
    | cons a ys ih => exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
  exact aux _ (noDup_dedupNat _)

/-- Every high cut address costs one physical occurrence. A second read of a
    high retained address costs another, even if both reads use one version. -/
theorem repeated_address_adds_read (post : List Inst) (outs : List Nat) (S a : Nat)
    (ha : S < a) (htwo : 2 ≤ (allSrcs post ++ outs).count a) :
    countGt S (liveTau post outs) + 1 ≤ countGt S (allSrcs post ++ outs) := by
  let xs := (allSrcs post ++ outs).filter (fun b => S < b)
  let cut := (liveTau post outs).filter (fun b => S < b)
  have hx : 2 ≤ xs.count a := by
    change 2 ≤ ((allSrcs post ++ outs).filter (fun b => decide (S < b))).count a
    rw [List.count_filter (p := fun b => decide (S < b)) (decide_eq_true ha)]
    exact htwo
  have hn : cut.Nodup := List.Nodup.sublist (List.filter_sublist ..) (dedup_nodup _)
  have hsub : cut ⊆ xs.erase a := by
    intro b hb
    by_cases h : b = a
    · subst b
      apply List.count_pos_iff.mp
      rw [List.count_erase]
      simp only [beq_self_eq_true, ite_true]
      omega
    · apply (List.mem_erase_of_ne h).mpr
      obtain ⟨hl,hh⟩ := List.mem_filter.mp hb
      exact List.mem_filter.mpr ⟨liveAt_sub_allSrcs_append_outs _ _ ((mem_dedupNat _).mp hl), hh⟩
  have hlen := hn.length_le_of_subset hsub
  have hmem : a ∈ xs := List.count_pos_iff.mp (by omega)
  rw [List.length_erase_of_mem hmem] at hlen
  have hcut : cut.length = countGt S (liveTau post outs) := high_length _ _
  have hxs : xs.length = countGt S (allSrcs post ++ outs) := high_length _ _
  have hpos : 1 ≤ xs.length := by
    have hcount := List.count_le_length (a := a) (l := xs)
    omega
  omega

/-- A charged read of a newly produced high value is additional to every
    high cut address, even when the same physical address occurs in both. -/
theorem newProduction_adds_read (u v : Fin 32) {m : Mem} {c : Nat}
    {post : List Inst} {out : Nat} (outs : List Nat) (ho : out ∈ outs) (S : Nat)
    (hnew : production u v m c post out (fun a => S < a)) :
    countGt S (liveTau post outs) + 1 ≤ countGt S (allSrcs post ++ outs) := by
  obtain ⟨pre,i,rest,_,_,_,_,rfl,_,_,_,_,huse,hhigh⟩ := hnew
  let ops := pre ++ i :: rest
  let cut := (liveTau ops outs).filter (fun a => S < a)
  let tagged := cut.map (fun a => (a,false))
  have hf : (instDst i, true) ∈ readEvents S outs [] ops := by
    have hm := cut_event S outs (instDst i :: pre.reverse.map instDst) rest hhigh
      (witness_live ho huse)
    have hx : (instDst i, true) ∈ readEvents S outs ((pre ++ [i]).reverse.map instDst ++ []) rest := by
      simpa [List.reverse_append] using hm
    simpa [ops, List.append_assoc] using events_append S outs [] (pre ++ [i]) rest hx
  have hs : (instDst i, true) :: tagged ⊆ readEvents S outs [] ops := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hf
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      have hd := List.mem_filter.mp ha
      exact cut_event S outs [] ops (of_decide_eq_true hd.2)
        ((mem_dedupNat _).mp hd.1)
  have hn : ((instDst i, true) :: tagged).Nodup := by
    rw [List.nodup_cons]
    refine ⟨by simp [tagged], ?_⟩
    have hcut : cut.Nodup := List.Nodup.sublist (List.filter_sublist ..) (dedup_nodup _)
    exact hcut.map _ (fun a b h e => h (congrArg Prod.fst e))
  simpa [tagged, cut, ops, events_length, high_length, Nat.add_comm] using
    hn.length_le_of_subset hs

/-- With exactly the read capacity of the cut, the retained high address can
    occur only once and a fresh product must be read at a low address. -/
theorem saturated_branch (u v : Fin 32) (post : List Inst) (outs : List Nat) (S : Nat)
    {m f : Mem} {c cf : Nat} (hr : runOps m c post = some (f,cf))
    (d : Nat) (ho : d ∈ outs) (hout : component u v f d = true)
    (hcap : countGt S (allSrcs post ++ outs) ≤ countGt S (liveTau post outs)) :
    (retained u v m post d = true ∧
      ∃ a, component u v m a = true ∧ cutRead post d a ∧
        (S < a → (allSrcs post ++ outs).count a = 1)) ∨
    (retained u v m post d = false ∧ production u v m c post d (fun a => a ≤ S)) := by
  rcases retained_or_recomputed u v post hr d hout with ⟨hret,_,a,hq,hread⟩ | ⟨hret,_,hprod⟩
  · refine Or.inl ⟨hret,a,hq,hread,?_⟩
    intro ha
    have hmem := liveAt_sub_allSrcs_append_outs post outs (witness_live ho hread)
    have hpos := List.count_pos_iff.mpr hmem
    by_cases he : (allSrcs post ++ outs).count a = 1
    · exact he
    have hadd := repeated_address_adds_read post outs S a ha (by omega)
    omega
  · obtain ⟨pre,i,rest,b,cb,n,cn,hpost,hpre,hi,hm,hq,huse,_⟩ := hprod
    refine Or.inr ⟨hret,pre,i,rest,b,cb,n,cn,hpost,hpre,hi,hm,hq,huse,?_⟩
    by_cases hhigh : instDst i ≤ S
    · exact hhigh
    have hnew : production u v m c post d (fun a => S < a) :=
      ⟨pre,i,rest,b,cb,n,cn,hpost,hpre,hi,hm,hq,huse,by omega⟩
    have hadd := newProduction_adds_read u v outs ho S hnew
    omega

/-- Apply both charges at a common width-35 cut with ten high reads. -/
theorem width35_branch (u v : Fin 32) (post : List Inst) (outs : List Nat)
    {m f : Mem} {c cf : Nat} (hr : runOps m c post = some (f,cf))
    (d : Nat) (ho : d ∈ outs) (hout : component u v f d = true)
    (hwidth : 35 ≤ (liveTau post outs).length)
    (hpos : ∀ a ∈ outs, a ≥ 1) (hhigh : countGt 25 (allSrcs post ++ outs) ≤ 10) :
    (retained u v m post d = true ∧
      ∃ a, component u v m a = true ∧ cutRead post d a ∧
        (25 < a → (allSrcs post ++ outs).count a = 1)) ∨
    (retained u v m post d = false ∧ production u v m c post d (fun a => a ≤ 25)) := by
  have hposCut : ∀ a ∈ liveTau post outs, a ≥ 1 := by
    intro a ha
    have hm := liveAt_sub_allSrcs_append_outs _ _ ((mem_dedupNat _).mp ha)
    rcases List.mem_append.mp hm with ha | ha
    · exact allSrcs_pos_of_runOps post hr a ha
    · exact hpos a ha
  have hcut := countGt_ge_sub 25 (liveTau post outs) hposCut (noDup_dedupNat _)
  exact saturated_branch u v post outs 25 hr d ho hout (by omega)

/-- Read slots above the threshold whose version was written strictly after the cut.
The list keeps multiplicity, including reads in two slots of the same instruction. -/
def newReadCount (S : Nat) (post : List Inst) (outs : List Nat) : Nat :=
  ((readEvents S outs [] post).filter Prod.snd).length

private theorem length_partition (xs : List (Nat × Bool)) :
    (xs.filter fun x => !x.2).length + (xs.filter Prod.snd).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : x.2 <;> simp [h] <;> omega

/-- The cut charge is supported entirely by reads before an address's first
suffix write. Prefix reads and all reads of newly written versions are additive. -/
theorem prefix_cut_new_reads (S : Nat) (pre post : List Inst) (outs : List Nat) :
    countGt S (allSrcs pre) + countGt S (liveTau post outs) + newReadCount S post outs ≤
      countGt S (allSrcs (pre ++ post) ++ outs) := by
  let events := readEvents S outs [] post
  let cut := (liveTau post outs).filter (fun a => S < a)
  let tagged := cut.map (fun a => (a, false))
  have hnCut : cut.Nodup :=
    List.Nodup.sublist (List.filter_sublist ..) (dedup_nodup _)
  have hn : tagged.Nodup := hnCut.map _ (fun _ _ h e => h (congrArg Prod.fst e))
  have hs : tagged ⊆ events.filter (fun x => !x.2) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hl,hh⟩ := List.mem_filter.mp ha
    apply List.mem_filter.mpr
    exact ⟨cut_event S outs [] post (of_decide_eq_true hh) ((mem_dedupNat _).mp hl), rfl⟩
  have hc := hn.length_le_of_subset hs
  simp only [tagged, List.length_map, cut, high_length] at hc
  have he := events_length S outs [] post
  have hpart := length_partition events
  change events.length = _ at he
  rw [allSrcs_append, List.append_assoc, countGt_append]
  change _ + _ + (events.filter Prod.snd).length ≤ _
  omega

/-- A fresh multiplication can itself incur a new-version read, even if its
result is put in a cheap cell. The operand write must precede the producer. -/
theorem new_operand_read (S : Nat) (begin middle tail : List Inst) (w i : Inst)
    (outs : List Nat) (hhigh : S < instDst w) (hsrc : instDst w ∈ instSrcs i) :
    1 ≤ newReadCount S (begin ++ w :: middle ++ i :: tail) outs := by
  let p := begin ++ w :: middle
  have hw : instDst w ∈ p.reverse.map instDst := by simp [p]
  have hm : (instDst w, true) ∈ readEvents S outs (p.reverse.map instDst ++ []) (i :: tail) := by
    apply List.mem_append_left
    refine List.mem_map.mpr ⟨instDst w, List.mem_filter.mpr ⟨hsrc, decide_eq_true hhigh⟩, ?_⟩
    rw [List.append_nil, List.contains_iff_mem.mpr hw]
  have he := events_append S outs [] p (i :: tail) hm
  have hh : (instDst w, true) ∈ (readEvents S outs [] (p ++ i :: tail)).filter Prod.snd :=
    List.mem_filter.mpr ⟨he,rfl⟩
  have hp : 1 ≤ _ := List.length_pos_of_mem hh
  simpa only [newReadCount, p, List.append_assoc, List.cons_append] using hp

/-- At saturation there are no high prefix reads and no reads of high versions
created in the suffix. Both claims concern slots, including final exits. -/
theorem saturated_read_slots (S width slack : Nat) (pre post : List Inst) (outs : List Nat)
    (hpos : ∀ a ∈ liveTau post outs, 1 ≤ a)
    (hwidth : width ≤ (liveTau post outs).length)
    (hbudget : countGt S (allSrcs (pre ++ post) ++ outs) ≤ width - S + slack) :
    countGt S (allSrcs pre) + newReadCount S post outs ≤ slack := by
  have hcut := countGt_ge_sub S (liveTau post outs) hpos (noDup_dedupNat _)
  have hall := prefix_cut_new_reads S pre post outs
  omega

private theorem high_mem_positive (S a : Nat) (xs : List Nat)
    (hhigh : S < a) (hm : a ∈ xs) : 1 ≤ countGt S xs := by
  have hf : a ∈ xs.filter (fun b => decide (S < b)) :=
    List.mem_filter.mpr ⟨hm, decide_eq_true hhigh⟩
  have hp : 1 ≤ _ := List.length_pos_of_mem hf
  simpa only [high_length] using hp

private theorem src_in_allSrcs {a : Nat} {i : Inst} {ops : List Inst}
    (hi : i ∈ ops) (ha : a ∈ instSrcs i) : a ∈ allSrcs ops := by
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem hi
  rw [allSrcs_append]
  exact List.mem_append_right _ (List.mem_append_left _ ha)

/-- A high operand of any suffix producer must come directly from the cut
when there is no budget for reads of newly written high versions. -/
theorem high_operand_from_cut (S : Nat) (before tail : List Inst) (i : Inst) (outs : List Nat)
    (hbudget : newReadCount S (before ++ i :: tail) outs = 0)
    {a : Nat} (hhigh : S < a) (hsrc : a ∈ instSrcs i) : a ∉ before.map instDst := by
  intro hw
  obtain ⟨w,hwBefore,rfl⟩ := List.mem_map.mp hw
  obtain ⟨begin,middle,rfl⟩ := List.append_of_mem hwBefore
  have hc := new_operand_read S begin middle tail w i outs hhigh hsrc
  simp only [List.append_assoc, List.cons_append] at hbudget hc
  omega

/-- A source which is unique when it is born and overwritten before the cut
must be read in the intervening prefix if its coefficient survives from the cut.
The no-injection hypothesis permits even cancellation among intervening products. -/
theorem discarded_retention_prefix_read (u v : Fin 32) (between post : List Inst)
    {birth cut : Mem} {c cb : Nat} (hbetween : runOps birth c between = some (cut,cb))
    (old out : Nat) (hunique : ∀ a, component u v birth a = true → a = old)
    (hdiscard : old ∈ between.map instDst)
    (hquiet : ∀ a, recomputed u v birth between a = false)
    (hcarry : ∃ a, component u v cut a = true ∧ cutRead post out a) :
    old ∈ allSrcs between := by
  obtain ⟨a,ha,_⟩ := hcarry
  have ht := output_split u v between hbetween a
  rw [ha, hquiet a, bxor_false] at ht
  have hr := replay_origin u v false between hbetween (component u v birth) a ht.symm
  rcases hr with ⟨s,hs,hread⟩ | ⟨bad,_⟩
  · have he := hunique s hs
    subst s
    rcases hread with ⟨pre,i,tail,he,hs,_⟩ | ⟨_,hn⟩
    · apply src_in_allSrcs _ hs
      simp [he]
    · exact False.elim (hn hdiscard)
  · contradiction

/-- One discarded coefficient at a width-35 cut with ten high reads. The
retention branch has a real pre-cut read at a cheap address. The recomputation
branch has a fresh producer whose high operands still hold their cut versions. -/
theorem discarded_width35_branches (u v : Fin 32) (early between post : List Inst)
    (outs : List Nat) {birth cut final : Mem} {c cb cf : Nat}
    (hbetween : runOps birth c between = some (cut,cb))
    (hpost : runOps cut cb post = some (final,cf))
    (old out : Nat) (ho : out ∈ outs) (hout : component u v final out = true)
    (hunique : ∀ a, component u v birth a = true → a = old)
    (hdiscard : old ∈ between.map instDst)
    (hquiet : ∀ a, recomputed u v birth between a = false)
    (hwidth : 35 ≤ (liveTau post outs).length)
    (hpos : ∀ a ∈ outs, 1 ≤ a)
    (hbudget : countGt 25 (allSrcs ((early ++ between) ++ post) ++ outs) ≤ 10) :
    (retained u v cut post out = true ∧ old ∈ allSrcs between ∧ old ≤ 25) ∨
      (retained u v cut post out = false ∧
        ∃ pre i rest before cb' after ca, post = pre ++ i :: rest ∧
          runOps cut cb pre = some (before,cb') ∧ stepInst before cb' i = some (after,ca) ∧
          isMulInst i = true ∧ component u v after (instDst i) = true ∧
          cutRead rest out (instDst i) ∧ instDst i ≤ 25 ∧
          ∀ a ∈ instSrcs i, 25 < a → a ∉ pre.map instDst) := by
  have hp : ∀ a ∈ liveTau post outs, 1 ≤ a := by
    intro a ha
    have hm := liveAt_sub_allSrcs_append_outs _ _ ((mem_dedupNat _).mp ha)
    rcases List.mem_append.mp hm with hm | hm
    · exact allSrcs_pos_of_runOps post hpost a hm
    · exact hpos a hm
  have hslots := saturated_read_slots 25 35 0 (early ++ between) post outs hp hwidth
    (by simpa using hbudget)
  have hsuffix : countGt 25 (allSrcs post ++ outs) ≤ 10 := by
    rw [allSrcs_append, List.append_assoc, countGt_append] at hbudget
    omega
  rcases width35_branch u v post outs hpost out ho hout hwidth hpos hsuffix with
    ⟨hret,a,ha,hread,_⟩ | ⟨hret,hprod⟩
  · have hreadOld := discarded_retention_prefix_read u v between post hbetween old out
      hunique hdiscard hquiet ⟨a,ha,hread⟩
    refine Or.inl ⟨hret,hreadOld,?_⟩
    by_cases hh : old ≤ 25
    · exact hh
    · have h := high_mem_positive 25 old (allSrcs between) (by omega) hreadOld
      rw [allSrcs_append, countGt_append] at hslots
      omega
  · obtain ⟨pre,i,rest,before,cb',after,ca,he,hpre,hi,hm,hq,hr,hcheap⟩ := hprod
    refine Or.inr ⟨hret,pre,i,rest,before,cb',after,ca,he,hpre,hi,hm,hq,hr,hcheap,?_⟩
    intro a ha hh
    apply high_operand_from_cut 25 pre rest i outs _ hh ha
    rw [← he]
    omega

/-- A later multiplication can spend two post-cut read slots in a single
operation, including when both operand slots use the same address. -/
theorem new_mul_two_reads (S : Nat) (pre rest : List Inst) (outs : List Nat)
    (d a b : Nat) (ha : S < a) (hb : S < b)
    (hwa : a ∈ pre.map instDst) (hwb : b ∈ pre.map instDst) :
    2 ≤ newReadCount S (pre ++ .mul d a b :: rest) outs := by
  have suffix (before after : List Inst) (written : List Nat) :
      ∃ first, readEvents S outs written (before ++ after) =
        first ++ readEvents S outs (before.reverse.map instDst ++ written) after := by
    induction before generalizing written with
    | nil => exact ⟨[], rfl⟩
    | cons i is ih =>
      obtain ⟨first, hf⟩ := ih (instDst i :: written)
      let slots := ((instSrcs i).filter fun x => S < x).map
        (fun x => (x, written.contains x))
      refine ⟨slots ++ first, ?_⟩
      simp only [slots, List.cons_append, readEvents, hf, List.reverse_cons, List.map_append,
        List.map_cons, List.map_nil, List.append_assoc, List.nil_append]
  obtain ⟨first,hfirst⟩ := suffix pre (.mul d a b :: rest) []
  have hca : (pre.reverse.map instDst ++ []).contains a = true :=
    List.contains_iff_mem.mpr (by simpa using hwa)
  have hcb : (pre.reverse.map instDst ++ []).contains b = true :=
    List.contains_iff_mem.mpr (by simpa using hwb)
  unfold newReadCount
  rw [hfirst]
  simp only [readEvents, instSrcs, List.filter_cons, decide_eq_true ha, decide_eq_true hb,
    List.map_cons, List.map_nil, List.filter_nil, hca, hcb, List.filter_append,
    List.cons_append, List.nil_append, List.length_append, List.length_cons,
    ite_true]
  omega


private theorem discarded_read_in_prefix (pre post : List Inst) {a : Nat}
    (hw : a ∈ pre.map instDst) (hr : a ∈ readBeforeWrite (pre ++ post)) :
    a ∈ allSrcs pre := by
  induction pre with
  | nil => simp at hw
  | cons i rest ih =>
    simp only [List.cons_append, readBeforeWrite, List.mem_append, List.mem_filter,
      decide_eq_true_eq] at hr
    rcases hr with hs | ⟨hs,hne⟩
    · exact List.mem_append_left _ hs
    · have hw' : a ∈ rest.map instDst := by simpa [hne] using hw
      exact List.mem_append_right _ (ih hw' hs)

/-- Partition at the birth of the discarded component. This form permits
intervening injections before the cut: any such producer belongs to recomputation. -/
theorem discarded_birth_branches (u v : Fin 32) (pre post : List Inst)
    {birth final : Mem} {c cf : Nat} (hr : runOps birth c (pre ++ post) = some (final,cf))
    (old out : Nat) (outs : List Nat) (ho : out ∈ outs)
    (hout : component u v final out = true)
    (hunique : ∀ a, component u v birth a = true → a = old)
    (hw : old ∈ pre.map instDst) :
    (retained u v birth (pre ++ post) out = true ∧ old ∈ allSrcs pre) ∨
      (retained u v birth (pre ++ post) out = false ∧
        production u v birth c (pre ++ post) out (fun _ => True)) := by
  rcases retained_or_recomputed u v (pre ++ post) hr out hout with
    ⟨hret,_,a,ha,hread⟩ | ⟨hret,_,hprod⟩
  · have he := hunique a ha
    subst a
    have hl := witness_live ho hread
    rcases List.mem_append.mp hl with hport | hexit
    · exact Or.inl ⟨hret, discarded_read_in_prefix pre post hw hport⟩
    · have hn := of_decide_eq_true (List.mem_filter.mp hexit).2
      exact False.elim (hn (by simp [hw]))
  · exact Or.inr ⟨hret,hprod⟩

end Matmul4x4.Proofs.QuadraticLifetime
