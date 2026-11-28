import Matmul4x4.Proofs.SpaceTime

namespace Matmul4x4.Proofs.LastEntryRead

open Matmul4x4.Spec Matmul4x4.Proofs.TierDecomp Matmul4x4.Proofs.SpaceTime

/-- Output-live reads of the versions at entry, recorded with zero-based positions.
The exit read positions are the length of the suffix. Reads at an instruction
precede its write, so a self-overwrite can still demand the entry version. -/
def entryReads : List Inst → List Nat → List (Nat × Nat)
  | [], targets => targets.map (·, 0)
  | i :: rest, targets =>
    let later := entryReads rest targets
    let carried := (later.filter (fun port => port.1 != instDst i)).map
      (fun port => (port.1, port.2 + 1))
    if later.any (fun port => port.1 == instDst i) then
      carried ++ (instSrcs i).map (·, 0)
    else carried

def lastEntryRead (ops : List Inst) (targets : List Nat) (a : Nat) : Option Nat :=
  ((entryReads ops targets).filterMap
    (fun port => if port.1 = a then some port.2 else none)).max?

/-- Every returned position really reads the entry version: earlier writes to
the same address remove all subsequent reads from this entry's demand. -/
theorem entryRead_is_read {ops : List Inst} {targets : List Nat} {a t : Nat}
    (h : (a,t) ∈ entryReads ops targets) :
    ((∃ i, ops[t]? = some i ∧ a ∈ instSrcs i) ∨ (t = ops.length ∧ a ∈ targets)) ∧
    ∀ i ∈ ops.take t, instDst i ≠ a := by
  induction ops generalizing a t with
  | nil =>
    obtain ⟨b,hb,he⟩ := List.mem_map.mp h
    cases he
    exact ⟨Or.inr ⟨rfl,hb⟩,by simp⟩
  | cons i rest ih =>
    let carried := ((entryReads rest targets).filter (fun p => p.1 != instDst i)).map
      (fun p => (p.1,p.2+1))
    have hor : (a,t) ∈ carried ∨ (a,t) ∈ (instSrcs i).map (·,0) := by
      change (a,t) ∈ (if (entryReads rest targets).any (fun p => p.1 == instDst i)
        then carried ++ (instSrcs i).map (·,0) else carried) at h
      split at h
      · exact List.mem_append.mp h
      · exact Or.inl h
    rcases hor with hcar | hnow
    · obtain ⟨⟨b,s⟩,hs,he⟩ := List.mem_map.mp hcar
      cases he
      obtain ⟨hd,hne⟩ := List.mem_filter.mp hs
      have hn : instDst i ≠ b := by simpa [ne_comm] using hne
      obtain ⟨hread,hprev⟩ := ih hd
      constructor
      · rcases hread with ⟨j,hj,hsrc⟩ | ⟨he,hout⟩
        · exact Or.inl ⟨j,by simpa using hj,hsrc⟩
        · exact Or.inr ⟨by simp [he],hout⟩
      · intro j hj
        rw [List.take_succ_cons, List.mem_cons] at hj
        rcases hj with rfl | hj
        · exact hn
        · exact hprev j hj
    · obtain ⟨b,hb,he⟩ := List.mem_map.mp hnow
      cases he
      exact ⟨Or.inl ⟨i,rfl,hb⟩,by simp⟩

/-- The reported last read is attained and is at least every other demanded
position for the same entry version. -/
theorem lastEntryRead_spec {ops : List Inst} {targets : List Nat} {a t : Nat}
    (h : lastEntryRead ops targets a = some t) :
    (a,t) ∈ entryReads ops targets ∧
      ∀ s, (a,s) ∈ entryReads ops targets → s ≤ t := by
  obtain ⟨hm,hmx⟩ := List.max?_eq_some_iff.mp h
  constructor
  · obtain ⟨⟨b,s⟩,hs,hbe⟩ := List.mem_filterMap.mp hm
    by_cases he : b = a
    · simp [he] at hbe
      simpa [he,hbe] using hs
    · simp [he] at hbe
  · intro s hs
    exact hmx s (List.mem_filterMap.mpr ⟨(a,s),hs,by simp⟩)

private theorem step_dst_agrees {i : Inst} {m n m' n' : Mem} {c d c' d' : Nat}
    (hm : stepInst m c i = some (m', c')) (hn : stepInst n d i = some (n', d'))
    (agree : ∀ a ∈ instSrcs i, memGet m a = memGet n a) :
    memGet m' (instDst i) = memGet n' (instDst i) := by
  cases i with
  | copy dst s =>
    obtain ⟨x,hx,rfl⟩ := stepInst_copy_inv hm
    obtain ⟨y,hy,rfl⟩ := stepInst_copy_inv hn
    have hs := agree s (by simp [instSrcs])
    rw [hx,hy,Option.some.injEq] at hs
    simp [memGet_memSet_eq,instDst,hs]
  | add dst s t =>
    obtain ⟨x,y,hx,hy,rfl⟩ := stepInst_add_inv hm
    obtain ⟨u,v,hu,hv,rfl⟩ := stepInst_add_inv hn
    have hs := agree s (by simp [instSrcs])
    have ht := agree t (by simp [instSrcs])
    rw [hx,hu,Option.some.injEq] at hs
    rw [hy,hv,Option.some.injEq] at ht
    simp [memGet_memSet_eq,instDst,hs,ht]
  | sub dst s t =>
    obtain ⟨x,y,hx,hy,rfl⟩ := stepInst_sub_inv hm
    obtain ⟨u,v,hu,hv,rfl⟩ := stepInst_sub_inv hn
    have hs := agree s (by simp [instSrcs])
    have ht := agree t (by simp [instSrcs])
    rw [hx,hu,Option.some.injEq] at hs
    rw [hy,hv,Option.some.injEq] at ht
    simp [memGet_memSet_eq,instDst,hs,ht]
  | mul dst s t =>
    obtain ⟨x,y,p,hx,hy,hp,rfl⟩ := stepInst_mul_inv hm
    obtain ⟨u,v,q,hu,hv,hq,rfl⟩ := stepInst_mul_inv hn
    have hs := agree s (by simp [instSrcs])
    have ht := agree t (by simp [instSrcs])
    rw [hx,hu,Option.some.injEq] at hs
    rw [hy,hv,Option.some.injEq] at ht
    rw [hs,ht,hq,Option.some.injEq] at hp
    simp [memGet_memSet_eq,instDst,hp]

/-- Agreement on output-live read ports of the entry versions suffices for
agreement at the designated outputs, including non-linear instructions. -/
theorem outputs_agree (ops : List Inst) (targets : List Nat)
    {m n f g : Mem} {c d cf dg : Nat}
    (hm : runOps m c ops = some (f,cf)) (hn : runOps n d ops = some (g,dg))
    (agree : ∀ port ∈ entryReads ops targets, memGet m port.1 = memGet n port.1) :
    ∀ a ∈ targets, memGet f a = memGet g a := by
  induction ops generalizing m n c d with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Option.some.inj hm
    obtain ⟨rfl,rfl⟩ := Option.some.inj hn
    intro a ha
    exact agree (a,0) (by simp [entryReads,ha])
  | cons i rest ih =>
    simp only [runOps] at hm hn
    cases hms : stepInst m c i with
    | none => simp [hms] at hm
    | some left =>
      obtain ⟨m',c'⟩ := left
      rw [hms] at hm
      cases hns : stepInst n d i with
      | none => simp [hns] at hn
      | some right =>
        obtain ⟨n',d'⟩ := right
        rw [hns] at hn
        apply ih hm hn
        intro port hp
        have hdst (he : port.1 = instDst i) :
            (entryReads rest targets).any (fun p => p.1 == instDst i) = true := by
          exact List.any_eq_true.mpr ⟨port,hp,by simp [he]⟩
        by_cases he : port.1 = instDst i
        · rw [he]
          apply step_dst_agrees hms hns
          intro a ha
          apply agree (a,0)
          simp [entryReads,hdst he,ha]
        · rw [stepInst_other_eq hms he, stepInst_other_eq hns he]
          apply agree (port.1,port.2+1)
          have hc : port ∈ (entryReads rest targets).filter
              (fun p => p.1 != instDst i) := by simp [hp,he]
          have hmap : (port.1,port.2+1) ∈ ((entryReads rest targets).filter
              (fun p => p.1 != instDst i)).map (fun p => (p.1,p.2+1)) := List.mem_map.mpr ⟨port,hc,rfl⟩
          unfold entryReads
          dsimp only
          split <;> simp [hmap]

/-- A differing output requires a differing demanded entry outside the cheap
cells and any high entry addresses whose values have already been accounted for. -/
theorem differing_output_forces_uncovered_entry_read (ops : List Inst) (targets : List Nat)
    (cap : Nat) (accounted : List Nat) {m n f g : Mem} {c d cf dg : Nat}
    (hm : runOps m c ops = some (f,cf)) (hn : runOps n d ops = some (g,dg))
    (known : ∀ a, a ≤ cap ∨ a ∈ accounted → memGet m a = memGet n a)
    {out : Nat} (hOut : out ∈ targets) (different : memGet f out ≠ memGet g out) :
    ∃ a t, cap < a ∧ a ∉ accounted ∧ lastEntryRead ops targets a = some t ∧
      memGet m a ≠ memGet n a := by
  classical
  apply Classical.byContradiction
  intro h
  apply different
  apply outputs_agree ops targets hm hn _ out hOut
  intro port hp
  by_cases hl : port.1 ≤ cap
  · exact known _ (Or.inl hl)
  by_cases ha : port.1 ∈ accounted
  · exact known _ (Or.inr ha)
  have hmem : port.2 ∈ (entryReads ops targets).filterMap
      (fun p => if p.1 = port.1 then some p.2 else none) :=
    List.mem_filterMap.mpr ⟨port,hp,by simp⟩
  cases he : lastEntryRead ops targets port.1 with
  | none =>
    unfold lastEntryRead at he
    rw [List.max?_eq_none_iff] at he
    simp [he] at hmem
  | some t => exact Classical.byContradiction (fun hd => h ⟨port.1,t,by omega,ha,he,hd⟩)

/-- If the cheap boundary cannot distinguish two suffix executions with different
outputs, an output-live read of a differing high entry version is necessary.
Its last demanded read is returned by `lastEntryRead`. -/
theorem differing_output_forces_high_entry_read (ops : List Inst) (targets : List Nat)
    (cap : Nat) {m n f g : Mem} {c d cf dg : Nat}
    (hm : runOps m c ops = some (f,cf)) (hn : runOps n d ops = some (g,dg))
    (cheap : ∀ a ≤ cap, memGet m a = memGet n a)
    {out : Nat} (hOut : out ∈ targets) (different : memGet f out ≠ memGet g out) :
    ∃ a t, cap < a ∧ lastEntryRead ops targets a = some t ∧ memGet m a ≠ memGet n a := by
  obtain ⟨a,t,high,_,last,diff⟩ :=
    differing_output_forces_uncovered_entry_read ops targets cap [] hm hn
      (fun a ha => cheap a (by simpa using ha)) hOut different
  exact ⟨a,t,high,last,diff⟩

end Matmul4x4.Proofs.LastEntryRead
