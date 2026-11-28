import Matmul4x4.Proofs.CutwidthM1

namespace Matmul4x4.Proofs.LifetimeCorridor
open Spec Pigeonhole SpaceTime CutwidthM1 TierDecomp

private theorem cut_cons {i : Inst} {tail : List Inst} {outs : List Nat} {a : Nat} :
    a ∈ liveAt (i :: tail) outs →
      a ∈ instSrcs i ∨ (a ∈ liveAt tail outs ∧ a ≠ instDst i) := by
  simp only [liveAt, readBeforeWrite, List.mem_append, List.mem_filter, List.map_cons,
    List.mem_cons, decide_eq_true_eq, not_or]
  rintro ((hs | ⟨hr, hd⟩) | ⟨ho, hd, ht⟩)
  · exact Or.inl hs
  · exact Or.inr ⟨Or.inl hr, hd⟩
  · exact Or.inr ⟨Or.inr ⟨ho, ht⟩, hd⟩

private theorem cut_survives_without_read (mid tail : List Inst) (outs : List Nat)
    {a : Nat} (hl : a ∈ liveAt (mid ++ tail) outs) (hn : a ∉ allSrcs mid) :
    a ∈ liveAt tail outs ∧ a ∉ mid.map instDst := by
  induction mid with
  | nil => simpa using hl
  | cons i rest ih =>
    rcases cut_cons hl with hs | ⟨has, hd⟩
    · exact False.elim (hn (List.mem_append_left _ hs))
    · obtain ⟨ht, hw⟩ := ih has (fun h => hn (List.mem_append_right _ h))
      exact ⟨ht, by simp [hd, hw]⟩

private theorem length_high (S : Nat) (xs : List Nat) :
    (xs.filter (fun a => S < a)).length = countGt S xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    by_cases h : S < a <;> simp [h, countGt, ih] <;> omega

private theorem dedup_nodup (xs : List Nat) : (dedupNat xs).Nodup := by
  have convert (ys : List Nat) (h : Pigeonhole.NoDup ys) : ys.Nodup := by
    induction ys with
    | nil => simp
    | cons a rest ih => exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
  exact convert _ (noDup_dedupNat _)

private theorem run_join (mid tail : List Inst) {m n f : Mem} {c cn cf : Nat}
    (hm : runOps m c mid = some (n,cn)) (ht : runOps n cn tail = some (f,cf)) :
    runOps m c (mid ++ tail) = some (f,cf) := by
  induction mid generalizing m c with
  | nil =>
    have eq : (m,c) = (n,cn) := Option.some.inj hm
    cases eq
    exact ht
  | cons i rest ih =>
    simp only [List.cons_append, runOps] at hm ⊢
    cases he : stepInst m c i with
    | none => simp [he] at hm
    | some step =>
      obtain ⟨m',c'⟩ := step
      simp only [he] at hm ⊢
      exact ih hm

private theorem cut_high (p : Program) (ops : List Inst) (S : Nat)
    {m f : Mem} {c cf : Nat} (hr : runOps m c ops = some (f,cf))
    (hout : ∀ a ∈ p.outputs, a ≥ 1) :
    (liveTau ops p.outputs).length - S ≤ countGt S (liveTau ops p.outputs) ∧
    countGt S (liveTau ops p.outputs) ≤ countGt S (allSrcs ops) + exitReadsAbove S p := by
  let live := liveTau ops p.outputs
  have sub (a) (ha : a ∈ live) : a ∈ allSrcs ops ++ p.outputs :=
    liveAt_sub_allSrcs_append_outs _ _ ((mem_dedupNat _).mp ha)
  have nd : live.Nodup := dedup_nodup _
  have pos (a) (ha : a ∈ live) : 1 ≤ a := by
    rcases List.mem_append.mp (sub a ha) with h | h
    · exact allSrcs_pos_of_runOps ops hr a h
    · exact hout a h
  refine ⟨countGt_ge_sub S live pos (noDup_dedupNat _), ?_⟩
  have h : (live.filter (fun a => S < a)).length ≤
      ((allSrcs ops ++ p.outputs).filter (fun a => S < a)).length :=
    (nd.sublist (List.filter_sublist ..)).length_le_of_subset (by
      intro a ha
      obtain ⟨hm, hh⟩ := List.mem_filter.mp ha
      exact List.mem_filter.mpr ⟨sub a hm, hh⟩)
  simpa only [length_high, countGt_append, exitReadsAbove, live] using h

private theorem reads_split (p : Program) (pre mid tail : List Inst) (S : Nat)
    (hops : p.ops = pre ++ (mid ++ tail)) :
    opsReadsAbove S p =
      countGt S (allSrcs pre) + countGt S (allSrcs mid) + countGt S (allSrcs tail) := by
  simp only [opsReadsAbove, hops, sumList_append, sumList_ops_eq_countGt_allSrcs]
  omega

/-- The middle window's actual operand slots and the late cut's reserve are
    disjoint. Two above-16 reads before a width-35 cut force at least 21. -/
theorem reserve_and_window (p : Program) (pre mid tail : List Inst) (S : Nat)
    (hops : p.ops = pre ++ (mid ++ tail))
    {n f : Mem} {cn cf : Nat} (ht : runOps n cn tail = some (f,cf))
    (hout : ∀ a ∈ p.outputs, a ≥ 1) :
    countGt S (allSrcs mid) + ((liveTau tail p.outputs).length - S) ≤
      opsReadsAbove S p + exitReadsAbove S p := by
  have split := reads_split p pre mid tail S hops
  have reserve := suffix_exit_reads_ge S p tail ht hout
  omega

/-- Two cuts of width at least S+k with at most k high reads freeze the
    high ports between them. A retained carrier read in the window must be
    low. A fresh write in the window whose version is used after the second
    cut must also be low, whether that eventual use is an operand or an exit. -/
theorem saturated_window (p : Program) (pre mid tail : List Inst) (S k : Nat)
    (hops : p.ops = pre ++ (mid ++ tail))
    {m n f : Mem} {c cn cf : Nat}
    (hm : runOps m c mid = some (n,cn))
    (ht : runOps n cn tail = some (f,cf))
    (hout : ∀ a ∈ p.outputs, a ≥ 1)
    (hbefore : S+k ≤ (liveTau (mid ++ tail) p.outputs).length)
    (hafter : S+k ≤ (liveTau tail p.outputs).length)
    (hcap : opsReadsAbove S p + exitReadsAbove S p ≤ k) :
    (∀ a ∈ allSrcs mid, a ≤ S) ∧
    (∀ a, S < a → a ∈ liveAt tail p.outputs →
      a ∈ liveAt (mid ++ tail) p.outputs ∧ a ∉ mid.map instDst) := by
  have hsplit := reads_split p pre mid tail S hops
  have hrun : runOps m c (mid ++ tail) = some (f,cf) := run_join mid tail hm ht
  have hleft := (cut_high p (mid ++ tail) S hrun hout).1
  obtain ⟨hright, hreserve⟩ := cut_high p tail S ht hout
  have hmid : countGt S (allSrcs mid) = 0 := by omega
  have hlow (a) (ha : a ∈ allSrcs mid) : a ≤ S := by
    have hn : a ∉ (allSrcs mid).filter (fun a => S < a) := by
      have he : ((allSrcs mid).filter (fun a => S < a)).length = 0 := by
        rw [length_high, hmid]
      simp [List.length_eq_zero_iff.mp he]
    apply Nat.le_of_not_gt
    intro hh
    exact hn (List.mem_filter.mpr ⟨ha, decide_eq_true hh⟩)
  refine ⟨hlow, ?_⟩
  let early := (liveTau (mid ++ tail) p.outputs).filter (fun a => S < a)
  let late := (liveTau tail p.outputs).filter (fun a => S < a)
  have hearly (a) : a ∈ early ↔ a ∈ liveAt (mid ++ tail) p.outputs ∧ S < a := by
    simp [early, liveTau, mem_dedupNat]
  have hlate (a) : a ∈ late ↔ a ∈ liveAt tail p.outputs ∧ S < a := by
    simp [late, liveTau, mem_dedupNat]
  have hsub (a) (ha : a ∈ early) : a ∈ late ∧ a ∉ mid.map instDst := by
    obtain ⟨hl, hh⟩ := (hearly a).mp ha
    obtain ⟨htl, hw⟩ := cut_survives_without_read mid tail p.outputs hl
      (fun hs => by have := hlow a hs; omega)
    exact ⟨(hlate a).mpr ⟨htl, hh⟩, hw⟩
  have hn : early.Nodup := (dedup_nodup _).sublist (List.filter_sublist ..)
  have helen : k ≤ early.length := by
    simp only [early, length_high]
    omega
  have hllen : late.length ≤ k := by
    simp only [late, length_high]
    omega
  intro a hh ha
  have hal := (hlate a).mpr ⟨ha, hh⟩
  have hae : a ∈ early := by
    apply Classical.byContradiction
    intro hne
    have hnd := List.nodup_cons.mpr ⟨hne, hn⟩
    have hlen := hnd.length_le_of_subset (l₂ := late) (by
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hal
      · exact (hsub b hb).1)
    simp only [List.length_cons] at hlen
    omega
  exact ⟨((hearly a).mp hae).1, (hsub a hae).2⟩

/-- Either an actual retained-value read in the window or an actual later
    read of a fresh destination that is live at the second cut forces a
    further high read. A same-address overwrite cannot preserve a version. -/
theorem lifetime_charge (p : Program) (pre mid tail : List Inst) (S k : Nat)
    (hops : p.ops = pre ++ (mid ++ tail))
    {m n f : Mem} {c cn cf : Nat}
    (hm : runOps m c mid = some (n,cn))
    (ht : runOps n cn tail = some (f,cf))
    (hout : ∀ a ∈ p.outputs, a ≥ 1)
    (hbefore : S+k ≤ (liveTau (mid ++ tail) p.outputs).length)
    (hafter : S+k ≤ (liveTau tail p.outputs).length)
    (hcharge : (∃ a ∈ allSrcs mid, S < a) ∨
      (∃ a ∈ mid.map instDst, S < a ∧ a ∈ liveAt tail p.outputs)) :
    k+1 ≤ opsReadsAbove S p + exitReadsAbove S p := by
  apply Classical.byContradiction
  intro h
  obtain ⟨hread, hwritten⟩ := saturated_window p pre mid tail S k hops
    hm ht hout hbefore hafter (by omega)
  rcases hcharge with ⟨a, ha, hh⟩ | ⟨a, hw, hh, hu⟩
  · have := hread a ha
    omega
  · exact (hwritten a hh hu).2 hw

end Matmul4x4.Proofs.LifetimeCorridor
