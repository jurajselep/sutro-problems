import Matmul4x4.Proofs.CutwidthM1

namespace Matmul4x4.Proofs.NestedResidency

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.SpaceTime
open Matmul4x4.Proofs.TierDecomp Matmul4x4.Proofs.CutwidthM1 Matmul4x4.Proofs.LoomisWhitney Matmul4x4.Proofs.Algebra

def permanent (suffix : List Inst) (outputs : List Nat) : List Nat :=
  outputs.filter (fun a => decide (a ∉ suffix.map instDst))

def pending (suffix : List Inst) (outputs : List Nat) : List Nat :=
  outputs.filter (fun a => decide (a ∈ suffix.map instDst))

noncomputable def operands (suffix : List Inst) (outputs : List Nat) : List Nat :=
  (liveTau suffix outputs).filter (fun a => decide (a ∉ permanent suffix outputs))

/-- Permanent slots that also incur a suffix operand read. -/
def reused (suffix : List Inst) (outputs : List Nat) : List Nat :=
  (permanent suffix outputs).filter (fun a => decide (a ∈ allSrcs suffix))

private theorem count_partition (S : Nat) (xs : List Nat) (test : Nat → Bool) :
    countGt S xs = countGt S (xs.filter test) +
      countGt S (xs.filter (fun a => !test a)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases ht : test a <;> simp [countGt, sumList_cons, ht] at ih ⊢ <;> omega

private theorem permanent_mem_live {suffix : List Inst} {outputs : List Nat} {a : Nat}
    (ha : a ∈ permanent suffix outputs) : a ∈ liveTau suffix outputs :=
  (mem_dedupNat _).mpr (List.mem_append_right _ ha)

private theorem operand_mem_srcs {suffix : List Inst} {outputs : List Nat} {a : Nat}
    (ha : a ∈ operands suffix outputs) : a ∈ allSrcs suffix := by
  obtain ⟨hl, hn⟩ := mem_filter_imp _ ha
  have hm := (mem_dedupNat _).mp hl
  rcases List.mem_append.mp hm with hread | hperm
  · exact readBeforeWrite_sub_allSrcs suffix hread
  · exact False.elim (of_decide_eq_true hn hperm)

private theorem count_le_of_nodup_subset {xs ys : List Nat} (S : Nat)
    (hnd : NoDup xs) (hsub : xs ⊆ ys) : countGt S xs ≤ countGt S ys := by
  let keep := fun a => decide (S < a)
  have hcount (zs : List Nat) : countGt S zs = (zs.filter keep).length := by
    induction zs with
    | nil => rfl
    | cons a zs ih =>
      by_cases ha : S < a <;> simp [keep, countGt, sumList_cons, ha] at ih ⊢ <;> omega
  rw [hcount, hcount]
  let ds := dedupNat ys
  have hle : (xs.filter keep).length ≤ (ds.filter keep).length := by
    apply noDup_sublist_le 0 (noDup_filter _ hnd)
    intro a ha
    obtain ⟨hx, hk⟩ := mem_filter_imp _ ha
    exact mem_filter_of _ ((mem_dedupNat _).mpr (hsub hx)) hk
  exact Nat.le_trans hle (by rw [← hcount, ← hcount]; exact countGt_dedupNat_le S ys)

private theorem noDup_append_of {xs ys : List Nat}
    (hx : NoDup xs) (hy : NoDup ys) (hdisj : ∀ a ∈ xs, a ∉ ys) : NoDup (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons a xs ih =>
    refine ⟨?_, ih hx.2 (fun x h => hdisj x (List.Mem.tail _ h))⟩
    intro ha
    rcases List.mem_append.mp ha with h | h
    · exact hx.1 h
    · exact hdisj a (List.Mem.head _) h

/-- Permanent slots are covered by the exit reads. Other live slots need an
    instruction read, even when the same address is a pending output slot. -/
theorem suffix_charge (p : Program) (suffix : List Inst) (S : Nat)
    (hnd : NoDup p.outputs) :
    countGt S (liveTau suffix p.outputs) + countGt S (pending suffix p.outputs) +
      countGt S (reused suffix p.outputs) ≤
      countGt S (allSrcs suffix) + exitReadsAbove S p := by
  let required := operands suffix p.outputs ++ reused suffix p.outputs
  have hnd_req : NoDup required := by
    apply noDup_append_of
    · exact noDup_filter _ (noDup_dedupNat _)
    · exact noDup_filter _ (noDup_filter _ hnd)
    · intro a ho hr
      exact (of_decide_eq_true (mem_filter_imp _ ho).2) (mem_filter_imp _ hr).1
  have hcharge := count_le_of_nodup_subset S hnd_req (by
    intro a ha
    rcases List.mem_append.mp ha with ho | hr
    · exact operand_mem_srcs ho
    · exact of_decide_eq_true (mem_filter_imp _ hr).2)
  change countGt S (operands suffix p.outputs ++ reused suffix p.outputs) ≤ _ at hcharge
  rw [countGt_append] at hcharge
  have hperm : countGt S (permanent suffix p.outputs) =
      countGt S ((liveTau suffix p.outputs).filter (fun a => decide (a ∈ permanent suffix p.outputs))) := by
    apply Nat.le_antisymm
    · apply count_le_of_nodup_subset S (noDup_filter _ hnd)
      intro a ha
      exact mem_filter_of _ (permanent_mem_live ha) (decide_eq_true ha)
    · apply count_le_of_nodup_subset S (noDup_filter _ (noDup_dedupNat _))
      intro a ha
      exact of_decide_eq_true (mem_filter_imp _ ha).2
  have hpart := count_partition S (liveTau suffix p.outputs) (fun a => decide (a ∈ permanent suffix p.outputs))
  have he := count_partition S p.outputs (fun a => decide (a ∈ suffix.map instDst))
  simp only [← decide_not] at hpart he
  change countGt S (liveTau suffix p.outputs) =
    countGt S _ + countGt S (operands suffix p.outputs) at hpart
  change exitReadsAbove S p = countGt S (pending suffix p.outputs) +
    countGt S (permanent suffix p.outputs) at he
  omega

def atMost (S : Nat) (addresses : List Nat) : Nat :=
  (addresses.filter (fun a => decide (a ≤ S))).length

def between (lo hi : Nat) (addresses : List Nat) : Nat :=
  (addresses.filter (fun a => decide (lo < a ∧ a ≤ hi))).length

/-- Each occupied slot belongs to exactly one class within the chosen band. -/
theorem resident_partition (p : Program) (suffix : List Inst) (keep : Nat → Bool)
    (hnd : NoDup p.outputs) :
    ((liveTau suffix p.outputs).filter keep).length =
      ((permanent suffix p.outputs).filter keep).length +
      ((operands suffix p.outputs).filter keep).length := by
  let live := liveTau suffix p.outputs
  let perm := permanent suffix p.outputs
  let used := operands suffix p.outputs
  let isPerm := fun a => decide (a ∈ perm)
  have hpart := filter_partition_length isPerm (fun a => decide (a ∉ perm))
    (live.filter keep) (by intro a _; by_cases h : a ∈ perm <;> simp [isPerm, h])
  have hp : ((live.filter keep).filter isPerm).length = (perm.filter keep).length := by
    apply Nat.le_antisymm
    · apply noDup_sublist_le 0 (noDup_filter _ (noDup_filter _ (noDup_dedupNat _)))
      intro a ha
      obtain ⟨hk, hm⟩ := mem_filter_imp _ ha
      exact mem_filter_of _ (of_decide_eq_true hm) (mem_filter_imp _ hk).2
    · apply noDup_sublist_le 0 (noDup_filter _ (noDup_filter _ hnd))
      intro a ha
      obtain ⟨hm, hk⟩ := mem_filter_imp _ ha
      exact mem_filter_of _ (mem_filter_of _ (permanent_mem_live hm) hk) (decide_eq_true hm)
  have hu : ((live.filter keep).filter (fun a => decide (a ∉ perm))).length =
      (used.filter keep).length := by
    simp only [used, operands, List.filter_filter]
    congr 2
    funext a
    exact Bool.and_comm _ _
  rw [hp, hu] at hpart
  exact hpart

private theorem band_partition (lo hi : Nat) (h : lo ≤ hi) (xs : List Nat) :
    atMost hi xs = atMost lo xs + between lo hi xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases hlo : a ≤ lo
    · have hhi : a ≤ hi := by omega
      have hnot : ¬ lo < a := by omega
      simp [atMost, between, hlo, hhi, hnot] at ih ⊢
      omega
    · have hgt : lo < a := by omega
      by_cases hhi : a ≤ hi <;>
        simp [atMost, between, hlo, hhi, hgt] at ih ⊢ <;> omega

private theorem band_cap (lo hi : Nat) (xs : List Nat) (hnd : NoDup xs) :
    between lo hi xs ≤ hi - lo := by
  let band := xs.filter (fun a => decide (lo < a ∧ a ≤ hi))
  change band.length ≤ hi - lo
  have hband : ∀ i < band.length, lo < nthDef 0 band i ∧ nthDef 0 band i ≤ hi := by
    intro i hi'
    exact of_decide_eq_true (mem_filter_imp _ (nthDef_mem 0 band i hi')).2
  apply inj_le (hi - lo) band.length (fun i => nthDef 0 band i - (lo + 1))
  · intro i hi'
    have hm := hband i hi'
    omega
  · intro i j hi' hj' heq
    have hm := hband i hi'
    have hn := hband j hj'
    exact nthDef_inj_of_noDup 0 band (noDup_filter _ hnd) i j hi' hj' (by omega)

theorem atMost_cap (S : Nat) (xs : List Nat) (hnd : NoDup xs)
    (hpos : ∀ a ∈ xs, 1 ≤ a) : atMost S xs ≤ S := by
  have hzero : atMost 0 xs = 0 := by
    apply List.length_eq_zero_iff.mpr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    have hle : a ≤ 0 := of_decide_eq_true (mem_filter_imp _ ha).2
    have hp := hpos a (mem_filter_imp _ ha).1
    omega
  rw [band_partition 0 S (Nat.zero_le S), hzero, Nat.zero_add]
  simpa using band_cap 0 S xs hnd

private theorem live_pos (p : Program) (suffix : List Inst)
    {m f : Mem} {c cf : Nat} (hr : runOps m c suffix = some (f, cf))
    (ho : ∀ a ∈ p.outputs, a ≥ 1) :
    ∀ a ∈ liveTau suffix p.outputs, a ≥ 1 := by
  intro a ha
  rcases List.mem_append.mp ((mem_dedupNat _).mp ha) with hsrc | hout
  · exact allSrcs_pos_of_runOps suffix hr a (readBeforeWrite_sub_allSrcs suffix hsrc)
  · exact ho a (mem_filter_imp _ hout).1

private def seenInputs (inputs : List Nat) (pre : List Inst) : List Nat :=
  inputs.filter (fun a => decide (a ∈ allSrcs pre))

private theorem prefix_charge (S : Nat) {inputs : List Nat} (hlen : inputs.length = 32)
    (hnd : NoDup inputs) (pre : List Inst) :
    32 ≤ (unreadIdxs inputs pre).length + atMost S (seenInputs inputs pre) +
      countGt S (allSrcs pre) := by
  let seenIdxs := (finList 32).filter (fun i => decide (nthDef 0 inputs i.val ∈ allSrcs pre))
  have hpart := filter_partition_length
    (fun i : Fin 32 => decide (nthDef 0 inputs i.val ∈ allSrcs pre))
    (fun i : Fin 32 => decide (nthDef 0 inputs i.val ∉ allSrcs pre))
    (finList 32) (by
      intro i _
      by_cases h : nthDef 0 inputs i.val ∈ allSrcs pre <;> simp [h])
  rw [length_finList] at hpart
  change 32 = seenIdxs.length + (unreadIdxs inputs pre).length at hpart
  let seen := seenInputs inputs pre
  have hs_len : seenIdxs.length ≤ seen.length := by
    have hmap := noDup_map_inputs hlen hnd seenIdxs (noDup_filter _ (noDup_finList 32))
    have hsub : ∀ a ∈ seenIdxs.map (fun i => nthDef 0 inputs i.val), a ∈ seen := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      exact mem_filter_of _ (nthDef_mem 0 inputs i.val (by rw [hlen]; exact i.isLt))
        (mem_filter_imp _ hi).2
    simpa using noDup_sublist_le 0 hmap hsub
  have hcharge : countGt S seen ≤ countGt S (allSrcs pre) :=
    count_le_of_nodup_subset S (noDup_filter _ hnd)
      (fun _ ha => of_decide_eq_true (mem_filter_imp _ ha).2)
  have hsplit := length_eq_filter_le_add_countGt S seen
  change seen.length = atMost S seen + _ at hsplit
  change 32 ≤ _ + atMost S seen + _
  omega

/-- At one boundary, the low-band capacities apply to both the initial
    addresses already read and the final outputs or old operands still live. -/
theorem common_cut (p : Program) {f : Mem} {cf : Nat}
    (hlen : p.inputs.length = 32)
    (hip : ∀ a ∈ p.inputs, a ≥ 1) (hnd : NoDup p.inputs)
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f, cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    ∃ pre suf : List Inst, p.ops = pre ++ suf ∧
      let live := liveTau suf p.outputs
      let seen := seenInputs p.inputs pre
      atMost 4 live ≤ 4 ∧ between 4 9 live ≤ 5 ∧
      atMost 9 live = atMost 4 live + between 4 9 live ∧
      atMost 4 seen ≤ 4 ∧ between 4 9 seen ≤ 5 ∧
      atMost 9 seen = atMost 4 seen + between 4 9 seen ∧
      (unreadIdxs p.inputs pre).length + 20 ≤ live.length ∧
      (∀ S : Nat, atMost S live ≤ S ∧ atMost S seen ≤ S ∧
        52 + countGt S (pending suf p.outputs) + countGt S (reused suf p.outputs) ≤
          opsReadsAbove S p + exitReadsAbove S p + atMost S seen + atMost S live ∧
        32 + live.length + countGt S (pending suf p.outputs) + countGt S (reused suf p.outputs) ≤
          opsReadsAbove S p + exitReadsAbove S p + atMost S seen + atMost S live +
            (unreadIdxs p.inputs pre).length) := by
  obtain ⟨pre, suf, heq, hu⟩ := exists_unread_m1_split p hlen hnd hr hc
  have hr' : runOps (List.zip p.inputs (symbolicInputs 4)) 0 (pre ++ suf) = some (f, cf) := heq ▸ hr
  obtain ⟨mid, cm, hp, hs⟩ := runOps_append pre suf hr'
  obtain ⟨_, hpos, hno⟩ := noDup_outputs_of_valid hc
  have hl := liveTau_len_ge_add_20 p pre suf hlen hnd hp hs hc hu
  let live := liveTau suf p.outputs
  let seen := seenInputs p.inputs pre
  have hln : NoDup live := noDup_dedupNat _
  have hlp : ∀ a ∈ live, a ≥ 1 := live_pos p suf hs hpos
  have hsn : NoDup seen := noDup_filter _ hnd
  have hsp : ∀ a ∈ seen, a ≥ 1 := fun a ha => hip a (mem_filter_imp _ ha).1
  refine ⟨pre, suf, heq, atMost_cap 4 live hln hlp, band_cap 4 9 live hln,
    band_partition 4 9 (by decide) live, atMost_cap 4 seen hsn hsp, band_cap 4 9 seen hsn,
    band_partition 4 9 (by decide) seen, hl, ?_⟩
  intro S
  refine ⟨atMost_cap S live hln hlp, atMost_cap S seen hsn hsp, ?_⟩
  have hpfx := prefix_charge S hlen hnd pre
  have hsfx := suffix_charge p suf S hno
  have hsplit := length_eq_filter_le_add_countGt S live
  change live.length = atMost S live + _ at hsplit
  have hllen : live.length ≥ (unreadIdxs p.inputs pre).length + 20 := hl
  change 32 ≤ _ + atMost S seen + _ at hpfx
  change countGt S live + _ + _ ≤ _ at hsfx
  unfold opsReadsAbove
  rw [heq, sumList_append, sumList_ops_eq_countGt_allSrcs, sumList_ops_eq_countGt_allSrcs]
  dsimp only [seen, live] at hpfx hsplit hllen hsfx
  constructor <;> omega

end Matmul4x4.Proofs.NestedResidency
