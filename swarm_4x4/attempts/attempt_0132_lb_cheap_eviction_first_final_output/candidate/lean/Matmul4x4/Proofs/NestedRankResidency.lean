import Matmul4x4.Proofs.RankLossResult

namespace Matmul4x4.Proofs.NestedRankResidency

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

open RankLossResult RankLossPivots

private theorem linear_mem_operand (p : Program) (post : List Inst) {m f : Mem} {c cf : Nat}
    (hr : runOps m c post = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    linearResidents m post ⊆ operands post p.outputs := by
  classical
  intro a ha
  obtain ⟨hrbw, hlin⟩ := mem_filter_imp _ ha
  apply mem_filter_of _
  · exact (mem_dedupNat _).mpr (List.mem_append_left _ ((mem_dedupNat _).mp hrbw))
  · apply decide_eq_true
    intro hp
    obtain ⟨hout,hnw⟩ := mem_filter_imp _ hp
    obtain ⟨hlen, _, hget⟩ := collectOutputs_props p.outputs hc
    rw [expectedMatmulOutputs4_len] at hlen
    obtain ⟨i,hi,rfl⟩ := exists_nthDef_of_mem 0 p.outputs hout
    have hm := hget i hi
    rw [runOps_not_dst_eq post hr (of_decide_eq_true hnw)] at hm
    apply of_decide_eq_true hlin
    simp only [hm, Option.getD]
    let row : Fin 4 := ⟨i / 4, by omega⟩
    let col : Fin 4 := ⟨i % 4, by omega⟩
    have hidx : 4 * row.val + col.val = i := by dsimp [row,col]; omega
    funext x
    simpa only [hidx, vZero] using expected_linear_zero row col x

private theorem filtered_length_le {xs ys : List Nat} (keep : Nat → Bool)
    (hx : NoDup xs) (hsub : xs ⊆ ys) : (xs.filter keep).length ≤ (ys.filter keep).length := by
  apply noDup_sublist_le 0 (noDup_filter _ hx)
  intro a ha
  exact mem_filter_of _ (hsub (mem_filter_imp _ ha).1) (mem_filter_imp _ ha).2

private theorem between_le_of_subset (lo hi : Nat) {xs ys : List Nat}
    (hnd : NoDup xs) (hsub : xs ⊆ ys) : between lo hi xs ≤ between lo hi ys := by
  let keep := fun a => decide (lo < a ∧ a ≤ hi)
  let unique := dedupNat ys
  apply Nat.le_trans (filtered_length_le keep hnd (ys := unique) (fun _ h =>
    (mem_dedupNat _).mpr (hsub h)))
  apply noDup_sublist_le 0 (noDup_filter _ (noDup_dedupNat _))
  intro a ha
  have h := mem_filter_imp _ ha
  exact mem_filter_of _ ((mem_dedupNat _).mp h.1) h.2

private theorem between_eq_count (lo hi : Nat) (h : lo ≤ hi) (xs : List Nat) :
    countGt lo xs = between lo hi xs + countGt hi xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases hlo : lo < a
    · by_cases hhi : hi < a
      · simp [between, countGt, sumList_cons, hlo, hhi, show ¬ a ≤ hi by omega] at ih ⊢
        omega
      · simp [between, countGt, sumList_cons, hlo, hhi, show a ≤ hi by omega] at ih ⊢
        omega
    · have hhi : ¬ hi < a := by omega
      simp [between, countGt, sumList_cons, hlo, hhi] at ih ⊢
      omega

/-- The middle band pays for its own prefix and suffix reads. -/
theorem middle_band_charge (p : Program) (pre post : List Inst)
    (he : p.ops = pre ++ post) (hnd : NoDup p.outputs) :
    between 4 9 (allSrcs pre) +
      between 4 9 (permanent post p.outputs) + between 4 9 (operands post p.outputs) +
      between 4 9 (pending post p.outputs) + between 4 9 (reused post p.outputs) +
      opsReadsAbove 9 p + exitReadsAbove 9 p ≤ opsReadsAbove 4 p + exitReadsAbove 4 p := by
  let need := operands post p.outputs
  let reuse := reused post p.outputs
  have hnd' : NoDup (need ++ reuse) := by
    apply noDup_append_of
    · exact noDup_filter _ (noDup_dedupNat _)
    · exact noDup_filter _ (noDup_filter _ hnd)
    · intro a ho hr
      exact (of_decide_eq_true (mem_filter_imp _ ho).2) (mem_filter_imp _ hr).1
  have hsrc := between_le_of_subset 4 9 hnd' (ys := allSrcs post) (by
    intro a ha
    rcases List.mem_append.mp ha with hn | hr
    · exact operand_mem_srcs hn
    · exact of_decide_eq_true (mem_filter_imp _ hr).2)
  unfold between at hsrc
  rw [List.filter_append, List.length_append] at hsrc
  change between 4 9 need + between 4 9 reuse ≤ between 4 9 (allSrcs post) at hsrc
  dsimp only [need, reuse] at hsrc
  have hperm : between 4 9 p.outputs =
      between 4 9 (pending post p.outputs) + between 4 9 (permanent post p.outputs) := by
    let keep := fun a : Nat => decide (4 < a ∧ a ≤ 9)
    let written := fun a : Nat => decide (a ∈ post.map instDst)
    have hpart := filter_partition_length written (fun a => decide (a ∉ post.map instDst))
      (p.outputs.filter keep) (by
        intro a _
        change (decide (a ∉ post.map instDst)) = !decide (a ∈ post.map instDst)
        exact decide_not)
    unfold between pending permanent
    simpa only [List.filter_filter, Bool.and_comm] using hpart
  have hpre := between_eq_count 4 9 (by decide) (allSrcs pre)
  have hpost := between_eq_count 4 9 (by decide) (allSrcs post)
  have hext := between_eq_count 4 9 (by decide) p.outputs
  have htotal (S : Nat) : opsReadsAbove S p = countGt S (allSrcs pre) + countGt S (allSrcs post) := by
    unfold opsReadsAbove
    rw [he, sumList_append, sumList_ops_eq_countGt_allSrcs, sumList_ops_eq_countGt_allSrcs]
  rw [htotal 9, htotal 4]
  unfold exitReadsAbove
  omega

private theorem band_split (p : Program) (post : List Inst) (hno : NoDup p.outputs)
    (hpos : ∀ a ∈ liveTau post p.outputs, a ≥ 1) :
    atMost 4 (permanent post p.outputs) + atMost 4 (operands post p.outputs) ≤ 4 ∧
    between 4 9 (permanent post p.outputs) + between 4 9 (operands post p.outputs) ≤ 5 := by
  have hc₄ := atMost_cap 4 (liveTau post p.outputs) (noDup_dedupNat _) hpos
  have hc₅ := band_cap 4 9 (liveTau post p.outputs) (noDup_dedupNat _)
  exact ⟨(resident_partition p post _ hno).symm ▸ hc₄,
    (resident_partition p post _ hno).symm ▸ hc₅⟩

/-- A single rank-loss boundary charges both the 35 joint ports and the
32 linear operand ports. Permanent outputs consume capacity in each band. -/
theorem nested_rank_cut (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ pre post m, p.ops = pre ++ post ∧
      let perm := permanent post p.outputs
      let need := operands post p.outputs
      let lin := linearResidents m post
      atMost 4 perm + atMost 4 need ≤ 4 ∧
      between 4 9 perm + between 4 9 need ≤ 5 ∧
      atMost 9 perm = atMost 4 perm + between 4 9 perm ∧
      atMost 9 need = atMost 4 need + between 4 9 need ∧
      atMost 9 lin = atMost 4 lin + between 4 9 lin ∧
      between 4 9 (allSrcs pre) + between 4 9 perm + between 4 9 need +
        between 4 9 (pending post p.outputs) + between 4 9 (reused post p.outputs) +
        opsReadsAbove 9 p + exitReadsAbove 9 p ≤ opsReadsAbove 4 p + exitReadsAbove 4 p ∧
      35 ≤ perm.length + need.length ∧ 32 ≤ need.length ∧
      (∀ S : Nat, atMost S perm + atMost S need ≤ S ∧ atMost S lin ≤ atMost S need ∧
        perm.length + need.length + countGt S (allSrcs pre) + countGt S (pending post p.outputs) +
          countGt S (reused post p.outputs) ≤
          opsReadsAbove S p + exitReadsAbove S p + atMost S perm + atMost S need ∧
        32 + countGt S (allSrcs pre) + exitReadsAbove S p ≤
          opsReadsAbove S p + exitReadsAbove S p + atMost S lin) := by
  obtain ⟨pre, post, m, c, f, cf, he, hr, hc, hwidth, hlin⟩ := rank_loss_width p hv
  obtain ⟨_, hop, hnd⟩ := noDup_outputs_of_valid hc
  have hlp := live_pos p post hr hop
  obtain ⟨h4,h5⟩ := band_split p post hnd hlp
  have hsub := linear_mem_operand p post hr hc
  have hndlin : NoDup (linearResidents m post) := noDup_filter _ (noDup_dedupNat _)
  refine ⟨pre, post, m, he, h4, h5, band_partition 4 9 (by decide) _,
    band_partition 4 9 (by decide) _, band_partition 4 9 (by decide) _,
    middle_band_charge p pre post he hnd, ?_, ?_, ?_⟩
  · have hp := resident_partition p post (fun _ => true) hnd
    simp only [show ∀ xs : List Nat, xs.filter (fun _ => true) = xs from fun _ => List.filter_eq_self.mpr (fun _ _ => rfl)] at hp
    omega
  · exact Nat.le_trans hlin (noDup_sublist_le 0 hndlin hsub)
  · intro S
    have hcap := atMost_cap S (liveTau post p.outputs) (noDup_dedupNat _) hlp
    have hp := resident_partition p post (fun a => decide (a ≤ S)) hnd
    have hplen := length_eq_filter_le_add_countGt S (liveTau post p.outputs)
    have hresident := resident_partition p post (fun _ => true) hnd
    simp only [show ∀ xs : List Nat, xs.filter (fun _ => true) = xs from fun _ => List.filter_eq_self.mpr (fun _ _ => rfl)] at hresident
    have hllen := length_eq_filter_le_add_countGt S (linearResidents m post)
    have hcharge := suffix_charge p post S hnd
    have hlincharge := count_le_of_nodup_subset S hndlin (ys := allSrcs post) (by
      intro a ha
      exact readBeforeWrite_sub_allSrcs post ((mem_dedupNat _).mp (mem_filter_imp _ ha).1))
    have hlinlow := filtered_length_le (fun a => decide (a ≤ S)) hndlin hsub
    unfold atMost at hlinlow hcap ⊢
    unfold opsReadsAbove
    rw [he, sumList_append, sumList_ops_eq_countGt_allSrcs, sumList_ops_eq_countGt_allSrcs]
    exact ⟨by omega, hlinlow, by omega, by omega⟩

/-- Equality at 25 fills every cheap slot and consumes the entire high read
budget in the suffix. At a simultaneous tier-16 minimum, at most one read
above 16 can be charged to the prefix or to additional suffix traffic. -/
theorem minimum_rank_cut (p : Program) (hv : ValidMatmul4x4 p)
    (h16 : opsReadsAbove 16 p + exitReadsAbove 16 p = 20)
    (h25 : opsReadsAbove 25 p + exitReadsAbove 25 p = 10) :
    ∃ pre post : List Inst, p.ops = pre ++ post ∧
      atMost 25 (permanent post p.outputs) + atMost 25 (operands post p.outputs) = 25 ∧
      (permanent post p.outputs).length + (operands post p.outputs).length = 35 ∧
      (permanent post p.outputs).length ≤ 3 ∧
      countGt 25 (allSrcs pre) = 0 ∧
      countGt 25 (pending post p.outputs) = 0 ∧
      countGt 25 (reused post p.outputs) = 0 ∧
      (∀ S ≤ 25, atMost S (permanent post p.outputs) + atMost S (operands post p.outputs) = S) ∧
      countGt 16 (allSrcs pre) + countGt 16 (pending post p.outputs) +
        countGt 16 (reused post p.outputs) ≤ 1 := by
  obtain ⟨pre,post,_,he,_,_,_,_,_,_,hwidth,hneed,hcut⟩ := nested_rank_cut p hv
  obtain ⟨hcap25,_,hjoint25,_⟩ := hcut 25
  obtain ⟨_,_,hjoint16,_⟩ := hcut 16
  obtain ⟨_,_,_,_,_,_,hc⟩ := unpack_valid p hv
  obtain ⟨_,_,hnd⟩ := noDup_outputs_of_valid hc
  refine ⟨pre,post,he,by omega,by omega,by omega,by omega,by omega,by omega,?_,by omega⟩
  intro S hS
  obtain ⟨hcap,_,_,_⟩ := hcut S
  have hp := band_partition S 25 hS (permanent post p.outputs)
  have ha := band_partition S 25 hS (operands post p.outputs)
  have hrest := band_cap S 25 (liveTau post p.outputs) (noDup_dedupNat _)
  change between S 25 (liveTau post p.outputs) ≤ _ at hrest
  rw [show between S 25 (liveTau post p.outputs) =
      between S 25 (permanent post p.outputs) + between S 25 (operands post p.outputs)
    from resident_partition p post _ hnd] at hrest
  omega

end Matmul4x4.Proofs.NestedRankResidency
