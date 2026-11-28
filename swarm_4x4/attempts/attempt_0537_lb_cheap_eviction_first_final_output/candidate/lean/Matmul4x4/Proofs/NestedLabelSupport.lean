import Matmul4x4.Proofs.RankLossResult

namespace Matmul4x4.Proofs.NestedLabelSupport

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.CutwidthM1
open Matmul4x4.Proofs.FourUse Matmul4x4.Proofs.LoomisWhitney
open Matmul4x4.Proofs.TierDecomp Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.Algebra

def Permanent (p : Program) (post : List Inst) (a : Nat) : Prop :=
  a ∈ p.outputs ∧ a ∉ post.map instDst

def Needed (p : Program) (post : List Inst) (a : Nat) : Prop :=
  a ∈ liveTau post p.outputs ∧ ¬ Permanent p post a

def Required (p : Program) (post : List Inst) (u : Fin 32) : Prop :=
  ∃ idx : Fin 16, Permanent p post (nthDef 0 p.outputs idx.val) ∧
    ∃ partner, cOutIdx idx u partner = true

private def labelMask (idx : Fin 16) (u : Fin 32) : Bool :=
  if u.val < 16 then u.val / 4 == idx.val / 4
  else (u.val - 16) % 4 == idx.val % 4

private theorem labelMask_all :
    (finList 16).all (fun idx => (finList 32).all (fun u =>
      ((finList 32).any (cOutIdx idx u)) == labelMask idx u)) = true := by
  decide

/-- Each required direction belongs to an A row or a B column of a
permanent output label. -/
theorem required_label (p : Program) (post : List Inst) (u : Fin 32) :
    Required p post u ↔
      ∃ idx : Fin 16, Permanent p post (nthDef 0 p.outputs idx.val) ∧
        (if u.val < 16 then u.val / 4 = idx.val / 4
         else (u.val - 16) % 4 = idx.val % 4) := by
  have mask (idx : Fin 16) :
      ((finList 32).any (cOutIdx idx u)) = labelMask idx u :=
    eq_of_beq (forall_fin_of_all _ (forall_fin_of_all _ labelMask_all idx) u)
  have label (idx : Fin 16) :
      labelMask idx u = true ↔
        (if u.val < 16 then u.val / 4 = idx.val / 4
         else (u.val - 16) % 4 = idx.val % 4) := by
    by_cases hu : u.val < 16 <;> simp [labelMask, hu]
  constructor
  · rintro ⟨idx, hp, partner, coeff⟩
    refine ⟨idx, hp, (label idx).mp ?_⟩
    rw [← mask]
    exact List.any_eq_true.mpr ⟨partner, mem_finList partner, coeff⟩
  · rintro ⟨idx, hp, h⟩
    have hmask := (label idx).mpr h
    rw [← mask] at hmask
    exact ⟨idx, hp, exists_fin_of_any _ hmask⟩

/-- A permanent output at the cut cannot depend on an input whose address
has never been read in the prefix. -/
theorem required_read (p : Program) (valid : ValidMatmul4x4 p)
    {pre post : List Inst} (split : p.ops = pre ++ post)
    {u : Fin 32} (required : Required p post u) :
    nthDef 0 p.inputs u.val ∈ allSrcs pre := by
  classical
  apply Classical.byContradiction
  intro unread
  obtain ⟨len, _, _, f, cf, run, col⟩ := unpack_valid p valid
  rw [split] at run
  obtain ⟨m, c, hp, hs⟩ := runOps_append pre post run
  have hu : u ∈ unreadIdxs p.inputs pre :=
    List.mem_filter.mpr ⟨mem_finList u, decide_eq_true unread⟩
  obtain ⟨notWritten, _, isolated⟩ := unread_isolation_at_tau p pre post len hp hs col hu
  obtain ⟨idx, permanent, partner, coeff⟩ := required
  obtain ⟨outLen, _, output⟩ := collectOutputs_props p.outputs col
  rw [expectedMatmulOutputs4_len] at outLen
  have addr := output idx.val (by rw [outLen]; exact idx.isLt)
  rw [runOps_not_dst_eq post hs permanent.2] at addr
  have outQuad : qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val) = cOutIdx idx := by
    have he : idx.val = 4 * (idx.val / 4) + idx.val % 4 := by omega
    conv => lhs; rw [he]
    exact qOfPoly_expected ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩
  by_cases same : nthDef 0 p.outputs idx.val = nthDef 0 p.inputs u.val
  · rw [same, runOps_not_dst_eq pre hp notWritten] at addr
    have pure := (initMem_validDeg_and_qZero p.inputs _ _ addr).2
    rw [outQuad] at pure
    rw [pure] at coeff
    contradiction
  · have zero := (isolated _ same _ addr).2 partner
    rw [outQuad, coeff] at zero
    contradiction

def Untouched (p : Program) (pre : List Inst) (a : Nat) : Prop :=
  ∃ u : Fin 32, nthDef 0 p.inputs u.val = a ∧ a ∉ allSrcs pre

def Support (p : Program) (post : List Inst) (a : Nat) : Prop :=
  ∃ u : Fin 32, nthDef 0 p.inputs u.val = a ∧ Required p post u

noncomputable def count (cells : List Nat) (property : Nat → Prop) : Nat := by
  classical
  exact (cells.filter (fun a => decide (property a))).length

private theorem count_add_le (cells : List Nat) (p q r : Nat → Prop)
    (h : ∀ a, p a → r a) (j : ∀ a, q a → r a)
    (disjoint : ∀ a, p a → ¬ q a) :
    count cells p + count cells q ≤ count cells r := by
  classical
  induction cells with
  | nil => simp [count]
  | cons a cells ih =>
    by_cases hp : p a
    · have hq := disjoint a hp
      simp [count, hp, hq, h a hp] at ih ⊢
      omega
    · by_cases hq : q a
      · simp [count, hp, hq, j a hq] at ih ⊢
        omega
      · by_cases hr : r a <;> simp [count, hp, hq, hr] at ih ⊢ <;> omega

private theorem count_false (cells : List Nat) : count cells (fun _ => False) = 0 := by
  classical
  induction cells with
  | nil => rfl
  | cons a cells ih => simp [count] at ih ⊢

private theorem count_true (cells : List Nat) : count cells (fun _ => True) = cells.length := by
  classical
  induction cells with
  | nil => rfl
  | cons a cells ih => simp [count] at ih ⊢

private theorem count_mono (cells : List Nat) (p q : Nat → Prop)
    (h : ∀ a, p a → q a) : count cells p ≤ count cells q := by
  simpa only [count_false, Nat.add_zero] using count_add_le cells p (fun _ => False) q h
    (fun _ hf => False.elim hf) (fun _ _ hf => hf)

private theorem count_append (left right : List Nat) (p : Nat → Prop) :
    count (left ++ right) p = count left p + count right p := by
  simp [count]

private theorem untouched_needed (p : Program) (valid : ValidMatmul4x4 p)
    {pre post : List Inst} (split : p.ops = pre ++ post) {a : Nat}
    (untouched : Untouched p pre a) : Needed p post a := by
  classical
  obtain ⟨u, rfl, unread⟩ := untouched
  obtain ⟨len, _, _, f, cf, run, col⟩ := unpack_valid p valid
  rw [split] at run
  obtain ⟨m, c, hp, hs⟩ := runOps_append pre post run
  have hu : u ∈ unreadIdxs p.inputs pre :=
    List.mem_filter.mpr ⟨mem_finList u, decide_eq_true unread⟩
  obtain ⟨notWritten, live, _⟩ := unread_isolation_at_tau p pre post len hp hs col hu
  refine ⟨live, ?_⟩
  intro permanent
  obtain ⟨j, hj, ha⟩ := exists_nthDef_of_mem 0 p.outputs permanent.1
  obtain ⟨outLen, _, hval⟩ := collectOutputs_props p.outputs col
  rw [expectedMatmulOutputs4_len] at outLen
  have hidx : j < 16 := by omega
  have hget := hval j hj
  rw [ha, runOps_not_dst_eq post hs permanent.2, runOps_not_dst_eq pre hp notWritten] at hget
  have pure := (initMem_validDeg_and_qZero p.inputs _ _ hget).2
  have outQuad : qOfPoly (nthDef [] (expectedMatmulOutputs 4) j) = cOutIdx ⟨j, hidx⟩ := by
    have he : j = 4 * (j / 4) + j % 4 := by omega
    conv => lhs; rw [he]
    exact qOfPoly_expected ⟨j / 4, by omega⟩ ⟨j % 4, by omega⟩
  rw [outQuad] at pure
  apply cOutIdx_not_imDimLe_7 ⟨j, hidx⟩
  rw [pure]
  exact imDimLe_mono (by decide) imDimLe_zero

/-- Both kinds of cut residents compete for slots. Untouched inputs are
among the needed operands. Permanent-output support and untouched inputs
compete for original input addresses in the same band. -/
theorem band (p : Program) (valid : ValidMatmul4x4 p)
    {pre post : List Inst} (split : p.ops = pre ++ post) (cells : List Nat) :
    count cells (Permanent p post) + count cells (Needed p post) ≤ cells.length ∧
    count cells (Untouched p pre) ≤ count cells (Needed p post) ∧
    count cells (Support p post) + count cells (Untouched p pre) ≤
      count cells (· ∈ p.inputs) ∧
    count cells (Support p post) ≤ count cells (· ∈ allSrcs pre) := by
  classical
  have len := (unpack_valid p valid).1
  have init (u : Fin 32) : nthDef 0 p.inputs u.val ∈ p.inputs :=
    nthDef_mem 0 _ _ (by rw [len]; exact u.isLt)
  have read {a : Nat} (h : Support p post a) : a ∈ allSrcs pre := by
    obtain ⟨u, rfl, h⟩ := h
    exact required_read p valid split h
  refine ⟨?_, count_mono _ _ _ (fun _ => untouched_needed p valid split), ?_,
    count_mono _ _ _ (fun _ => read)⟩
  · simpa only [count_true] using count_add_le cells (Permanent p post) (Needed p post)
      (fun _ => True) (fun _ _ => True.intro) (fun _ _ => True.intro)
      (fun _ hp hn => hn.2 hp)
  · apply count_add_le
    · rintro _ ⟨u, rfl, _⟩
      exact init u
    · rintro _ ⟨u, rfl, _⟩
      exact init u
    · rintro _ h ⟨_, _, unread⟩
      exact unread (read h)

/-- The two nested capacities hold simultaneously at the same cut. -/
theorem first_nine (p : Program) (valid : ValidMatmul4x4 p)
    {pre post : List Inst} (split : p.ops = pre ++ post) :
    let cells4 := List.range' 1 4
    let cells59 := List.range' 5 5
    let cells9 := List.range' 1 9
    (∀ prop, count cells9 prop = count cells4 prop + count cells59 prop) ∧
    (∀ cells ∈ [cells4, cells59, cells9],
      count cells (Permanent p post) + count cells (Needed p post) ≤ cells.length ∧
      count cells (Untouched p pre) ≤ count cells (Needed p post) ∧
      count cells (Support p post) + count cells (Untouched p pre) ≤
        count cells (· ∈ p.inputs) ∧
      count cells (Support p post) ≤ count cells (· ∈ allSrcs pre)) := by
  refine ⟨?_, fun cells _ => band p valid split cells⟩
  intro prop
  have eq : List.range' 1 9 = List.range' 1 4 ++ List.range' 5 5 := rfl
  rw [eq, count_append]

noncomputable def supportAddrs (p : Program) (post : List Inst) : List Nat := by
  classical
  exact p.inputs.filter (fun a => decide (Support p post a))

private theorem count_partition (cells : List Nat) (p : Nat → Prop) (S : Nat) :
    count cells p = count cells (fun a => p a ∧ a ≤ S) +
      count cells (fun a => p a ∧ S < a) := by
  classical
  induction cells with
  | nil => rfl
  | cons a cells ih =>
    by_cases hp : p a
    · by_cases hs : a ≤ S
      · have hn : ¬ S < a := by omega
        simp [count, hp, hs, hn] at ih ⊢
        omega
      · have hh : S < a := by omega
        simp [count, hp, hs, hh] at ih ⊢
        omega
    · simpa [count, hp] using ih

private theorem count_above (S : Nat) (xs : List Nat) :
    count xs (fun a => S < a) = countGt S xs := by
  classical
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases ha : S < a <;> simp [count, countGt, sumList_cons, b2n, ha] at ih ⊢ <;> omega

private theorem to_noDup {xs : List Nat} (h : xs.Nodup) : NoDup xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨ha, hx⟩ := List.nodup_cons.mp h
    exact ⟨ha, ih hx⟩

private theorem count_range (p : Nat → Prop) (xs : List Nat) (S : Nat)
    (hnd : NoDup xs) (pos : ∀ a ∈ xs, 1 ≤ a)
    (sub : ∀ a ∈ List.range' 1 S, p a → a ∈ xs) :
    count xs (fun a => p a ∧ a ≤ S) = count (List.range' 1 S) p := by
  classical
  let l := xs.filter (fun a => @decide (p a ∧ a ≤ S) (Classical.propDecidable _))
  let r := (List.range' 1 S).filter (fun a => decide (p a))
  have left : ∀ a, a ∈ l → a ∈ r := by
    intro a ha
    obtain ⟨hx, hc⟩ := List.mem_filter.mp ha
    obtain ⟨hp, hs⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hc
    have ha1 := pos a hx
    exact List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨a-1, by omega, by omega⟩, decide_eq_true hp⟩
  have right : ∀ a, a ∈ r → a ∈ l := by
    intro a ha
    obtain ⟨hx, hc⟩ := List.mem_filter.mp ha
    obtain ⟨i, hi, ha⟩ := List.mem_range'.mp hx
    have hp := of_decide_eq_true hc
    exact List.mem_filter.mpr ⟨sub a hx hp, @decide_eq_true _ (Classical.propDecidable _) ⟨hp, by omega⟩⟩
  change l.length = r.length
  exact Nat.le_antisymm (noDup_sublist_le 0 (noDup_filter _ hnd) left)
    (noDup_sublist_le 0 (noDup_filter _ (to_noDup (List.nodup_range' 1))) right)

/-- Support outside the band consumes a prefix read. Inside the band,
untouched originals and original addresses used by the support are disjoint. -/
theorem nested_support (p : Program) (valid : ValidMatmul4x4 p)
    {pre post : List Inst} (split : p.ops = pre ++ post) (S : Nat) :
    (supportAddrs p post).length + count (List.range' 1 S) (Untouched p pre) ≤
      count (List.range' 1 S) (· ∈ p.inputs) + countGt S (allSrcs pre) := by
  classical
  obtain ⟨len, pos, nd, _, _, _, _⟩ := unpack_valid p valid
  have input (u : Fin 32) : nthDef 0 p.inputs u.val ∈ p.inputs :=
    nthDef_mem 0 _ _ (by rw [len]; exact u.isLt)
  have inside := (band p valid split (List.range' 1 S)).2.2.1
  have low := count_range (Support p post) p.inputs S nd pos (by
    rintro _ _ ⟨u, rfl, _⟩
    exact input u)
  have partition := count_partition p.inputs (Support p post) S
  change (supportAddrs p post).length = _ at partition
  rw [low] at partition
  have high : count p.inputs (fun a => Support p post a ∧ S < a) ≤
      count (allSrcs pre) (fun a => S < a) := by
    apply noDup_sublist_le 0 (noDup_filter _ nd)
    intro a ha
    have hs : Support p post a ∧ S < a :=
      @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp ha).2
    obtain ⟨⟨u, rfl, h⟩, hgt⟩ := hs
    exact List.mem_filter.mpr ⟨required_read p valid split h, @decide_eq_true _ (Classical.propDecidable _) hgt⟩
  rw [count_above] at high
  omega

theorem support_prefix (p : Program) (valid : ValidMatmul4x4 p)
    {pre post : List Inst} (split : p.ops = pre ++ post) (S : Nat) :
    (supportAddrs p post).length ≤ S + countGt S (allSrcs pre) := by
  have bound := nested_support p valid split S
  have size := count_mono (List.range' 1 S) (· ∈ p.inputs) (fun _ => True)
    (fun _ _ => True.intro)
  rw [count_true, List.length_range'] at size
  omega

private theorem filled_capacity (p : Program) (post : List Inst) (cells : List Nat)
    (filled : ∀ a ∈ cells, a ∈ liveTau post p.outputs) :
    count cells (Permanent p post) + count cells (Needed p post) = cells.length := by
  classical
  symm
  unfold count
  apply filter_partition_length
  intro a ha
  by_cases permanent : Permanent p post a
  · have notNeeded : ¬ Needed p post a := fun h => h.2 permanent
    simp [permanent, notNeeded]
  · have needed : Needed p post a := ⟨filled a ha, permanent⟩
    simp [permanent, needed]

private theorem saturated_cells (p : Program) (valid : ValidMatmul4x4 p)
    {pre post : List Inst} (split : p.ops = pre ++ post)
    (width : 35 ≤ (liveTau post p.outputs).length)
    (reads25 : opsReadsAbove 25 p + exitReadsAbove 25 p ≤ 10) :
    ∀ a, 1 ≤ a → a ≤ 25 → a ∈ liveTau post p.outputs := by
  classical
  obtain ⟨_, _, _, f, cf, run, col⟩ := unpack_valid p valid
  rw [split] at run
  obtain ⟨m, c, _, hs⟩ := runOps_append pre post run
  let live := liveTau post p.outputs
  let ports := allSrcs p.ops ++ p.outputs
  have contains : ∀ a ∈ live, a ∈ allSrcs post ++ p.outputs := fun a h =>
    liveAt_sub_allSrcs_append_outs post p.outputs ((mem_dedupNat _).mp h)
  have pos : ∀ a ∈ live, 1 ≤ a := by
    intro a ha
    rcases List.mem_append.mp (contains a ha) with hi | ho
    · exact allSrcs_pos_of_runOps post hs a hi
    · exact (collectOutputs_props p.outputs col).2.1 a ho
  have charge : countGt 25 live ≤ countGt 25 ports := by
    rw [← count_above, ← count_above]
    apply noDup_sublist_le 0 (noDup_filter _ (noDup_dedupNat _))
    intro a ha
    obtain ⟨hl, hgt⟩ := List.mem_filter.mp ha
    refine List.mem_filter.mpr ⟨?_, hgt⟩
    rcases List.mem_append.mp (contains a hl) with hi | ho
    · exact List.mem_append_left _ (by rw [split, allSrcs_append]; exact List.mem_append_right _ hi)
    · exact List.mem_append_right _ ho
  have budget : countGt 25 ports ≤ 10 := by
    rw [show countGt 25 ports = opsReadsAbove 25 p + exitReadsAbove 25 p by
      simp [ports, countGt_append, opsReadsAbove, exitReadsAbove, sumList_ops_eq_countGt_allSrcs]]
    exact reads25
  intro a ha cheap
  apply Classical.byContradiction
  intro missing
  have crowded := countGt_ge_sub 25 (a :: live)
    (by
      intro b hb
      rcases List.mem_cons.mp hb with rfl | ht
      · exact ha
      · exact pos b ht)
    ⟨missing, noDup_dedupNat _⟩
  have notHigh : ¬ 25 < a := by omega
  simp only [countGt, sumList_cons, b2n_decide_neg notHigh, Nat.zero_add, List.length_cons]
    at crowded
  change (liveTau post p.outputs).length + 1 - 25 ≤ countGt 25 live at crowded
  omega

/-- At the common rank-loss cut, the twenty reads above 16 allow at most
seventeen distinct original directions in the permanent-output support. -/
theorem rank_loss_support (p : Program) (valid : ValidMatmul4x4 p)
    (reads16 : opsReadsAbove 16 p + exitReadsAbove 16 p ≤ 20) :
    ∃ pre i tail, p.ops = pre ++ i :: tail ∧
      (supportAddrs p (i :: tail)).length ≤ 17 ∧
      (∀ S ∈ [4, 9, 16],
        (supportAddrs p (i :: tail)).length + count (List.range' 1 S) (Untouched p pre) ≤
          count (List.range' 1 S) (· ∈ p.inputs) + countGt S (allSrcs pre)) ∧
      (∀ cells ∈ [List.range' 1 4, List.range' 5 5, List.range' 1 9],
        count cells (Permanent p (i :: tail)) + count cells (Needed p (i :: tail)) ≤ cells.length ∧
        count cells (Untouched p pre) ≤ count cells (Needed p (i :: tail)) ∧
        count cells (Support p (i :: tail)) + count cells (Untouched p pre) ≤
          count cells (· ∈ p.inputs) ∧
        count cells (Support p (i :: tail)) ≤ count cells (· ∈ allSrcs pre)) := by
  obtain ⟨pre, i, tail, split, width, cuts⟩ := RankLossResult.rank_loss_cut p valid
  have cap := cuts 16
  have support := support_prefix p valid split 16
  exact ⟨pre, i, tail, split, by omega, fun S _ => nested_support p valid split S,
    (first_nine p valid split).2⟩

/-- Under the two minimum-row read budgets both bands are filled at the
same boundary, and the permanent-output support fits the prefix charges. -/
theorem saturated_nested_support (p : Program) (valid : ValidMatmul4x4 p)
    (reads16 : opsReadsAbove 16 p + exitReadsAbove 16 p ≤ 20)
    (reads25 : opsReadsAbove 25 p + exitReadsAbove 25 p ≤ 10) :
    ∃ pre i tail, p.ops = pre ++ i :: tail ∧
      (supportAddrs p (i :: tail)).length ≤ 17 ∧
      (∀ S ∈ [4, 9, 16],
        (supportAddrs p (i :: tail)).length + count (List.range' 1 S) (Untouched p pre) ≤
          count (List.range' 1 S) (· ∈ p.inputs) + countGt S (allSrcs pre)) ∧
      ∀ cells ∈ [List.range' 1 4, List.range' 5 5, List.range' 1 9],
        count cells (Permanent p (i :: tail)) + count cells (Needed p (i :: tail)) = cells.length := by
  obtain ⟨pre, i, tail, split, width, cuts⟩ := RankLossResult.rank_loss_cut p valid
  have cap := cuts 16
  have support := support_prefix p valid split 16
  have filled := saturated_cells p valid split width reads25
  refine ⟨pre, i, tail, split, by omega, fun S _ => nested_support p valid split S, ?_⟩
  intro cells hcells
  apply filled_capacity
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcells
  rcases hcells with rfl | rfl | rfl <;>
    obtain ⟨j, hj, haddr⟩ := List.mem_range'.mp ha <;>
    exact filled a (by omega) (by omega)

end Matmul4x4.Proofs.NestedLabelSupport
