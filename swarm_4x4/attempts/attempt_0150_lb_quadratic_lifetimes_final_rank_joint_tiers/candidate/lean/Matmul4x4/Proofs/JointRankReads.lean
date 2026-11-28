import Matmul4x4.Proofs.RankLossResult

namespace Matmul4x4.Proofs.JointRankReads
open Matmul4x4.Spec Pigeonhole Algebra SpaceTime FourUse CutwidthM1 TierDecomp RankLossResult

private theorem noDup_count (a : Nat) (xs : List Nat) (hn : NoDup xs) : xs.count a ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases he : x = a
    · subst x
      simp [List.count_cons, List.count_eq_zero_of_not_mem hn.1]
    · simpa [List.count_cons, he] using ih hn.2

private theorem extra (a : Nat) (xs ys : List Nat) (hn : NoDup xs)
    (hsub : ∀ b ∈ xs, b ∈ ys) : xs.length + ys.count a ≤ ys.length + 1 := by
  let pick := fun b : Nat => b == a
  let other := fun b => !(pick b)
  have part (ls : List Nat) : ls.length = ls.count a + (ls.filter other).length := by
    rw [List.count_eq_length_filter]
    exact filter_partition_length pick other ls (by simp [other])
  have hx := noDup_count a xs hn
  have ht := noDup_sublist_le 0 (noDup_filter other hn) (ys := ys.filter other) (by
    intro b hb
    have hh := List.mem_filter.mp hb
    exact List.mem_filter.mpr ⟨hsub b hh.1,hh.2⟩)
  have h1 := part xs
  have h2 := part ys
  omega

private theorem app_src (a b : List Inst) : allSrcs (a++b) = allSrcs a ++ allSrcs b := by
  induction a with
  | nil => rfl
  | cons i a ih => simp [allSrcs, ih, List.append_assoc]

private theorem mul_le_count (a : Nat) (m : Mem) (ops : List Inst) :
    traceMulQZHits a m ops ≤ (allSrcs ops).count a := by
  classical
  have hh (m : Mem) (xs : List Nat) : addrQZHits a m xs ≤ xs.count a := by
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons x xs ih =>
      have hterm : (match memGet m x with
            | some v => b2n (decide (x = a ∧ isQZero v)) | none => 0) ≤
          (if x == a then 1 else 0) := by
        cases hx : memGet m x with
        | none => simp
        | some v =>
          by_cases he : x=a
          · subst x; simp only [beq_self_eq_true, ↓reduceIte, b2n]; split <;> omega
          · simp [he, b2n]
      change (match memGet m x with | some v => b2n (decide (x=a ∧ isQZero v)) | none => 0) +
        addrQZHits a m xs ≤ (x::xs).count a
      rw [List.count_cons]
      omega
  induction ops generalizing m with
  | nil => exact Nat.le_refl 0
  | cons i tail ih =>
    simp only [traceMulQZHits, allSrcs, List.count_append]
    have hi := hh m (instSrcs i)
    cases h : stepInst m 0 i with
    | none => cases isMulInst i <;> simp <;> omega
    | some st => have ht := ih st.1; cases isMulInst i <;> simp <;> omega

/-- The number of physical reads of a single high address, including exits,
is bounded by the slack above the common 35-cell width. -/
theorem address_slack (p : Program) (hv : ValidMatmul4x4 p) (S a : Nat) (ha : S<a) :
    35-S + ((allSrcs p.ops)++p.outputs).count a ≤ opsReadsAbove S p + exitReadsAbove S p + 1 := by
  obtain ⟨pre,i,tail,m,c,next,c',hp,hr,hs,_,_,hw,_⟩ := last_full_tiers p hv
  obtain ⟨_,_,_,f,cf,hrall,hc⟩ := unpack_valid p hv
  let live := liveTau (i::tail) p.outputs
  let reads := allSrcs p.ops ++ p.outputs
  have hsub (x : Nat) (hx : x ∈ live) : x ∈ reads := by
    have h := liveAt_sub_allSrcs_append_outs (i::tail) p.outputs ((mem_dedupNat _).mp hx)
    unfold reads
    rw [hp,app_src,List.append_assoc]
    exact List.mem_append_right _ h
  have hpos (x : Nat) (hx : x ∈ live) : 1≤x := by
    rcases List.mem_append.mp (hsub x hx) with h | h
    · exact allSrcs_pos_of_runOps _ hrall x h
    · exact (collectOutputs_props p.outputs hc).2.1 x h
  let high := fun b : Nat => decide (b>S)
  have he := extra a (live.filter high) (reads.filter high) (noDup_filter _ (noDup_dedupNat _)) (by
    intro x hx
    have hh := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨hsub x hh.1,hh.2⟩)
  have hg := countGt_ge_sub S live hpos (noDup_dedupNat _)
  have hc1 : (live.filter high).length = countGt S live := filter_gt_len_eq_countGt _ _
  have hc2 : (reads.filter high).length = countGt S reads := filter_gt_len_eq_countGt _ _
  have ha' : high a = true := decide_eq_true ha
  rw [List.count_filter ha', hc1, hc2] at he
  change 35 ≤ live.length at hw
  unfold reads at he
  rw [countGt_append] at he
  unfold opsReadsAbove exitReadsAbove
  rw [sumList_ops_eq_countGt_allSrcs]
  omega

/-- All high originals need a pure nonmultiplication read at the tight 16-cell tier. -/
theorem sixteen_nonmul (p : Program) (hv : ValidMatmul4x4 p)
    (h16 : opsReadsAbove 16 p + exitReadsAbove 16 p = 20) :
    16 ≤ traceNonMulQZero 16 (List.zip p.inputs (symbolicInputs 4)) p.ops := by
  apply nonmul_at_tier p hv 16
  intro a _ ha
  have he := address_slack p hv 16 a ha
  rw [List.count_append] at he
  have hm := mul_le_count a (List.zip p.inputs (symbolicInputs 4)) p.ops
  omega

/-- At the tight tier, at most four reads remain for exits, mixed forms,
and pure multiplication operands combined. -/
theorem sixteen_residual (p : Program) (hv : ValidMatmul4x4 p)
    (h16 : opsReadsAbove 16 p + exitReadsAbove 16 p = 20) :
    let m := List.zip p.inputs (symbolicInputs 4)
    exitReadsAbove 16 p + traceCount isQNonZero 16 m p.ops + traceMulQZero 16 m p.ops ≤ 4 := by
  intro m
  obtain ⟨_,_,_,_,_,hr,_⟩ := unpack_valid p hv
  have hn := sixteen_nonmul p hv h16
  have hs := opsReadsAbove_eq_two_split 16 p.ops hr
  have ht := traceQZero_eq_nonMul_add_mul 16 p.ops m
  unfold opsReadsAbove at h16
  dsimp only [m] at *
  omega

end Matmul4x4.Proofs.JointRankReads
