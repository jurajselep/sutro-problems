import Matmul4x4.Proofs.EvictionCharge

namespace Matmul4x4.Proofs.NestedPivotResidency

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.CutwidthM1
open Matmul4x4.Proofs.FourUse Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.DependencyPaths Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.LoomisWhitney

def permanent (post : List Inst) (outs : List Nat) : List Nat :=
  outs.filter (fun a => decide (a ∉ post.map instDst))

noncomputable def operands (post : List Inst) (outs : List Nat) : List Nat :=
  (liveTau post outs).filter (fun a => decide (a ∉ permanent post outs))

def count (keep : Nat → Bool) (xs : List Nat) : Nat :=
  (xs.filter keep).length

def low (a : Nat) : Bool := decide (1 ≤ a ∧ a ≤ 4)
def middle (a : Nat) : Bool := decide (5 ≤ a ∧ a ≤ 9)

private theorem count_le {xs ys : List Nat} (keep : Nat → Bool)
    (nd : NoDup xs) (sub : xs ⊆ ys) : count keep xs ≤ count keep ys := by
  apply Nat.le_trans (m := count keep (dedupNat ys))
  · apply noDup_sublist_le 0 (noDup_filter _ nd)
    intro a ha
    obtain ⟨hx, hk⟩ := List.mem_filter.mp ha
    exact List.mem_filter.mpr ⟨(mem_dedupNat _).mpr (sub hx), hk⟩
  · apply noDup_sublist_le 0 (noDup_filter _ (noDup_dedupNat _))
    intro a ha
    obtain ⟨hx, hk⟩ := List.mem_filter.mp ha
    exact List.mem_filter.mpr ⟨(mem_dedupNat _).mp hx, hk⟩

private theorem count_append (keep : Nat → Bool) (xs ys : List Nat) :
    count keep (xs ++ ys) = count keep xs + count keep ys := by
  simp [count]

private theorem perm_live {a : Nat} {post : List Inst} {outs : List Nat}
    (ha : a ∈ permanent post outs) : a ∈ liveTau post outs :=
  (mem_dedupNat _).mpr (List.mem_append_right _ ha)

private theorem operand_read {a : Nat} {post : List Inst} {outs : List Nat}
    (ha : a ∈ operands post outs) : a ∈ readBeforeWrite post := by
  obtain ⟨hl, hn⟩ := List.mem_filter.mp ha
  exact (List.mem_append.mp ((mem_dedupNat _).mp hl)).elim id
    (fun hp => False.elim (of_decide_eq_true hn hp))

theorem live_partition (keep : Nat → Bool) (post : List Inst) (outs : List Nat)
    (nd : NoDup outs) :
    count keep (liveTau post outs) = count keep (permanent post outs) +
      count keep (operands post outs) := by
  let live := liveTau post outs
  let final := permanent post outs
  let test := fun a => decide (a ∈ final)
  have part := filter_partition_length test (fun a => decide (a ∉ final))
    (live.filter keep) (by intro a _; by_cases h : a ∈ final <;> simp [test, h])
  have eqFinal : ((live.filter keep).filter test).length = count keep final := by
    apply Nat.le_antisymm
    · apply noDup_sublist_le 0 (noDup_filter _ (noDup_filter _ (noDup_dedupNat _)))
      intro a ha
      obtain ⟨hk, hf⟩ := List.mem_filter.mp ha
      exact List.mem_filter.mpr ⟨of_decide_eq_true hf, (List.mem_filter.mp hk).2⟩
    · apply noDup_sublist_le 0 (noDup_filter _ (noDup_filter _ nd))
      intro a ha
      obtain ⟨hf, hk⟩ := List.mem_filter.mp ha
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨perm_live hf, hk⟩, decide_eq_true hf⟩
  change count keep live = _
  unfold count
  rw [eqFinal] at part
  simpa only [count, operands, List.filter_filter, Bool.and_comm] using part

private theorem cap (lo hi : Nat) (xs : List Nat) (nd : NoDup xs) :
    count (fun a => decide (lo ≤ a ∧ a < hi)) xs ≤ hi - lo := by
  let band := xs.filter (fun a => decide (lo ≤ a ∧ a < hi))
  change band.length ≤ hi - lo
  have inBand (i : Nat) (h : i < band.length) : lo ≤ nthDef 0 band i ∧ nthDef 0 band i < hi :=
    of_decide_eq_true (List.mem_filter.mp (nthDef_mem 0 band i h)).2
  apply inj_le (hi - lo) band.length (fun i => nthDef 0 band i - lo)
  · intro i hi'
    have h := inBand i hi'
    omega
  · intro i j hi' hj' eq
    have h₁ := inBand i hi'
    have h₂ := inBand j hj'
    exact nthDef_inj_of_noDup 0 band (noDup_filter _ nd) i j hi' hj' (by omega)

/-- Count the old operand version and a separate read of the new version.
The new-version read must occur before any subsequent overwrite. -/
theorem operand_charge (keep : Nat → Bool) (i : Inst) (tail : List Inst)
    (outs : List Nat) (old : instDst i ∈ instSrcs i) :
    count keep (operands (i :: tail) outs) +
      (if keep (instDst i) = true ∧ instDst i ∈ readBeforeWrite tail then 1 else 0) ≤
      count keep (allSrcs (i :: tail)) := by
  classical
  let d := instDst i
  let need := operands (i :: tail) outs
  have nd : NoDup need := noDup_filter _ (noDup_dedupNat _)
  split
  next h =>
    obtain ⟨hk, hnew⟩ := h
    have hit : d ∈ allSrcs tail := readBeforeWrite_sub_allSrcs tail hnew
    let rest := instSrcs i ++ (allSrcs tail).erase d
    have perm : (allSrcs (i :: tail)).Perm (d :: rest) := by
      change (instSrcs i ++ allSrcs tail).Perm _
      exact ((List.perm_cons_erase hit).append_left _).trans List.perm_middle
    have sub : need ⊆ rest := by
      intro a ha
      by_cases eq : a = d
      · subst a
        exact List.mem_append_left _ old
      have hs := readBeforeWrite_sub_allSrcs _ (operand_read ha)
      rcases List.mem_append.mp hs with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ ((List.mem_erase_of_ne eq).mpr h)
    have h := count_le keep nd sub
    unfold count at *
    rw [(perm.filter keep).length_eq]
    simp [hk, d] at *
    omega
  next =>
    simpa using count_le keep nd
      (ys := allSrcs (i :: tail)) (fun _ ha => readBeforeWrite_sub_allSrcs _ (operand_read ha))

private theorem pivot_is_read (p : Program) {i : Inst} {tail : List Inst}
    {m next f : Mem} {c cn cf : Nat}
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hs : stepInst m c i = some (next,cn))
    (ht : runOps next cn tail = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (hm : isMulInst i = true) (hl : instDst i ∈ liveAt tail p.outputs) :
    instDst i ∈ readBeforeWrite tail := by
  rcases List.mem_append.mp hl with hread | hfinal
  · exact hread
  obtain ⟨ho, hn⟩ := List.mem_filter.mp hfinal
  obtain ⟨j,hj,haddr⟩ := exists_nthDef_of_mem 0 p.outputs ho
  obtain ⟨hlen,_,hget⟩ := collectOutputs_props p.outputs hc
  rw [expectedMatmulOutputs4_len] at hlen
  let idx : Fin 16 := ⟨j, by omega⟩
  have hv := hget j hj
  rw [haddr, runOps_not_dst_eq tail ht (of_decide_eq_true hn)] at hv
  have heq : qOfPoly (nthDef [] (expectedMatmulOutputs 4) j) = cOutIdx idx := by
    let row : Fin 4 := ⟨j / 4, by omega⟩
    let col : Fin 4 := ⟨j % 4, by omega⟩
    have he : 4 * row.val + col.val = j := by dsimp [row, col]; omega
    simp only [cOutIdx, idx]
    change _ = cOut row col
    simpa only [he] using qOfPoly_expected row col
  cases i with
  | copy | add | sub => contradiction
  | mul d s t =>
    obtain ⟨u,w,v,hu,hw,hprod,rfl⟩ := stepInst_mul_inv hs
    simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
    have hq := (polyMulChecked_props (hd _ _ hu) (hd _ _ hw) hprod).2.2.1
    rw [hv, heq] at hq
    exact False.elim (cOutIdx_not_imDimLe_7 idx (hq ▸ imDimLe_mono (by decide) (imDimLe_wedge _ _)))

private theorem noDup_of_nodup {xs : List Nat} (h : xs.Nodup) : NoDup xs := by
  induction xs with
  | nil => exact trivial
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp h
    exact ⟨ha, ih ht⟩

private theorem filled (lo width : Nat) (xs : List Nat) (nd : NoDup xs)
    (hfill : ∀ a, lo ≤ a → a < lo + width → a ∈ xs) :
    count (fun a => decide (lo ≤ a ∧ a < lo + width)) xs = width := by
  let keep := fun a => decide (lo ≤ a ∧ a < lo + width)
  let band := List.range' lo width
  have hmem (a : Nat) (h : a ∈ band) : lo ≤ a ∧ a < lo + width := by
    obtain ⟨i, hi, he⟩ := List.mem_range'.mp h
    omega
  have hsub : band ⊆ xs := fun a h => hfill a (hmem a h).1 (hmem a h).2
  have lower := count_le keep (noDup_of_nodup List.nodup_range') hsub
  have hfilter : band.filter keep = band :=
    List.filter_eq_self.mpr (fun a h => decide_eq_true (hmem a h))
  change (band.filter keep).length ≤ _ at lower
  rw [hfilter, List.length_range'] at lower
  have upper := cap lo (lo + width) xs nd
  have hupper : count keep xs ≤ width := by simpa [keep] using upper
  exact Nat.le_antisymm hupper lower

/-- The last rank-loss boundary fills both bands. Its old operand and new
product are read separately, so the pivot adds one read in its own band. -/
theorem tight_nested_cut (p : Program) (valid : ValidMatmul4x4 p)
    (budget : opsReadsAbove 25 p + exitReadsAbove 25 p ≤ 10) :
    ∃ pre i tail, p.ops = pre ++ i :: tail ∧
      let post := i :: tail
      let final := permanent post p.outputs
      let need := operands post p.outputs
      count low final + count low need = 4 ∧
      count middle final + count middle need = 5 ∧
      final.length + need.length = 35 ∧
      instDst i ≤ 25 ∧
      (∀ lo width : Nat, 1 ≤ lo → lo + width ≤ 26 →
        let keep := fun a => decide (lo ≤ a ∧ a < lo + width)
        count keep final + count keep need = width) ∧
      ∀ keep : Nat → Bool,
        count keep (allSrcs pre) + count keep need +
          (if keep (instDst i) then 1 else 0) ≤ count keep (allSrcs p.ops) := by
  classical
  obtain ⟨pre,i,tail,m,c,next,cn,f,cf,splitOps,hr,hs,ht,_,_,width,_,mul,old,hdst,live,fill,_,_,_⟩ :=
    EvictionCharge.tight_boundary p valid 25 (by decide) (by omega)
  obtain ⟨_,_,_,f',cf',hr',col'⟩ := unpack_valid p valid
  rw [splitOps] at hr'
  obtain ⟨m',c',hp',ht'⟩ := runOps_append pre (i :: tail) hr'
  rw [hr] at hp'
  cases hp'
  simp only [runOps, hs, ht, Option.some.injEq, Prod.mk.injEq] at ht'
  obtain ⟨rfl,rfl⟩ := ht'
  obtain ⟨_,_,nd⟩ := noDup_outputs_of_valid col'
  have hd := runOps_preserves_validDeg pre hr
    (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1)
  have hnew := pivot_is_read p hd hs ht col' mul live
  have hfill (a : Nat) (h₁ : 1 ≤ a) (h₂ : a ≤ 25) : a ∈ liveTau (i :: tail) p.outputs :=
    (mem_dedupNat _).mpr (fill a h₁ h₂)
  refine ⟨pre,i,tail,splitOps,?_,?_,?_,hdst,?_,?_⟩
  · rw [← live_partition low _ _ nd]
    unfold low
    have h := filled 1 4 (liveTau (i :: tail) p.outputs) (noDup_dedupNat _)
      (fun a h₁ h₂ => hfill a h₁ (by omega))
    simpa only [low, show ∀ a : Nat, (1 ≤ a ∧ a < 1 + 4) ↔ (1 ≤ a ∧ a ≤ 4) by omega] using h
  · rw [← live_partition middle _ _ nd]
    unfold middle
    have h := filled 5 5 (liveTau (i :: tail) p.outputs) (noDup_dedupNat _)
      (fun a h₁ h₂ => hfill a (by omega) (by omega))
    simpa only [middle, show ∀ a : Nat, (5 ≤ a ∧ a < 5 + 5) ↔ (5 ≤ a ∧ a ≤ 9) by omega] using h
  · have h := live_partition (fun _ => true) (i :: tail) p.outputs nd
    have filterTrue (xs : List Nat) : xs.filter (fun _ => true) = xs :=
      List.filter_eq_self.mpr (fun _ _ => rfl)
    simpa only [count, filterTrue, width] using h.symm
  · intro lo width hlo hhi
    dsimp only
    rw [← live_partition _ _ _ nd]
    exact filled lo width _ (noDup_dedupNat _)
      (fun a ha hb => hfill a (by omega) (by omega))
  · intro keep
    rw [splitOps, allSrcs_append, count_append]
    have h := operand_charge keep i tail p.outputs old
    simp only [hnew, and_true] at h
    omega

/-- The two band read reserves hold at one boundary and add to a nine-cell
reserve. The pivot's new version charges only its own band. -/
theorem tight_nested_read_reserve (p : Program) (valid : ValidMatmul4x4 p)
    (budget : opsReadsAbove 25 p + exitReadsAbove 25 p ≤ 10) :
    ∃ pre i tail, p.ops = pre ++ i :: tail ∧
      let final := permanent (i :: tail) p.outputs
      let need := operands (i :: tail) p.outputs
      let reserve := fun keep => count keep (allSrcs pre) +
        (if keep (instDst i) then 1 else 0)
      let available := fun keep => count keep (allSrcs p.ops) + count keep final
      count low final + count low need = 4 ∧
      count middle final + count middle need = 5 ∧
      4 + reserve low ≤ available low ∧
      5 + reserve middle ≤ available middle ∧
      9 + reserve low + reserve middle ≤ available low + available middle := by
  obtain ⟨pre,i,tail,split,h₄,h₅,_,_,_,charge⟩ := tight_nested_cut p valid budget
  refine ⟨pre,i,tail,split,h₄,h₅,?_,?_,?_⟩
  all_goals
    dsimp only
    have lowCharge := charge low
    have middleCharge := charge middle
    omega

end Matmul4x4.Proofs.NestedPivotResidency
