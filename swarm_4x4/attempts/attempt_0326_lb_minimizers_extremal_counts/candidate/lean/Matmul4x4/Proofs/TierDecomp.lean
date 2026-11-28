/-
  Exact Abel Tier Decomposition of `Spec.Program.cost` and `ValidMatmul4x4` unpacking:
  1. Monotonicity / square-threshold lower bounds on `Spec.ceilSqrtAux` & `Spec.addrCost`.
  2. `cost_ge_tier_sum`: `p.cost ≥ ∑_{S ∈ {0,1,4,9,16,25}} (opsReadsAbove S p + exitReadsAbove S p)`.
  3. Structural unpacking of `ValidMatmul4x4 p`.
-/
import Matmul4x4.Locked.Spec
import Matmul4x4.Proofs.Pigeonhole

namespace Matmul4x4.Proofs.TierDecomp

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole

theorem ceilSqrtAux_ge_self (fuel : Nat) : ∀ (a t : Nat), ceilSqrtAux fuel a t ≥ t := by
  induction fuel with
  | zero => intro _ t; exact Nat.le_refl t
  | succ fuel ih =>
    intro a t
    simp only [ceilSqrtAux]
    by_cases h : a ≤ t * t
    · rw [if_pos h]; exact Nat.le_refl t
    · rw [if_neg h]
      have iht := ih a (t + 1)
      omega

theorem ceilSqrtAux_gt_of_gt_sq (fuel : Nat) : ∀ (a t k : Nat),
    t ≤ k → k * k < a → k < t + fuel → ceilSqrtAux fuel a t ≥ k + 1 := by
  induction fuel with
  | zero => intro _ t k htk _ hfuel; omega
  | succ fuel ih =>
    intro a t k htk hsq hfuel
    simp only [ceilSqrtAux]
    have htt : t * t ≤ k * k := Nat.mul_le_mul htk htk
    have hnot : ¬ (a ≤ t * t) := by omega
    rw [if_neg hnot]
    by_cases heq : t = k
    · subst heq
      exact ceilSqrtAux_ge_self fuel a (t + 1)
    · exact ih a (t + 1) k (by omega) hsq (by omega)

theorem addrCost_ge_one {a : Nat} (_ : a ≥ 1) : addrCost a ≥ 1 :=
  ceilSqrtAux_ge_self a a 1

theorem addrCost_gt_of_gt_sq {a k : Nat} (hk : k ≥ 1) (hsq : k * k < a) :
    addrCost a ≥ k + 1 := by
  unfold addrCost
  have hk_le_sq : k ≤ k * k := by
    have := Nat.mul_le_mul_left k hk
    omega
  exact ceilSqrtAux_gt_of_gt_sq a a 1 k hk hsq (by omega)

def tierContribution (a : Nat) : Nat :=
  b2n (decide (a > 0)) + b2n (decide (a > 1)) + b2n (decide (a > 4)) +
  b2n (decide (a > 9)) + b2n (decide (a > 16)) + b2n (decide (a > 25))

theorem b2n_le_one (b : Bool) : b2n b ≤ 1 := by cases b <;> simp

theorem tierContribution_le_addrCost {a : Nat} (ha : a ≥ 1) :
    tierContribution a ≤ addrCost a := by
  have h0 : addrCost a ≥ 1 := addrCost_ge_one ha
  have hb1 := b2n_le_one (decide (a > 0))
  have hb2 := b2n_le_one (decide (a > 1))
  have hb3 := b2n_le_one (decide (a > 4))
  have hb4 := b2n_le_one (decide (a > 9))
  have hb5 := b2n_le_one (decide (a > 16))
  have hb6 := b2n_le_one (decide (a > 25))
  by_cases h25 : a > 25
  · have hc : addrCost a ≥ 6 := addrCost_gt_of_gt_sq (k := 5) (by omega) (by omega)
    unfold tierContribution; omega
  · have d25 := b2n_decide_neg h25
    by_cases h16 : a > 16
    · have hc : addrCost a ≥ 5 := addrCost_gt_of_gt_sq (k := 4) (by omega) (by omega)
      unfold tierContribution; omega
    · have d16 := b2n_decide_neg h16
      by_cases h9 : a > 9
      · have hc : addrCost a ≥ 4 := addrCost_gt_of_gt_sq (k := 3) (by omega) (by omega)
        unfold tierContribution; omega
      · have d9 := b2n_decide_neg h9
        by_cases h4 : a > 4
        · have hc : addrCost a ≥ 3 := addrCost_gt_of_gt_sq (k := 2) (by omega) (by omega)
          unfold tierContribution; omega
        · have d4 := b2n_decide_neg h4
          by_cases h1 : a > 1
          · have hc : addrCost a ≥ 2 := addrCost_gt_of_gt_sq (k := 1) (by omega) (by omega)
            unfold tierContribution; omega
          · have d1 := b2n_decide_neg h1
            unfold tierContribution; omega

def instSrcs : Inst → List Nat
  | .copy _ src => [src]
  | .add _ s1 s2 => [s1, s2]
  | .sub _ s1 s2 => [s1, s2]
  | .mul _ s1 s2 => [s1, s2]

def instDst : Inst → Nat
  | .copy d _ => d
  | .add d _ _ => d
  | .sub d _ _ => d
  | .mul d _ _ => d

def opsReadsAbove (S : Nat) (p : Program) : Nat :=
  sumList (fun i => countGt S (instSrcs i)) p.ops

def exitReadsAbove (S : Nat) (p : Program) : Nat :=
  countGt S p.outputs

theorem instReadCost_eq_sumList (i : Inst) :
    instReadCost i = sumList addrCost (instSrcs i) := by
  cases i <;> simp [instReadCost, instSrcs] <;> omega

theorem countGt_tiers_eq_sum_tierContribution (xs : List Nat) :
    countGt 0 xs + countGt 1 xs + countGt 4 xs +
    countGt 9 xs + countGt 16 xs + countGt 25 xs =
    sumList tierContribution xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold countGt at ih ⊢
    simp only [sumList_cons, tierContribution] at ih ⊢
    omega

theorem cost_ge_tier_sum (p : Program)
    (hops : ∀ i ∈ p.ops, ∀ s ∈ instSrcs i, s ≥ 1)
    (hout : ∀ a ∈ p.outputs, a ≥ 1) :
    p.cost ≥
      (opsReadsAbove 0 p + opsReadsAbove 1 p + opsReadsAbove 4 p +
       opsReadsAbove 9 p + opsReadsAbove 16 p + opsReadsAbove 25 p) +
      (exitReadsAbove 0 p + exitReadsAbove 1 p + exitReadsAbove 4 p +
       exitReadsAbove 9 p + exitReadsAbove 16 p + exitReadsAbove 25 p) := by
  unfold Program.cost
  rw [foldl_add_eq_sumList, foldl_add_eq_sumList]
  have hops_le :
      opsReadsAbove 0 p + opsReadsAbove 1 p + opsReadsAbove 4 p +
      opsReadsAbove 9 p + opsReadsAbove 16 p + opsReadsAbove 25 p ≤
      sumList instReadCost p.ops := by
    have hsum :
        opsReadsAbove 0 p + opsReadsAbove 1 p + opsReadsAbove 4 p +
        opsReadsAbove 9 p + opsReadsAbove 16 p + opsReadsAbove 25 p =
        sumList (fun i => sumList tierContribution (instSrcs i)) p.ops := by
      unfold opsReadsAbove
      suffices ∀ (ops : List Inst),
          sumList (fun i => countGt 0 (instSrcs i)) ops +
          sumList (fun i => countGt 1 (instSrcs i)) ops +
          sumList (fun i => countGt 4 (instSrcs i)) ops +
          sumList (fun i => countGt 9 (instSrcs i)) ops +
          sumList (fun i => countGt 16 (instSrcs i)) ops +
          sumList (fun i => countGt 25 (instSrcs i)) ops =
          sumList (fun i => sumList tierContribution (instSrcs i)) ops by
        exact this p.ops
      intro ops
      induction ops with
      | nil => rfl
      | cons inst rest ih =>
        have hinst := countGt_tiers_eq_sum_tierContribution (instSrcs inst)
        simp only [sumList_cons] at ih ⊢
        omega
    rw [hsum]
    apply sumList_le
    intro i hi
    rw [instReadCost_eq_sumList]
    exact sumList_le tierContribution addrCost (instSrcs i) (fun s hs =>
      tierContribution_le_addrCost (hops i hi s hs))
  have hout_le :
      exitReadsAbove 0 p + exitReadsAbove 1 p + exitReadsAbove 4 p +
      exitReadsAbove 9 p + exitReadsAbove 16 p + exitReadsAbove 25 p ≤
      sumList addrCost p.outputs := by
    unfold exitReadsAbove
    rw [countGt_tiers_eq_sum_tierContribution]
    exact sumList_le tierContribution addrCost p.outputs (fun a ha =>
      tierContribution_le_addrCost (hout a ha))
  omega

theorem stepInst_srcs_pos {mem mem' : Mem} {cost cost' : Nat} {inst : Inst}
    (h : stepInst mem cost inst = some (mem', cost')) :
    instDst inst ≥ 1 ∧ ∀ s ∈ instSrcs inst, s ≥ 1 ∧ (∃ v, memGet mem s = some v) := by
  cases inst with
  | copy dst src =>
    dsimp only [stepInst] at h
    by_cases hc : (dst < 1 || src < 1) = true
    · rw [if_pos hc] at h; cases h
    · rw [if_neg hc] at h
      have hd : dst ≥ 1 := by by_cases h1 : dst < 1; { simp [h1] at hc }; omega
      have hs : src ≥ 1 := by by_cases h1 : src < 1; { simp [h1] at hc }; omega
      cases hm : memGet mem src with
      | none => rw [hm] at h; cases h
      | some v =>
        refine ⟨hd, ?_⟩
        intro s hmem
        simp [instSrcs] at hmem
        subst hmem
        exact ⟨hs, v, hm⟩
  | add dst s1 s2 =>
    dsimp only [stepInst] at h
    by_cases hc : (dst < 1 || s1 < 1 || s2 < 1) = true
    · rw [if_pos hc] at h; cases h
    · rw [if_neg hc] at h
      have hd : dst ≥ 1 := by by_cases h1 : dst < 1; { simp [h1] at hc }; omega
      have hs1 : s1 ≥ 1 := by by_cases h1 : s1 < 1; { simp [h1] at hc }; omega
      have hs2 : s2 ≥ 1 := by by_cases h1 : s2 < 1; { simp [h1] at hc }; omega
      cases hm1 : memGet mem s1 with
      | none => rw [hm1] at h; cases h
      | some v1 =>
        cases hm2 : memGet mem s2 with
        | none => rw [hm1, hm2] at h; cases h
        | some v2 =>
          refine ⟨hd, ?_⟩
          intro s hmem
          simp [instSrcs] at hmem
          rcases hmem with rfl | rfl
          · exact ⟨hs1, v1, hm1⟩
          · exact ⟨hs2, v2, hm2⟩
  | sub dst s1 s2 =>
    dsimp only [stepInst] at h
    by_cases hc : (dst < 1 || s1 < 1 || s2 < 1) = true
    · rw [if_pos hc] at h; cases h
    · rw [if_neg hc] at h
      have hd : dst ≥ 1 := by by_cases h1 : dst < 1; { simp [h1] at hc }; omega
      have hs1 : s1 ≥ 1 := by by_cases h1 : s1 < 1; { simp [h1] at hc }; omega
      have hs2 : s2 ≥ 1 := by by_cases h1 : s2 < 1; { simp [h1] at hc }; omega
      cases hm1 : memGet mem s1 with
      | none => rw [hm1] at h; cases h
      | some v1 =>
        cases hm2 : memGet mem s2 with
        | none => rw [hm1, hm2] at h; cases h
        | some v2 =>
          refine ⟨hd, ?_⟩
          intro s hmem
          simp [instSrcs] at hmem
          rcases hmem with rfl | rfl
          · exact ⟨hs1, v1, hm1⟩
          · exact ⟨hs2, v2, hm2⟩
  | mul dst s1 s2 =>
    dsimp only [stepInst] at h
    by_cases hc : (dst < 1 || s1 < 1 || s2 < 1) = true
    · rw [if_pos hc] at h; cases h
    · rw [if_neg hc] at h
      have hd : dst ≥ 1 := by by_cases h1 : dst < 1; { simp [h1] at hc }; omega
      have hs1 : s1 ≥ 1 := by by_cases h1 : s1 < 1; { simp [h1] at hc }; omega
      have hs2 : s2 ≥ 1 := by by_cases h1 : s2 < 1; { simp [h1] at hc }; omega
      cases hm1 : memGet mem s1 with
      | none => rw [hm1] at h; cases h
      | some v1 =>
        cases hm2 : memGet mem s2 with
        | none => rw [hm1, hm2] at h; cases h
        | some v2 =>
          refine ⟨hd, ?_⟩
          intro s hmem
          simp [instSrcs] at hmem
          rcases hmem with rfl | rfl
          · exact ⟨hs1, v1, hm1⟩
          · exact ⟨hs2, v2, hm2⟩

theorem runOps_srcs_pos (ops : List Inst) :
    ∀ {mem finalMem : Mem} {cost finalCost : Nat},
      runOps mem cost ops = some (finalMem, finalCost) →
      ∀ i ∈ ops, ∀ s ∈ instSrcs i, s ≥ 1 := by
  induction ops with
  | nil => intro _ _ _ _ _ i hi; cases hi
  | cons inst rest ih =>
    intro mem finalMem cost finalCost hrun i hi
    unfold runOps at hrun
    cases hs : stepInst mem cost inst with
    | none => rw [hs] at hrun; cases hrun
    | some mc =>
      rcases mc with ⟨mem', cost'⟩
      rw [hs] at hrun
      cases hi with
      | head =>
        intro s hmem
        exact ((stepInst_srcs_pos hs).2 s hmem).1
      | tail _ hrest =>
        exact ih hrun i hrest

theorem collectOutputs_props (outs : List Nat) :
    ∀ {mem : Mem} {cost finalCost : Nat} {actual : List Poly},
      collectOutputs mem cost outs = some (actual, finalCost) →
      outs.length = actual.length ∧
      (∀ a ∈ outs, a ≥ 1) ∧
      (∀ idx, idx < outs.length → memGet mem (nthDef 0 outs idx) = some (nthDef [] actual idx)) := by
  induction outs with
  | nil =>
    intro _ _ _ actual h
    simp only [collectOutputs, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    exact ⟨rfl, (fun _ ha => by cases ha), (fun _ hi => by simp at hi)⟩
  | cons a rest ih =>
    intro mem cost finalCost actual h
    unfold collectOutputs at h
    by_cases ha : a < 1
    · rw [if_pos ha] at h; cases h
    · rw [if_neg ha] at h
      cases hm : memGet mem a with
      | none => rw [hm] at h; cases h
      | some v =>
        cases hc : collectOutputs mem (cost + addrCost a) rest with
        | none => rw [hm, hc] at h; cases h
        | some vr =>
          rcases vr with ⟨vs, fc⟩
          rw [hm, hc] at h
          injection h with hpair
          injection hpair with hvs hfc
          subst hvs hfc
          obtain ⟨hlen, hpos, hnth⟩ := ih hc
          refine ⟨by simp [hlen], ?_, ?_⟩
          · intro x hx
            cases hx with
            | head => omega
            | tail _ hrx => exact hpos x hrx
          · intro idx hidx
            cases idx with
            | zero => exact hm
            | succ idx' =>
              simp only [List.length_cons] at hidx
              exact hnth idx' (by omega)

theorem contains_true_of_mem {xs : List Nat} {x : Nat} (h : x ∈ xs) :
    xs.contains x = true := by
  induction xs with
  | nil => cases h
  | cons a as ih =>
    cases h with
    | head => simp
    | tail _ hm =>
      have ihr := ih hm
      by_cases hxa : x = a
      · subst hxa; simp
      · have h1 : (x == a) = false := beq_false_of_ne' hxa
        have h2 : (a == x) = false := beq_false_of_ne' (Ne.symm hxa)
        rw [List.contains_eq_mem]; exact decide_eq_true (List.Mem.tail a hm)

theorem noDup_of_allDistinct {xs : List Nat} (h : allDistinct xs = true) :
    NoDup xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    unfold allDistinct at h
    simp only [Bool.and_eq_true] at h
    refine ⟨?_, ih h.2⟩
    intro hm
    have hc := contains_true_of_mem hm
    rw [hc] at h
    cases h.1

private theorem symbolicInputs4_len : (symbolicInputs 4).length = 32 := rfl

theorem unpack_valid (p : Program) (hv : ValidMatmul4x4 p) :
    p.inputs.length = 32 ∧
    (∀ a ∈ p.inputs, a ≥ 1) ∧
    NoDup p.inputs ∧
    ∃ finalMem opsCost,
      runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost) ∧
      collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost) := by
  unfold ValidMatmul4x4 scoreMatmul at hv
  cases hsim : simulate p (symbolicInputs 4) with
  | none => rw [hsim] at hv; cases hv
  | some res =>
    rcases res with ⟨actual, cost⟩
    rw [hsim] at hv; dsimp only [] at hv
    by_cases heq : (actual == expectedMatmulOutputs 4) = true
    · rw [if_pos heq] at hv
      injection hv with hcost_eq
      have hact : actual = expectedMatmulOutputs 4 := eq_of_beq heq
      subst hact hcost_eq
      dsimp only [simulate] at hsim
      have hsym_len : (symbolicInputs 4).length = 32 := symbolicInputs4_len
      by_cases hlen_ne : (p.inputs.length != (symbolicInputs 4).length) = true
      · rw [if_pos hlen_ne] at hsim; cases hsim
      · rw [if_neg hlen_ne] at hsim
        have hlen : p.inputs.length = 32 := by
          by_cases hle : p.inputs.length = 32
          · exact hle
          · exfalso; rw [hsym_len] at hlen_ne; simp [hle] at hlen_ne
        by_cases hall : (!(p.inputs.all (· ≥ 1))) = true
        · rw [if_pos hall] at hsim; cases hsim
        · rw [if_neg hall] at hsim
          have hall' : p.inputs.all (· ≥ 1) = true := by
            cases hb : p.inputs.all (· ≥ 1)
            · rw [hb] at hall; simp at hall
            · rfl
          have hpos : ∀ a ∈ p.inputs, a ≥ 1 := by
            intro a ha
            rw [List.all_eq_true] at hall'
            exact of_decide_eq_true (hall' a ha)
          by_cases hdist : (!(allDistinct p.inputs)) = true
          · rw [if_pos hdist] at hsim; cases hsim
          · rw [if_neg hdist] at hsim
            have hdist' : allDistinct p.inputs = true := by
              cases hb : allDistinct p.inputs
              · rw [hb] at hdist; simp at hdist
              · rfl
            cases hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops with
            | none => rw [hrun] at hsim; cases hsim
            | some fmc =>
              rcases fmc with ⟨finalMem, opsCost⟩
              rw [hrun] at hsim
              exact ⟨hlen, hpos, noDup_of_allDistinct hdist', finalMem, opsCost, rfl, hsim⟩
    · rw [if_neg heq] at hv; cases hv

end Matmul4x4.Proofs.TierDecomp
