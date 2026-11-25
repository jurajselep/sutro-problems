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

theorem ceilSqrtAux_ge_self : ∀ (fuel a t : Nat), ceilSqrtAux fuel a t ≥ t
  | 0, _, t => Nat.le_refl t
  | fuel + 1, a, t => by
    simp only [ceilSqrtAux]
    split
    · exact Nat.le_refl t
    · have ih := ceilSqrtAux_ge_self fuel a (t + 1)
      omega

theorem ceilSqrtAux_gt_of_gt_sq : ∀ (fuel a t k : Nat),
    t ≤ k → k * k < a → k < t + fuel → ceilSqrtAux fuel a t ≥ k + 1
  | 0, _, t, k, htk, _, hfuel => by omega
  | fuel + 1, a, t, k, htk, hsq, hfuel => by
    simp only [ceilSqrtAux]
    have htt : t * t ≤ k * k := Nat.mul_le_mul htk htk
    have hnot : ¬ (a ≤ t * t) := by omega
    simp only [hnot, ↓reduceIte]
    by_cases heq : t = k
    · subst heq
      exact ceilSqrtAux_ge_self fuel a (t + 1)
    · exact ceilSqrtAux_gt_of_gt_sq fuel a (t + 1) k (by omega) hsq (by omega)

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

theorem b2n_le_one (b : Bool) : b2n b ≤ 1 := by cases b <;> decide

theorem tierContribution_le_addrCost {a : Nat} (ha : a ≥ 1) :
    tierContribution a ≤ addrCost a := by
  have h0 : addrCost a ≥ 1 := addrCost_ge_one ha
  by_cases h25 : a > 25
  · have hc : addrCost a ≥ 6 := addrCost_gt_of_gt_sq (k := 5) (by omega) (by omega)
    have hb1 := b2n_le_one (decide (a > 0))
    have hb2 := b2n_le_one (decide (a > 1))
    have hb3 := b2n_le_one (decide (a > 4))
    have hb4 := b2n_le_one (decide (a > 9))
    have hb5 := b2n_le_one (decide (a > 16))
    have hb6 := b2n_le_one (decide (a > 25))
    unfold tierContribution; omega
  · have d25 : b2n (decide (a > 25)) = 0 := by simp [b2n, h25]
    by_cases h16 : a > 16
    · have hc : addrCost a ≥ 5 := addrCost_gt_of_gt_sq (k := 4) (by omega) (by omega)
      have hb1 := b2n_le_one (decide (a > 0))
      have hb2 := b2n_le_one (decide (a > 1))
      have hb3 := b2n_le_one (decide (a > 4))
      have hb4 := b2n_le_one (decide (a > 9))
      have hb5 := b2n_le_one (decide (a > 16))
      unfold tierContribution; omega
    · have d16 : b2n (decide (a > 16)) = 0 := by simp [b2n, h16]
      by_cases h9 : a > 9
      · have hc : addrCost a ≥ 4 := addrCost_gt_of_gt_sq (k := 3) (by omega) (by omega)
        have hb1 := b2n_le_one (decide (a > 0))
        have hb2 := b2n_le_one (decide (a > 1))
        have hb3 := b2n_le_one (decide (a > 4))
        have hb4 := b2n_le_one (decide (a > 9))
        unfold tierContribution; omega
      · have d9 : b2n (decide (a > 9)) = 0 := by simp [b2n, h9]
        by_cases h4 : a > 4
        · have hc : addrCost a ≥ 3 := addrCost_gt_of_gt_sq (k := 2) (by omega) (by omega)
          have hb1 := b2n_le_one (decide (a > 0))
          have hb2 := b2n_le_one (decide (a > 1))
          have hb3 := b2n_le_one (decide (a > 4))
          unfold tierContribution; omega
        · have d4 : b2n (decide (a > 4)) = 0 := by simp [b2n, h4]
          by_cases h1 : a > 1
          · have hc : addrCost a ≥ 2 := addrCost_gt_of_gt_sq (k := 1) (by omega) (by omega)
            have hb1 := b2n_le_one (decide (a > 0))
            have hb2 := b2n_le_one (decide (a > 1))
            unfold tierContribution; omega
          · have d1 : b2n (decide (a > 1)) = 0 := by simp [b2n, h1]
            have hb1 := b2n_le_one (decide (a > 0))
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
  cases i <;> simp [instReadCost, instSrcs, sumList] <;> omega

theorem countGt_tiers_eq_sum_tierContribution :
    ∀ (xs : List Nat),
      countGt 0 xs + countGt 1 xs + countGt 4 xs +
      countGt 9 xs + countGt 16 xs + countGt 25 xs =
      sumList tierContribution xs
  | [] => rfl
  | x :: xs => by
    have ih := countGt_tiers_eq_sum_tierContribution xs
    simp only [countGt, sumList, tierContribution] at ih ⊢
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
      induction p.ops with
      | nil => rfl
      | cons inst rest ih =>
        have hinst := countGt_tiers_eq_sum_tierContribution (instSrcs inst)
        simp only [sumList] at ih ⊢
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
    unfold stepInst at h
    by_cases hc : (dst < 1 || src < 1) = true
    · simp [hc] at h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      have hd : dst ≥ 1 := by
        by_cases h1 : dst < 1
        · simp [h1] at hc
        · omega
      have hs : src ≥ 1 := by
        by_cases h1 : src < 1
        · simp [h1] at hc
        · omega
      cases hm : memGet mem src with
      | none => simp [hm] at h
      | some v =>
        refine ⟨hd, ?_⟩
        intro s hmem
        simp [instSrcs] at hmem
        subst hmem
        exact ⟨hs, v, hm⟩
  | add dst s1 s2 =>
    unfold stepInst at h
    by_cases hc : (dst < 1 || s1 < 1 || s2 < 1) = true
    · simp [hc] at h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      have hd : dst ≥ 1 := by by_cases h1 : dst < 1; { simp [h1] at hc }; omega
      have hs1 : s1 ≥ 1 := by by_cases h1 : s1 < 1; { simp [h1] at hc }; omega
      have hs2 : s2 ≥ 1 := by by_cases h1 : s2 < 1; { simp [h1] at hc }; omega
      cases hm1 : memGet mem s1 with
      | none => simp [hm1] at h
      | some v1 =>
        cases hm2 : memGet mem s2 with
        | none => simp [hm1, hm2] at h
        | some v2 =>
          refine ⟨hd, ?_⟩
          intro s hmem
          simp [instSrcs] at hmem
          rcases hmem with rfl | rfl
          · exact ⟨hs1, v1, hm1⟩
          · exact ⟨hs2, v2, hm2⟩
  | sub dst s1 s2 =>
    unfold stepInst at h
    by_cases hc : (dst < 1 || s1 < 1 || s2 < 1) = true
    · simp [hc] at h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      have hd : dst ≥ 1 := by by_cases h1 : dst < 1; { simp [h1] at hc }; omega
      have hs1 : s1 ≥ 1 := by by_cases h1 : s1 < 1; { simp [h1] at hc }; omega
      have hs2 : s2 ≥ 1 := by by_cases h1 : s2 < 1; { simp [h1] at hc }; omega
      cases hm1 : memGet mem s1 with
      | none => simp [hm1] at h
      | some v1 =>
        cases hm2 : memGet mem s2 with
        | none => simp [hm1, hm2] at h
        | some v2 =>
          refine ⟨hd, ?_⟩
          intro s hmem
          simp [instSrcs] at hmem
          rcases hmem with rfl | rfl
          · exact ⟨hs1, v1, hm1⟩
          · exact ⟨hs2, v2, hm2⟩
  | mul dst s1 s2 =>
    unfold stepInst at h
    by_cases hc : (dst < 1 || s1 < 1 || s2 < 1) = true
    · simp [hc] at h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      have hd : dst ≥ 1 := by by_cases h1 : dst < 1; { simp [h1] at hc }; omega
      have hs1 : s1 ≥ 1 := by by_cases h1 : s1 < 1; { simp [h1] at hc }; omega
      have hs2 : s2 ≥ 1 := by by_cases h1 : s2 < 1; { simp [h1] at hc }; omega
      cases hm1 : memGet mem s1 with
      | none => simp [hm1] at h
      | some v1 =>
        cases hm2 : memGet mem s2 with
        | none => simp [hm1, hm2] at h
        | some v2 =>
          refine ⟨hd, ?_⟩
          intro s hmem
          simp [instSrcs] at hmem
          rcases hmem with rfl | rfl
          · exact ⟨hs1, v1, hm1⟩
          · exact ⟨hs2, v2, hm2⟩

theorem runOps_srcs_pos : ∀ (ops : List Inst) {mem finalMem : Mem} {cost finalCost : Nat},
    runOps mem cost ops = some (finalMem, finalCost) →
    ∀ i ∈ ops, ∀ s ∈ instSrcs i, s ≥ 1
  | [], _, _, _, _, _, i, hi => by cases hi
  | inst :: rest, mem, finalMem, cost, finalCost, hrun, i, hi => by
    unfold runOps at hrun
    cases hs : stepInst mem cost inst with
    | none => simp [hs] at hrun
    | some mc =>
      simp only [hs] at hrun
      cases hi with
      | head =>
        intro s hmem
        exact ((stepInst_srcs_pos hs).2 s hmem).1
      | tail _ hrest =>
        exact runOps_srcs_pos rest hrun i hrest

theorem collectOutputs_props :
    ∀ (outs : List Nat) {mem : Mem} {cost finalCost : Nat} {actual : List Poly},
      collectOutputs mem cost outs = some (actual, finalCost) →
      outs.length = actual.length ∧
      (∀ a ∈ outs, a ≥ 1) ∧
      (∀ idx, idx < outs.length → memGet mem (nthDef 0 outs idx) = some (nthDef [] actual idx))
  | [], _, _, _, _, h => by
    simp only [collectOutputs, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    exact ⟨rfl, fun _ ha => by cases ha, fun _ hi => by simp at hi⟩
  | a :: rest, mem, cost, finalCost, actual, h => by
    unfold collectOutputs at h
    by_cases ha : a < 1
    · simp [ha] at h
    · simp only [ha, ↓reduceIte] at h
      cases hm : memGet mem a with
      | none => simp [hm] at h
      | some v =>
        cases hc : collectOutputs mem (cost + addrCost a) rest with
        | none => simp [hm, hc] at h
        | some vr =>
          rcases vr with ⟨vs, fc⟩
          simp only [hm, hc, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          obtain ⟨hlen, hpos, hnth⟩ := collectOutputs_props rest hc
          refine ⟨by simp [hlen], ?_, ?_⟩
          · intro x hx
            cases hx with
            | head => omega
            | tail _ hrx => exact hpos x hrx
          · intro idx hidx
            cases idx with
            | zero => exact hm
            | succ idx' =>
              exact hnth idx' (by simp at hidx; omega)

theorem contains_true_of_mem : ∀ {xs : List Nat} {x : Nat}, x ∈ xs → xs.contains x = true
  | [], _, h => by cases h
  | a :: as, x, h => by
    cases h with
    | head => simp [List.contains, List.elem]
    | tail _ hm =>
      have ih := contains_true_of_mem hm
      simp only [List.contains, List.elem] at ih ⊢
      cases x == a <;> simp [ih]

theorem noDup_of_allDistinct : ∀ {xs : List Nat}, allDistinct xs = true → NoDup xs
  | [], _ => trivial
  | x :: xs, h => by
    unfold allDistinct at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    refine ⟨?_, noDup_of_allDistinct h.2⟩
    intro hm
    have hc := contains_true_of_mem hm
    rw [h.1] at hc
    cases hc

theorem unpack_valid (p : Program) (hv : ValidMatmul4x4 p) :
    p.inputs.length = 32 ∧
    (∀ a ∈ p.inputs, a ≥ 1) ∧
    NoDup p.inputs ∧
    ∃ finalMem opsCost,
      runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost) ∧
      collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost) := by
  unfold ValidMatmul4x4 scoreMatmul at hv
  cases hsim : simulate p (symbolicInputs 4) with
  | none => simp [hsim] at hv
  | some res =>
    rcases res with ⟨actual, cost⟩
    simp only [hsim] at hv
    by_cases heq : (actual == expectedMatmulOutputs 4) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at hv
      have hact : actual = expectedMatmulOutputs 4 := eq_of_beq heq
      subst hact hv
      unfold simulate at hsim
      have hsym_len : (symbolicInputs 4).length = 32 := by simp [symbolicInputs]
      by_cases hlen_ne : (p.inputs.length != (symbolicInputs 4).length) = true
      · simp [hlen_ne] at hsim
      · simp only [hlen_ne, Bool.false_eq_true, ↓reduceIte] at hsim
        have hlen : p.inputs.length = 32 := by
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hlen_ne
          omega
        by_cases hall : (!(p.inputs.all (· ≥ 1))) = true
        · simp [hall] at hsim
        · simp only [hall, Bool.false_eq_true, ↓reduceIte] at hsim
          have hall' : p.inputs.all (· ≥ 1) = true := by
            cases h : p.inputs.all (· ≥ 1) <;> simp_all
          have hpos : ∀ a ∈ p.inputs, a ≥ 1 := by
            intro a ha
            rw [List.all_eq_true] at hall'
            exact of_decide_eq_true (hall' a ha)
          by_cases hdist : (!(allDistinct p.inputs)) = true
          · simp [hdist] at hsim
          · simp only [hdist, Bool.false_eq_true, ↓reduceIte] at hsim
            have hdist' : allDistinct p.inputs = true := by
              cases h : allDistinct p.inputs <;> simp_all
            cases hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops with
            | none => simp [hrun] at hsim
            | some fmc =>
              rcases fmc with ⟨finalMem, opsCost⟩
              simp only [hrun] at hsim
              exact ⟨hlen, hpos, noDup_of_allDistinct hdist', finalMem, opsCost, rfl, hsim⟩
    · simp [heq] at hv

end Matmul4x4.Proofs.TierDecomp