import Matmul4x4.Locked.Spec
import Matmul4x4.Proofs.Pigeonhole

section
/-
  Exact Abel Tier Decomposition of `Spec.Program.cost` and `ValidMatmul4x4` unpacking:
  1. Monotonicity / square-threshold lower bounds on `Spec.ceilSqrtAux` & `Spec.addrCost`.
  2. `cost_ge_tier_sum`: `p.cost ≥ ∑_{S ∈ {0,1,4,9,16,25}} (opsReadsAbove S p + exitReadsAbove S p)`.
  3. Structural unpacking of `ValidMatmul4x4 p`.
-/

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
end

section
/-
  F_2 Exterior / Multilinear Algebra on `Spec.Poly` (`LinVec` & `QuadForm`):
  1. Exact homomorphism from `Spec.Poly` (`polyAdd`, `polySub`, `polyMulChecked`) to `(LinVec, QuadForm)`
     without needing canonical-order assumptions on `Poly`.
  2. Exact structure of `expectedMatmulOutputs 4`: 16 linearly independent outputs (`NoDup p.outputs`),
     every non-zero output combination has `imDim ≥ 8` (`¬ ImDimLe ω 7`).
  3. F_{16} companion-field Plotkin rank bound: spanning all 16 outputs with wedges `u_t ∧ v_t`
     forces `wedges.length ≥ 30`.
-/

namespace Matmul4x4.Proofs.Algebra

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp

abbrev LinVec := Fin 32 → Bool
abbrev QuadForm := Fin 32 → Fin 32 → Bool

def vZero : LinVec := fun _ => false
def vAdd (u v : LinVec) : LinVec := fun i => bxor (u i) (v i)
def vScale (b : Bool) (u : LinVec) : LinVec := fun i => b && u i
def unitVec (u : Fin 32) : LinVec := fun i => i == u

def linXorMod : XorMod LinVec where
  zero := vZero
  add := vAdd
  add_zero x := by funext i; exact bxor_false (x i)
  zero_add x := by funext i; exact false_bxor (x i)
  add_comm x y := by funext i; exact bxor_comm (x i) (y i)
  add_assoc x y z := by funext i; exact bxor_assoc (x i) (y i) (z i)
  add_self x := by funext i; exact bxor_self (x i)

def qZero : QuadForm := fun _ _ => false
def qAdd (q1 q2 : QuadForm) : QuadForm := fun a b => bxor (q1 a b) (q2 a b)
def qScale (s : Bool) (q : QuadForm) : QuadForm := fun a b => s && q a b

def quadXorMod : XorMod QuadForm where
  zero := qZero
  add := qAdd
  add_zero x := by funext a b; exact bxor_false (x a b)
  zero_add x := by funext a b; exact false_bxor (x a b)
  add_comm x y := by funext a b; exact bxor_comm (x a b) (y a b)
  add_assoc x y z := by funext a b; exact bxor_assoc (x a b) (y a b) (z a b)
  add_self x := by funext a b; exact bxor_self (x a b)

def wedge (u v : LinVec) : QuadForm :=
  fun a b => bxor (u a && v b) (u b && v a)

def iota (q : QuadForm) (r : Fin 32) : LinVec :=
  fun c => q r c

theorem wedge_self (u : LinVec) : wedge u u = qZero := by
  funext a b; unfold wedge qZero
  rw [Bool.and_comm (u a) (u b), bxor_self]

theorem iota_wedge (u v : LinVec) (r : Fin 32) :
    iota (wedge u v) r = vAdd (vScale (u r) v) (vScale (v r) u) := by
  funext c; unfold iota wedge vAdd vScale; rw [Bool.and_comm (u c) (v r)]

theorem inSpan_vScale (gs : List LinVec) (b : Bool) {u : LinVec}
    (hu : InSpan linXorMod gs u) : InSpan linXorMod gs (vScale b u) := by
  cases b
  · have hz : vScale false u = vZero := by funext i; rfl
    rw [hz]; exact inSpan_zero linXorMod gs
  · have h1 : vScale true u = u := by funext i; simp [vScale]
    rw [h1]; exact hu

/-- `ImDimLe q d` means all 32 contractions `iota q r` lie in the F_2-span of `≤ d` vectors. -/
def ImDimLe (q : QuadForm) (d : Nat) : Prop :=
  ∃ gs : List LinVec, gs.length ≤ d ∧ ∀ r : Fin 32, InSpan linXorMod gs (iota q r)

theorem imDimLe_zero : ImDimLe qZero 0 :=
  ⟨[], Nat.le_refl 0, fun _ => inSpan_zero linXorMod []⟩

theorem imDimLe_mono {q : QuadForm} {d1 d2 : Nat} (h : d1 ≤ d2) (hq : ImDimLe q d1) :
    ImDimLe q d2 := by
  obtain ⟨gs, hlen, hsp⟩ := hq
  exact ⟨gs, Nat.le_trans hlen h, hsp⟩

theorem imDimLe_wedge (u v : LinVec) : ImDimLe (wedge u v) 2 := by
  refine ⟨[u, v], Nat.le_refl 2, ?_⟩
  intro r
  rw [iota_wedge]
  apply inSpan_add linXorMod [u, v]
  · exact inSpan_vScale [u, v] (u r) (inSpan_mem linXorMod [u, v] (List.Mem.tail _ (List.Mem.head _)))
  · exact inSpan_vScale [u, v] (v r) (inSpan_mem linXorMod [u, v] (List.Mem.head _))

theorem imDimLe_add {q1 q2 : QuadForm} {d1 d2 : Nat}
    (h1 : ImDimLe q1 d1) (h2 : ImDimLe q2 d2) :
    ImDimLe (qAdd q1 q2) (d1 + d2) := by
  obtain ⟨gs1, hl1, hs1⟩ := h1
  obtain ⟨gs2, hl2, hs2⟩ := h2
  refine ⟨gs1 ++ gs2, by simp only [List.length_append]; omega, ?_⟩
  intro r
  have hiota : iota (qAdd q1 q2) r = vAdd (iota q1 r) (iota q2 r) := rfl
  rw [hiota]
  apply inSpan_add linXorMod (gs1 ++ gs2)
  · exact inSpan_mono linXorMod gs1
      (fun g hg => inSpan_mem linXorMod (gs1 ++ gs2) (List.mem_append_left gs2 hg)) (hs1 r)
  · exact inSpan_mono linXorMod gs2
      (fun g hg => inSpan_mem linXorMod (gs1 ++ gs2) (List.mem_append_right gs1 hg)) (hs2 r)

/-! ### Part 2: Parity Homomorphism on `Spec.Poly` -/

private theorem list1_beq (a b : Nat) : ([a] == [b]) = (a == b) := by
  by_cases h : a = b
  · subst h; rw [beq_true_of_eq' rfl, beq_true_of_eq' rfl]
  · have hne : ([a] : List Nat) ≠ [b] := by intro he; injection he with h'; exact h h'
    rw [beq_false_of_ne' hne, beq_false_of_ne' h]

private theorem list2_beq (a b c d : Nat) : ([a, b] == [c, d]) = (a == c && b == d) := by
  by_cases h1 : a = c <;> by_cases h2 : b = d
  · subst h1 h2
    rw [beq_true_of_eq' rfl, beq_true_of_eq' rfl, beq_true_of_eq' rfl]; rfl
  · have hne : ([a, b] : List Nat) ≠ [c, d] := by
      intro he; injection he with _ htl; injection htl with h2'; exact h2 h2'
    rw [beq_false_of_ne' hne, beq_false_of_ne' h2, Bool.and_false]
  · have hne : ([a, b] : List Nat) ≠ [c, d] := by
      intro he; injection he with h1' _; exact h1 h1'
    rw [beq_false_of_ne' hne, beq_false_of_ne' h1, Bool.false_and]
  · have hne : ([a, b] : List Nat) ≠ [c, d] := by
      intro he; injection he with h1' _; exact h1 h1'
    rw [beq_false_of_ne' hne, beq_false_of_ne' h1, Bool.false_and]

def intOdd (c : Int) : Bool := decide (c % 2 ≠ 0)

theorem intOdd_zero : intOdd 0 = false := by decide

private theorem intOdd_one : intOdd 1 = true := by decide

theorem intOdd_add (a b : Int) : intOdd (a + b) = bxor (intOdd a) (intOdd b) := by
  unfold intOdd
  have hra : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hrb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases hra with ha | ha <;> rcases hrb with hb | hb
  · have hs : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hs, bxor]
  · have hs : (a + b) % 2 = 1 := by omega
    simp [ha, hb, hs, bxor]
  · have hs : (a + b) % 2 = 1 := by omega
    simp [ha, hb, hs, bxor]
  · have hs : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hs, bxor]

theorem intOdd_neg (a : Int) : intOdd (-1 * a) = intOdd a := by
  unfold intOdd
  by_cases ha : a % 2 = 0 <;> simp <;> omega

theorem intOdd_one_mul (a : Int) : intOdd (1 * a) = intOdd a := by
  simp [Int.one_mul]

theorem intOdd_mul (a b : Int) : intOdd (a * b) = (intOdd a && intOdd b) := by
  unfold intOdd
  have hrem_a : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hrem_b : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases hrem_a with ha | ha <;> rcases hrem_b with hb | hb
  · have hx : a = 2 * (a / 2) := by omega
    have hm : (a * b) % 2 = 0 := by
      conv => lhs; rw [hx, Int.mul_assoc]
      omega
    simp [ha, hb, hm]
  · have hx : a = 2 * (a / 2) := by omega
    have hm : (a * b) % 2 = 0 := by
      conv => lhs; rw [hx, Int.mul_assoc]
      omega
    simp [ha, hb, hm]
  · have hy : b = 2 * (b / 2) := by omega
    have hm : (a * b) % 2 = 0 := by
      conv => lhs; rw [hy, Int.mul_comm a (2 * (b / 2)), Int.mul_assoc]
      omega
    simp [ha, hb, hm]
  · have hx : a = 2 * (a / 2) + 1 := by omega
    have hm : (a * b) % 2 = 1 := by
      conv => lhs; rw [hx, Int.add_mul, Int.one_mul, Int.mul_assoc]
      omega
    simp [ha, hb, hm]

def coeffMod2 (target : Monom) : Poly → Bool
  | [] => false
  | (m, c) :: rest => bxor (m == target && intOdd c) (coeffMod2 target rest)

@[simp] theorem coeffMod2_nil (target : Monom) : coeffMod2 target [] = false := rfl
@[simp] theorem coeffMod2_cons (target m : Monom) (c : Int) (rest : Poly) :
    coeffMod2 target ((m, c) :: rest) = bxor (m == target && intOdd c) (coeffMod2 target rest) := rfl

theorem coeffMod2_polyInsert (target m : Monom) (c : Int) (p : Poly) :
    coeffMod2 target (polyInsert m c p) = bxor (m == target && intOdd c) (coeffMod2 target p) := by
  induction p with
  | nil =>
    simp only [polyInsert, coeffMod2_nil]
    by_cases hc : (c == 0) = true
    · rw [if_pos hc]
      have hcz : c = 0 := eq_of_beq hc
      subst hcz
      simp [intOdd_zero, false_bxor]
    · rw [if_neg hc]
      simp [bxor_false]
  | cons mc rest ih =>
    rcases mc with ⟨m', c'⟩
    simp only [polyInsert]
    by_cases heq : (m == m') = true
    · rw [if_pos heq]
      have hmm : m = m' := eq_of_beq heq
      subst hmm
      by_cases hcz : (c' + c == 0) = true
      · rw [if_pos hcz]
        have hsum0 : c' + c = 0 := eq_of_beq hcz
        have hodd_eq : intOdd c' = intOdd c := by
          have := intOdd_add c' c
          rw [hsum0, intOdd_zero] at this
          cases h1 : intOdd c' <;> cases h2 : intOdd c
          · rfl
          · rw [h1, h2] at this; cases this
          · rw [h1, h2] at this; cases this
          · rfl
        simp only [coeffMod2_cons, hodd_eq]
        rw [← bxor_assoc, bxor_self, false_bxor]
      · rw [if_neg hcz]
        simp only [coeffMod2_cons, intOdd_add]
        rw [and_bxor_distrib_left, ← bxor_assoc, bxor_comm (m == target && intOdd c') _, bxor_assoc]
    · rw [if_neg heq]
      by_cases hlt : monomLt m m' = true
      · rw [if_pos hlt]
        by_cases hc0 : (c == 0) = true
        · rw [if_pos hc0]
          have hcz : c = 0 := eq_of_beq hc0
          subst hcz
          simp [intOdd_zero, false_bxor]
        · rw [if_neg hc0]
          simp
      · rw [if_neg hlt]
        simp only [coeffMod2_cons, ih, bxor_left_comm]

theorem coeffMod2_polyAddSign (target : Monom) (p q : Poly) (sign : Int)
    (hsign : ∀ c, intOdd (sign * c) = intOdd c) :
    coeffMod2 target (polyAddSign p q sign) = bxor (coeffMod2 target p) (coeffMod2 target q) := by
  unfold polyAddSign
  induction q generalizing p with
  | nil => simp [bxor_false]
  | cons mc rest ih =>
    rcases mc with ⟨m, c⟩
    simp only [List.foldl_cons, coeffMod2_cons]
    rw [ih (polyInsert m (sign * c) p), coeffMod2_polyInsert, hsign]
    rw [bxor_comm (m == target && intOdd c) (coeffMod2 target p), bxor_assoc]

def lOfPoly (p : Poly) : LinVec := fun u => coeffMod2 [u.val] p

def qOfPoly (p : Poly) : QuadForm :=
  fun a b =>
    if a.val < b.val then coeffMod2 [a.val, b.val] p
    else if b.val < a.val then coeffMod2 [b.val, a.val] p
    else false

theorem lOfPoly_polyAdd (p q : Poly) : lOfPoly (polyAdd p q) = vAdd (lOfPoly p) (lOfPoly q) := by
  funext u; exact coeffMod2_polyAddSign [u.val] p q 1 intOdd_one_mul

theorem lOfPoly_polySub (p q : Poly) : lOfPoly (polySub p q) = vAdd (lOfPoly p) (lOfPoly q) := by
  funext u; exact coeffMod2_polyAddSign [u.val] p q (-1) intOdd_neg

theorem qOfPoly_polyAdd (p q : Poly) : qOfPoly (polyAdd p q) = qAdd (qOfPoly p) (qOfPoly q) := by
  funext a b; dsimp only [qOfPoly, qAdd]
  by_cases hab : a.val < b.val
  · rw [if_pos hab, if_pos hab, if_pos hab]
    exact coeffMod2_polyAddSign [a.val, b.val] p q 1 intOdd_one_mul
  · rw [if_neg hab, if_neg hab, if_neg hab]
    by_cases hba : b.val < a.val
    · rw [if_pos hba, if_pos hba, if_pos hba]
      exact coeffMod2_polyAddSign [b.val, a.val] p q 1 intOdd_one_mul
    · rw [if_neg hba, if_neg hba, if_neg hba]; rfl

theorem qOfPoly_polySub (p q : Poly) : qOfPoly (polySub p q) = qAdd (qOfPoly p) (qOfPoly q) := by
  funext a b; dsimp only [qOfPoly, qAdd]
  by_cases hab : a.val < b.val
  · rw [if_pos hab, if_pos hab, if_pos hab]
    exact coeffMod2_polyAddSign [a.val, b.val] p q (-1) intOdd_neg
  · rw [if_neg hab, if_neg hab, if_neg hab]
    by_cases hba : b.val < a.val
    · rw [if_pos hba, if_pos hba, if_pos hba]
      exact coeffMod2_polyAddSign [b.val, a.val] p q (-1) intOdd_neg
    · rw [if_neg hba, if_neg hba, if_neg hba]; rfl

/-! ### Part 3: Degree Invariant & `polyMulChecked` Exact Wedge Identity -/

def ValidDeg (p : Poly) : Prop :=
  ∀ mc ∈ p, 1 ≤ mc.1.length ∧ mc.1.length ≤ 2

theorem validDeg_polyInsert {m : Monom} {c : Int} {p : Poly}
    (hm : 1 ≤ m.length ∧ m.length ≤ 2) (hp : ValidDeg p) :
    ValidDeg (polyInsert m c p) := by
  induction p with
  | nil =>
    simp only [polyInsert]
    by_cases hc : (c == 0) = true
    · rw [if_pos hc]; intro _ h; cases h
    · rw [if_neg hc]; intro x hx; simp at hx; subst hx; exact hm
  | cons mc rest ih =>
    rcases mc with ⟨m', c'⟩
    have hm' := hp (m', c') (List.Mem.head _)
    have hrest : ValidDeg rest := fun x hx => hp x (List.Mem.tail _ hx)
    simp only [polyInsert]
    by_cases heq : (m == m') = true
    · rw [if_pos heq]
      by_cases hcz : (c' + c == 0) = true
      · rw [if_pos hcz]; exact hrest
      · rw [if_neg hcz]
        intro x hx
        cases hx with
        | head => exact hm'
        | tail _ hr => exact hrest x hr
    · rw [if_neg heq]
      by_cases hlt : monomLt m m' = true
      · rw [if_pos hlt]
        by_cases hc0 : (c == 0) = true
        · rw [if_pos hc0]; exact hp
        · rw [if_neg hc0]
          intro x hx
          cases hx with
          | head => exact hm
          | tail _ hr => exact hp x hr
      · rw [if_neg hlt]
        intro x hx
        cases hx with
        | head => exact hm'
        | tail _ hr => exact ih hrest x hr

theorem validDeg_polyAddSign {p q : Poly} (sign : Int) (hp : ValidDeg p) (hq : ValidDeg q) :
    ValidDeg (polyAddSign p q sign) := by
  unfold polyAddSign
  induction q generalizing p with
  | nil => exact hp
  | cons mc rest ih =>
    rcases mc with ⟨m, c⟩
    exact ih (validDeg_polyInsert (hq (m, c) (List.Mem.head _)) hp)
             (fun x hx => hq x (List.Mem.tail _ hx))

theorem foldl_max_ge_init (p : Poly) : ∀ (d : Nat),
    p.foldl (fun acc (mc : Monom × Int) => Nat.max acc mc.1.length) d ≥ d := by
  induction p with
  | nil => intro d; exact Nat.le_refl d
  | cons mc rest ih =>
    intro d
    simp only [List.foldl_cons]
    have ihr := ih (Nat.max d mc.1.length)
    have hle : d ≤ Nat.max d mc.1.length := Nat.le_max_left d mc.1.length
    omega

theorem maxDeg_ge_mem {p : Poly} {mc : Monom × Int} (h : mc ∈ p) :
    maxDeg p ≥ mc.1.length := by
  unfold maxDeg
  suffices ∀ (xs : Poly) (d : Nat), mc ∈ xs →
      xs.foldl (fun acc (x : Monom × Int) => Nat.max acc x.1.length) d ≥ mc.1.length by
    exact this p 0 h
  intro xs d hmem
  induction xs generalizing d with
  | nil => cases hmem
  | cons hd rest ih =>
    simp only [List.foldl_cons]
    cases hmem with
    | head =>
      have hge := foldl_max_ge_init rest (Nat.max d mc.1.length)
      have hle : mc.1.length ≤ Nat.max d mc.1.length := Nat.le_max_right d mc.1.length
      omega
    | tail _ hr => exact ih _ hr

theorem coeffMod2_eq_false_of_len_ne (target : Monom) (p : Poly)
    (h : ∀ mc ∈ p, mc.1.length ≠ target.length) :
    coeffMod2 target p = false := by
  induction p with
  | nil => rfl
  | cons mc rest ih =>
    rcases mc with ⟨m, c⟩
    simp only [coeffMod2_cons]
    have hne : m.length ≠ target.length := h (m, c) (List.Mem.head _)
    have hbeq : (m == target) = false :=
      beq_false_of_ne' (fun heq => hne (congrArg List.length heq))
    rw [hbeq, Bool.false_and, false_bxor]
    exact ih (fun x hx => h x (List.Mem.tail _ hx))

theorem qOfPoly_eq_zero_of_maxDeg_le_one {p : Poly} (hdeg : maxDeg p ≤ 1) :
    qOfPoly p = qZero := by
  funext a b; unfold qOfPoly qZero
  have hlen : ∀ x y : Nat, coeffMod2 [x, y] p = false := by
    intro x y
    apply coeffMod2_eq_false_of_len_ne [x, y] p
    intro mc hmc
    have := maxDeg_ge_mem hmc
    simp only [List.length_cons, List.length_nil]
    omega
  by_cases hab : a.val < b.val
  · rw [if_pos hab]; exact hlen a.val b.val
  · rw [if_neg hab]
    by_cases hba : b.val < a.val
    · rw [if_pos hba]; exact hlen b.val a.val
    · rw [if_neg hba]

theorem monomMul_singletons (u v : Nat) :
    monomMul [u] [v] = if u ≤ v then [u, v] else [v, u] := by
  simp [monomMul, insertSorted]

theorem inner_mul_foldl (target : Monom) (m1 : Monom) (c1 : Int) (q : Poly) (acc : Poly) :
    coeffMod2 target (q.foldl (fun acc2 (mc2 : Monom × Int) =>
      polyInsert (monomMul m1 mc2.1) (c1 * mc2.2) acc2) acc) =
    bxor (coeffMod2 target acc)
         (q.foldr (fun mc2 b => bxor (monomMul m1 mc2.1 == target && (intOdd c1 && intOdd mc2.2)) b) false) := by
  induction q generalizing acc with
  | nil => simp [bxor_false]
  | cons mc2 rest ih =>
    rcases mc2 with ⟨m2, c2⟩
    simp only [List.foldl_cons, List.foldr_cons]
    rw [ih, coeffMod2_polyInsert, intOdd_mul]
    rw [bxor_comm (monomMul m1 m2 == target && (intOdd c1 && intOdd c2)) (coeffMod2 target acc),
        bxor_assoc]

theorem inner_mul_pair {x y u1 : Nat} (hxy : x < y) (c1 : Int) (q : Poly)
    (hq : ∀ mc2 ∈ q, mc2.1.length = 1) :
    q.foldr (fun mc2 b => bxor (monomMul [u1] mc2.1 == [x, y] && (intOdd c1 && intOdd mc2.2)) b) false =
    bxor ((u1 == x && intOdd c1) && coeffMod2 [y] q)
         ((u1 == y && intOdd c1) && coeffMod2 [x] q) := by
  induction q with
  | nil => simp [bxor_self]
  | cons mc2 rest ih =>
    rcases mc2 with ⟨m2, c2⟩
    have hl2 : m2.length = 1 := hq (m2, c2) (List.Mem.head _)
    obtain ⟨u2, rfl⟩ : ∃ u2, m2 = [u2] := by
      cases m2 with
      | nil => simp at hl2
      | cons u2 tl =>
        cases tl with
        | nil => exact ⟨u2, rfl⟩
        | cons _ _ => simp at hl2
    have ihr := ih (fun mc hmc => hq mc (List.Mem.tail _ hmc))
    simp only [List.foldr_cons, coeffMod2_cons, ihr, monomMul_singletons]
    rw [list1_beq u2 y, list1_beq u2 x]
    have hcond : ((if u1 ≤ u2 then [u1, u2] else [u2, u1]) == [x, y]) =
        bxor (u1 == x && u2 == y) (u1 == y && u2 == x) := by
      by_cases hle : u1 ≤ u2
      · rw [if_pos hle, list2_beq]
        have h2f : (u1 == y && u2 == x) = false := by
          cases h1 : (u1 == y)
          · rfl
          · cases h2 : (u2 == x)
            · rfl
            · have e1 := eq_of_beq h1; have e2 := eq_of_beq h2; omega
        rw [h2f, bxor_false]
      · rw [if_neg hle, list2_beq]
        have h1f : (u1 == x && u2 == y) = false := by
          cases h1 : (u1 == x)
          · rfl
          · cases h2 : (u2 == y)
            · rfl
            · have e1 := eq_of_beq h1; have e2 := eq_of_beq h2; omega
        rw [h1f, false_bxor, Bool.and_comm]
    rw [hcond]
    cases (u1 == x) <;> cases (u1 == y) <;> cases (u2 == x) <;> cases (u2 == y) <;>
      cases (intOdd c1) <;> cases (intOdd c2) <;>
      cases (coeffMod2 [y] rest) <;> cases (coeffMod2 [x] rest) <;> rfl

theorem outer_mul_foldl (p q : Poly)
    (hp1 : ∀ mc1 ∈ p, mc1.1.length = 1) (hq1 : ∀ mc2 ∈ q, mc2.1.length = 1) :
    ValidDeg (p.foldl (fun acc (mc1 : Monom × Int) =>
      q.foldl (fun acc2 (mc2 : Monom × Int) =>
        polyInsert (monomMul mc1.1 mc2.1) (mc1.2 * mc2.2) acc2) acc) []) ∧
    (∀ u : Nat, coeffMod2 [u] (p.foldl (fun acc (mc1 : Monom × Int) =>
      q.foldl (fun acc2 (mc2 : Monom × Int) =>
        polyInsert (monomMul mc1.1 mc2.1) (mc1.2 * mc2.2) acc2) acc) []) = false) ∧
    (∀ x y : Nat, x < y →
      coeffMod2 [x, y] (p.foldl (fun acc (mc1 : Monom × Int) =>
        q.foldl (fun acc2 (mc2 : Monom × Int) =>
          polyInsert (monomMul mc1.1 mc2.1) (mc1.2 * mc2.2) acc2) acc) []) =
      bxor (coeffMod2 [x] p && coeffMod2 [y] q) (coeffMod2 [y] p && coeffMod2 [x] q)) := by
  let stepFn := fun (acc : Poly) (mc1 : Monom × Int) =>
    q.foldl (fun acc2 (mc2 : Monom × Int) =>
      polyInsert (monomMul mc1.1 mc2.1) (mc1.2 * mc2.2) acc2) acc
  have hpi : ∀ (m : Monom) (c : Int) (ls : Poly),
      m.length = 2 → (∀ z ∈ ls, z.1.length = 2) → ∀ z ∈ polyInsert m c ls, z.1.length = 2 := by
    intro m c ls hm2 hls
    induction ls with
    | nil =>
      simp only [polyInsert]
      by_cases hc0 : (c == 0) = true
      · rw [if_pos hc0]; intro _ h; cases h
      · rw [if_neg hc0]; intro z hz; simp at hz; subst hz; exact hm2
    | cons hd tl ihtl =>
      rcases hd with ⟨m', c'⟩
      have hm'2 := hls (m', c') (List.Mem.head _)
      have htl2 := fun z hz => hls z (List.Mem.tail _ hz)
      simp only [polyInsert]
      by_cases heq : (m == m') = true
      · rw [if_pos heq]
        by_cases hcz : (c' + c == 0) = true
        · rw [if_pos hcz]; exact htl2
        · rw [if_neg hcz]
          intro z hz; cases hz with | head => exact hm'2 | tail _ h => exact htl2 z h
      · rw [if_neg heq]
        by_cases hlt : monomLt m m' = true
        · rw [if_pos hlt]
          by_cases hc0 : (c == 0) = true
          · rw [if_pos hc0]; exact hls
          · rw [if_neg hc0]
            intro z hz; cases z with | mk _ _ => cases hz with | head => exact hm2 | tail _ h => exact hls _ h
        · rw [if_neg hlt]
          intro z hz; cases hz with | head => exact hm'2 | tail _ h => exact ihtl htl2 z h
  have hall2 : ∀ (xs : Poly) (acc : Poly),
      (∀ mc1 ∈ xs, mc1.1.length = 1) →
      (∀ mc ∈ acc, mc.1.length = 2) →
      ∀ mc ∈ xs.foldl stepFn acc, mc.1.length = 2 := by
    intro xs acc hxs hacc
    induction xs generalizing acc with
    | nil => exact hacc
    | cons mc1 rest ih =>
      apply ih _ (fun m hm => hxs m (List.Mem.tail _ hm))
      have hl1 : mc1.1.length = 1 := hxs mc1 (List.Mem.head _)
      obtain ⟨u1, hu1⟩ : ∃ u1, mc1.1 = [u1] := by
        cases hm : mc1.1 with
        | nil => rw [hm] at hl1; simp at hl1
        | cons u1 tl => cases tl with | nil => exact ⟨u1, rfl⟩ | cons _ _ => rw [hm] at hl1; simp at hl1
      dsimp [stepFn]
      rw [hu1]
      suffices ∀ (qs : Poly) (a2 : Poly),
          (∀ mc2 ∈ qs, mc2.1.length = 1) →
          (∀ mc ∈ a2, mc.1.length = 2) →
          ∀ mc ∈ qs.foldl (fun acc2 (mc2 : Monom × Int) =>
            polyInsert (monomMul [u1] mc2.1) (mc1.2 * mc2.2) acc2) a2, mc.1.length = 2 by
        exact this q acc hq1 hacc
      intro qs a2 hqs ha2
      induction qs generalizing a2 with
      | nil => exact ha2
      | cons mc2 qrest ihq =>
        apply ihq _ (fun m hm => hqs m (List.Mem.tail _ hm))
        have hl2 : mc2.1.length = 1 := hqs mc2 (List.Mem.head _)
        obtain ⟨u2, hu2⟩ : ∃ u2, mc2.1 = [u2] := by
          cases hm : mc2.1 with
          | nil => rw [hm] at hl2; simp at hl2
          | cons u2 tl => cases tl with | nil => exact ⟨u2, rfl⟩ | cons _ _ => rw [hm] at hl2; simp at hl2
        have hlen2 : (if u1 ≤ u2 then [u1, u2] else [u2, u1]).length = 2 := by
          by_cases hle : u1 ≤ u2
          · rw [if_pos hle]; rfl
          · rw [if_neg hle]; rfl
        intro mc hmc
        dsimp only [] at hmc
        rw [hu2, monomMul_singletons] at hmc
        exact hpi _ _ a2 hlen2 ha2 mc hmc
  have h2 := hall2 p [] hp1 (fun _ h => by cases h)
  refine ⟨fun mc hmc => ⟨by have := h2 mc hmc; omega, by have := h2 mc hmc; omega⟩, ?_, ?_⟩
  · intro u
    apply coeffMod2_eq_false_of_len_ne [u]
    intro mc hmc
    have := h2 mc hmc
    simp [this]
  · intro x y hxy
    suffices ∀ (xs : Poly) (acc : Poly),
        (∀ mc1 ∈ xs, mc1.1.length = 1) →
        coeffMod2 [x, y] (xs.foldl stepFn acc) =
        bxor (coeffMod2 [x, y] acc)
             (bxor (coeffMod2 [x] xs && coeffMod2 [y] q)
                   (coeffMod2 [y] xs && coeffMod2 [x] q)) by
      have hmain := this p [] hp1
      simpa [coeffMod2_nil, false_bxor] using hmain
    intro xs acc hxs
    induction xs generalizing acc with
    | nil => simp [bxor_false]
    | cons mc1 rest ih =>
      rcases mc1 with ⟨m1, c1⟩
      have hl1 : m1.length = 1 := hxs (m1, c1) (List.Mem.head _)
      obtain ⟨u1, rfl⟩ : ∃ u1, m1 = [u1] := by
        cases m1 with
        | nil => simp at hl1
        | cons u1 tl => cases tl with | nil => exact ⟨u1, rfl⟩ | cons _ _ => simp at hl1
      simp only [List.foldl_cons, coeffMod2_cons]
      rw [list1_beq u1 x, list1_beq u1 y]
      rw [ih _ (fun m hm => hxs m (List.Mem.tail _ hm))]
      dsimp [stepFn]
      rw [inner_mul_foldl, inner_mul_pair hxy c1 q hq1]
      cases (coeffMod2 [x, y] acc) <;>
        cases (u1 == x && intOdd c1) <;> cases (u1 == y && intOdd c1) <;>
        cases (coeffMod2 [x] rest) <;> cases (coeffMod2 [y] rest) <;>
        cases (coeffMod2 [x] q) <;> cases (coeffMod2 [y] q) <;> rfl

theorem polyMulChecked_props {v1 v2 prod : Poly}
    (hd1 : ValidDeg v1) (hd2 : ValidDeg v2)
    (hmul : polyMulChecked v1 v2 = some prod) :
    ValidDeg prod ∧
    lOfPoly prod = vZero ∧
    qOfPoly prod = wedge (lOfPoly v1) (lOfPoly v2) ∧
    (qOfPoly prod ≠ qZero → qOfPoly v1 = qZero ∧ qOfPoly v2 = qZero) := by
  unfold polyMulChecked at hmul
  by_cases hemp : (v1.isEmpty || v2.isEmpty) = true
  · rw [if_pos hemp] at hmul
    injection hmul with hprod
    subst hprod
    have hz_l : lOfPoly [] = vZero := rfl
    have hz_q : qOfPoly [] = qZero := by
      funext a b; unfold qOfPoly qZero
      by_cases hab : a.val < b.val
      · rw [if_pos hab]; rfl
      · rw [if_neg hab]
        by_cases hba : b.val < a.val
        · rw [if_pos hba]; rfl
        · rw [if_neg hba]
    have hw_zero : wedge (lOfPoly v1) (lOfPoly v2) = qZero := by
      cases hv1 : v1 with
      | nil =>
        funext a b; simp [wedge, lOfPoly, qZero, bxor]
      | cons _ _ =>
        cases hv2 : v2 with
        | nil =>
          funext a b; simp [wedge, lOfPoly, qZero, bxor]
        | cons _ _ =>
          rw [hv1, hv2] at hemp; simp at hemp
    refine ⟨(fun _ h => by cases h), hz_l, (by rw [hz_q, hw_zero]), (fun hne => False.elim (hne hz_q))⟩
  · rw [if_neg hemp] at hmul
    by_cases hgt : maxDeg v1 + maxDeg v2 > 2
    · rw [if_pos hgt] at hmul; cases hmul
    · rw [if_neg hgt] at hmul
      injection hmul with hprod
      have hne1 : v1 ≠ [] := by intro h; subst h; simp at hemp
      have hne2 : v2 ≠ [] := by intro h; subst h; simp at hemp
      have hdeg1_ge : maxDeg v1 ≥ 1 := by
        cases hv1 : v1 with
        | nil => exact False.elim (hne1 hv1)
        | cons mc1 r1 =>
          subst hv1
          have h1 := (hd1 mc1 (List.Mem.head r1)).1
          have h2 := maxDeg_ge_mem (p := mc1 :: r1) (mc := mc1) (List.Mem.head r1)
          omega
      have hdeg2_ge : maxDeg v2 ≥ 1 := by
        cases hv2 : v2 with
        | nil => exact False.elim (hne2 hv2)
        | cons mc2 r2 =>
          subst hv2
          have h1 := (hd2 mc2 (List.Mem.head r2)).1
          have h2 := maxDeg_ge_mem (p := mc2 :: r2) (mc := mc2) (List.Mem.head r2)
          omega
      have hdeg1_le : maxDeg v1 ≤ 1 := by omega
      have hdeg2_le : maxDeg v2 ≤ 1 := by omega
      have hp1 : ∀ mc1 ∈ v1, mc1.1.length = 1 := by
        intro mc1 hm1
        have hlo := (hd1 mc1 hm1).1
        have hhi := maxDeg_ge_mem hm1
        omega
      have hq1 : ∀ mc2 ∈ v2, mc2.1.length = 1 := by
        intro mc2 hm2
        have hlo := (hd2 mc2 hm2).1
        have hhi := maxDeg_ge_mem hm2
        omega
      obtain ⟨hvd, hlz, hxy⟩ := outer_mul_foldl v1 v2 hp1 hq1
      subst hprod
      refine ⟨hvd, ?_, ?_, ?_⟩
      · funext u; exact hlz u.val
      · funext a b; unfold qOfPoly wedge lOfPoly
        by_cases hab : a.val < b.val
        · rw [if_pos hab]
          exact hxy a.val b.val hab
        · rw [if_neg hab]
          by_cases hba : b.val < a.val
          · rw [if_pos hba, hxy b.val a.val hba, bxor_comm]
          · rw [if_neg hba]
            have heq : a = b := Fin.ext (by omega)
            subst heq
            rw [Bool.and_comm (coeffMod2 [a.val] v1) (coeffMod2 [a.val] v2), bxor_self]
      · intro _
        exact ⟨qOfPoly_eq_zero_of_maxDeg_le_one hdeg1_le,
               qOfPoly_eq_zero_of_maxDeg_le_one hdeg2_le⟩

/-! ### Part 4: Expected 4x4 Matmul Outputs, Distinctness, `imDim ≥ 8`, and F_{16} Rank `≥ 30` -/

def cOut (i j : Fin 4) : QuadForm :=
  fun a b =>
    let r0 := (a.val == 4 * i.val + 0 && b.val == 16 + 0 + j.val) ||
              (b.val == 4 * i.val + 0 && a.val == 16 + 0 + j.val)
    let r1 := (a.val == 4 * i.val + 1 && b.val == 16 + 4 + j.val) ||
              (b.val == 4 * i.val + 1 && a.val == 16 + 4 + j.val)
    let r2 := (a.val == 4 * i.val + 2 && b.val == 16 + 8 + j.val) ||
              (b.val == 4 * i.val + 2 && a.val == 16 + 8 + j.val)
    let r3 := (a.val == 4 * i.val + 3 && b.val == 16 + 12 + j.val) ||
              (b.val == 4 * i.val + 3 && a.val == 16 + 12 + j.val)
    bxor (bxor r0 r1) (bxor r2 r3)

theorem expectedMatmulOutputs4_len : (expectedMatmulOutputs 4).length = 16 := by decide

theorem fin4_cases {P : Fin 4 → Prop}
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩)
    (h2 : P ⟨2, by omega⟩) (h3 : P ⟨3, by omega⟩) (x : Fin 4) : P x := by
  rcases x with ⟨v, hv⟩
  have hv4 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hv4 with rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private theorem expectedMatmul4_explicit_all :
    (finList 4).all (fun i' =>
      (finList 4).all (fun j' =>
        nthDef [] (expectedMatmulOutputs 4) (4 * i'.val + j'.val) ==
          polyInsert [4 * i'.val + 3, 16 + 12 + j'.val] 1
            (polyInsert [4 * i'.val + 2, 16 + 8 + j'.val] 1
              (polyInsert [4 * i'.val + 1, 16 + 4 + j'.val] 1
                (polyInsert [4 * i'.val + 0, 16 + 0 + j'.val] 1 []))))) = true := by
  decide

theorem qOfPoly_expected (i j : Fin 4) :
    qOfPoly (nthDef [] (expectedMatmulOutputs 4) (4 * i.val + j.val)) = cOut i j := by
  funext a b
  have hexp : nthDef [] (expectedMatmulOutputs 4) (4 * i.val + j.val) =
      polyInsert [4 * i.val + 3, 16 + 12 + j.val] 1
        (polyInsert [4 * i.val + 2, 16 + 8 + j.val] 1
          (polyInsert [4 * i.val + 1, 16 + 4 + j.val] 1
            (polyInsert [4 * i.val + 0, 16 + 0 + j.val] 1 []))) :=
    eq_of_beq (forall_fin_of_all _ (forall_fin_of_all _ expectedMatmul4_explicit_all i) j)
  rw [hexp]
  unfold qOfPoly cOut
  by_cases hab : a.val < b.val
  · rw [if_pos hab]
    simp only [coeffMod2_polyInsert, coeffMod2_nil, intOdd_one, Bool.and_true, bxor_false, list2_beq]
    have hba0 : (b.val == 4 * i.val + 0 && a.val == 16 + 0 + j.val) = false := by
      cases h : (b.val == 4 * i.val + 0)
      · rfl
      · cases h2 : (a.val == 16 + 0 + j.val)
        · rfl
        · have e1 := eq_of_beq h; have e2 := eq_of_beq h2; omega
    have hba1 : (b.val == 4 * i.val + 1 && a.val == 16 + 4 + j.val) = false := by
      cases h : (b.val == 4 * i.val + 1)
      · rfl
      · cases h2 : (a.val == 16 + 4 + j.val)
        · rfl
        · have e1 := eq_of_beq h; have e2 := eq_of_beq h2; omega
    have hba2 : (b.val == 4 * i.val + 2 && a.val == 16 + 8 + j.val) = false := by
      cases h : (b.val == 4 * i.val + 2)
      · rfl
      · cases h2 : (a.val == 16 + 8 + j.val)
        · rfl
        · have e1 := eq_of_beq h; have e2 := eq_of_beq h2; omega
    have hba3 : (b.val == 4 * i.val + 3 && a.val == 16 + 12 + j.val) = false := by
      cases h : (b.val == 4 * i.val + 3)
      · rfl
      · cases h2 : (a.val == 16 + 12 + j.val)
        · rfl
        · have e1 := eq_of_beq h; have e2 := eq_of_beq h2; omega
    have heq_swap : ∀ u v : Nat, (u == a.val && v == b.val) = (a.val == u && b.val == v) := by
      intro u v
      have c1 : (u == a.val) = (a.val == u) := by
        by_cases h : a.val = u
        · subst h; rfl
        · rw [beq_false_of_ne' h, beq_false_of_ne' (Ne.symm h)]
      have c2 : (v == b.val) = (b.val == v) := by
        by_cases h : b.val = v
        · subst h; rfl
        · rw [beq_false_of_ne' h, beq_false_of_ne' (Ne.symm h)]
      rw [c1, c2]
    simp only [heq_swap, hba0, hba1, hba2, hba3, Bool.or_false]
    cases (a.val == 4 * i.val + 0 && b.val == 16 + 0 + j.val) <;>
      cases (a.val == 4 * i.val + 1 && b.val == 16 + 4 + j.val) <;>
      cases (a.val == 4 * i.val + 2 && b.val == 16 + 8 + j.val) <;>
      cases (a.val == 4 * i.val + 3 && b.val == 16 + 12 + j.val) <;> rfl
  · rw [if_neg hab]
    by_cases hba : b.val < a.val
    · rw [if_pos hba]
      simp only [coeffMod2_polyInsert, coeffMod2_nil, intOdd_one, Bool.and_true, bxor_false, list2_beq]
      have hab0 : (a.val == 4 * i.val + 0 && b.val == 16 + 0 + j.val) = false := by
        cases h : (a.val == 4 * i.val + 0)
        · rfl
        · cases h2 : (b.val == 16 + 0 + j.val)
          · rfl
          · have e1 := eq_of_beq h; have e2 := eq_of_beq h2; omega
      have hab1 : (a.val == 4 * i.val + 1 && b.val == 16 + 4 + j.val) = false := by
        cases h : (a.val == 4 * i.val + 1)
        · rfl
        · cases h2 : (b.val == 16 + 4 + j.val)
          · rfl
          · have e1 := eq_of_beq h; have e2 := eq_of_beq h2; omega
      have hab2 : (a.val == 4 * i.val + 2 && b.val == 16 + 8 + j.val) = false := by
        cases h : (a.val == 4 * i.val + 2)
        · rfl
        · cases h2 : (b.val == 16 + 8 + j.val)
          · rfl
          · have e1 := eq_of_beq h; have e2 := eq_of_beq h2; omega
      have hab3 : (a.val == 4 * i.val + 3 && b.val == 16 + 12 + j.val) = false := by
        cases h : (a.val == 4 * i.val + 3)
        · rfl
        · cases h2 : (b.val == 16 + 12 + j.val)
          · rfl
          · have e1 := eq_of_beq h; have e2 := eq_of_beq h2; omega
      have heq_swap : ∀ u v : Nat, (u == b.val && v == a.val) = (b.val == u && a.val == v) := by
        intro u v
        have c1 : (u == b.val) = (b.val == u) := by
          by_cases h : b.val = u
          · subst h; rfl
          · rw [beq_false_of_ne' h, beq_false_of_ne' (Ne.symm h)]
        have c2 : (v == a.val) = (a.val == v) := by
          by_cases h : a.val = v
          · subst h; rfl
          · rw [beq_false_of_ne' h, beq_false_of_ne' (Ne.symm h)]
        rw [c1, c2]
      simp only [heq_swap, hab0, hab1, hab2, hab3, Bool.false_or]
      cases (b.val == 4 * i.val + 0 && a.val == 16 + 0 + j.val) <;>
        cases (b.val == 4 * i.val + 1 && a.val == 16 + 4 + j.val) <;>
        cases (b.val == 4 * i.val + 2 && a.val == 16 + 8 + j.val) <;>
        cases (b.val == 4 * i.val + 3 && a.val == 16 + 12 + j.val) <;> rfl
    · rw [if_neg hba]
      have heq : a.val = b.val := by omega
      have hne_pair : ∀ k : Nat, k < 4 →
          ((a.val == 4 * i.val + k && b.val == 16 + 4 * k + j.val) ||
           (b.val == 4 * i.val + k && a.val == 16 + 4 * k + j.val)) = false := by
        intro k hk
        rw [heq]
        cases h1 : (b.val == 4 * i.val + k)
        · rfl
        · cases h2 : (b.val == 16 + 4 * k + j.val)
          · rfl
          · have e1 := eq_of_beq h1; have e2 := eq_of_beq h2; omega
      have p0 := hne_pair 0 (by omega)
      have p1 := hne_pair 1 (by omega)
      have p2 := hne_pair 2 (by omega)
      have p3 := hne_pair 3 (by omega)
      simp only [Nat.mul_zero, Nat.mul_one] at p0 p1 p2 p3
      change false = bxor (bxor _ _) (bxor _ _)
      rw [p0, p1]
      have p2' : ((a.val == 4 * i.val + 2 && b.val == 16 + 8 + j.val) ||
                  (b.val == 4 * i.val + 2 && a.val == 16 + 8 + j.val)) = false := p2
      have p3' : ((a.val == 4 * i.val + 3 && b.val == 16 + 12 + j.val) ||
                  (b.val == 4 * i.val + 3 && a.val == 16 + 12 + j.val)) = false := p3
      rw [p2', p3']; rfl

def cOutIdx (idx : Fin 16) : QuadForm :=
  cOut ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩

def cOutList : List QuadForm :=
  (finList 16).map cOutIdx

theorem cOutList_len : cOutList.length = 16 := by
  simp [cOutList, length_finList]

def evalCOutPivot (j : Nat) (q : QuadForm) : Bool :=
  if h : j < 16 then
    q ⟨4 * (j / 4), by omega⟩ ⟨16 + (j % 4), by omega⟩
  else false

theorem evalCOutPivot_zero (j : Nat) : evalCOutPivot j qZero = false := by
  unfold evalCOutPivot
  by_cases h : j < 16
  · rw [dif_pos h]; rfl
  · rw [dif_neg h]

theorem evalCOutPivot_add (j : Nat) (q1 q2 : QuadForm) :
    evalCOutPivot j (qAdd q1 q2) = bxor (evalCOutPivot j q1) (evalCOutPivot j q2) := by
  unfold evalCOutPivot
  by_cases h : j < 16
  · rw [dif_pos h, dif_pos h, dif_pos h]; rfl
  · rw [dif_neg h, dif_neg h, dif_neg h]; rfl

private theorem evalCOutPivot_all :
    (finList 16).all (fun a' =>
      (finList 16).all (fun b' =>
        evalCOutPivot b'.val (cOutIdx a') == (a'.val == b'.val))) = true := by
  decide

theorem evalCOutPivot_cOutList (i j : Nat) (hi : i < 16) (hj : j < 16) :
    evalCOutPivot j (nthDef qZero cOutList i) = (i == j) := by
  let a : Fin 16 := ⟨i, hi⟩
  let b : Fin 16 := ⟨j, hj⟩
  have hnth : nthDef qZero cOutList a.val = cOutIdx a :=
    nthDef_finList_map qZero cOutIdx a
  change evalCOutPivot b.val (nthDef qZero cOutList a.val) = (a.val == b.val)
  rw [hnth]
  exact eq_of_beq (forall_fin_of_all _ (forall_fin_of_all _ evalCOutPivot_all a) b)

theorem cOutIdx_ne {a b : Fin 16} (h : a ≠ b) : cOutIdx a ≠ cOutIdx b := by
  intro heq
  have hp1 := evalCOutPivot_cOutList a.val b.val a.isLt b.isLt
  have hp2 := evalCOutPivot_cOutList b.val b.val b.isLt b.isLt
  unfold cOutList at hp1 hp2
  rw [nthDef_finList_map qZero cOutIdx a] at hp1
  rw [nthDef_finList_map qZero cOutIdx b] at hp2
  rw [heq, hp2, beq_true_of_eq' rfl] at hp1
  exact h (Fin.ext (eq_of_beq hp1.symm))

theorem noDup_outputs_of_valid {p : Program} {finalMem : Mem} {opsCost : Nat}
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    p.outputs.length = 16 ∧ (∀ a ∈ p.outputs, a ≥ 1) ∧ NoDup p.outputs := by
  obtain ⟨hlen, hpos, hnth⟩ := collectOutputs_props p.outputs hcol
  rw [expectedMatmulOutputs4_len] at hlen
  refine ⟨hlen, hpos, noDup_of_nthDef_inj 0 p.outputs ?_⟩
  intro i j hi hj heq
  have hm1 := hnth i hi
  have hm2 := hnth j hj
  rw [heq] at hm1
  rw [hm1] at hm2
  injection hm2 with hpoly
  rw [hlen] at hi hj
  let fi : Fin 16 := ⟨i, hi⟩
  let fj : Fin 16 := ⟨j, hj⟩
  have hq1 : qOfPoly (nthDef [] (expectedMatmulOutputs 4) i) = cOutIdx fi := by
    have : i = 4 * (i / 4) + i % 4 := by omega
    conv => lhs; rw [this]
    exact qOfPoly_expected ⟨i / 4, by omega⟩ ⟨i % 4, by omega⟩
  have hq2 : qOfPoly (nthDef [] (expectedMatmulOutputs 4) j) = cOutIdx fj := by
    have : j = 4 * (j / 4) + j % 4 := by omega
    conv => lhs; rw [this]
    exact qOfPoly_expected ⟨j / 4, by omega⟩ ⟨j % 4, by omega⟩
  have hceq : cOutIdx fi = cOutIdx fj := by rw [← hq1, ← hq2, hpoly]
  by_cases hij : fi = fj
  · exact congrArg Fin.val hij
  · exact False.elim (cOutIdx_ne hij hceq)

theorem exitReads_sum_ge_50 {p : Program} {finalMem : Mem} {opsCost : Nat}
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    exitReadsAbove 0 p + exitReadsAbove 1 p + exitReadsAbove 4 p +
    exitReadsAbove 9 p + exitReadsAbove 16 p + exitReadsAbove 25 p ≥ 50 := by
  obtain ⟨hlen, hpos, hnd⟩ := noDup_outputs_of_valid hcol
  have h0 := countGt_ge_sub 0 p.outputs hpos hnd
  have h1 := countGt_ge_sub 1 p.outputs hpos hnd
  have h4 := countGt_ge_sub 4 p.outputs hpos hnd
  have h9 := countGt_ge_sub 9 p.outputs hpos hnd
  unfold exitReadsAbove
  rw [hlen] at h0 h1 h4 h9
  omega

/-! ### Part 5: `omegaMat`, Minimum Image Dimension `≥ 8`, and F_{16} Rank `≥ 30` -/

def omegaMask (mask : Nat) : QuadForm :=
  comb quadXorMod cOutList mask

def cOutNat (qi qj r c : Nat) : Bool :=
  let r0 := (r == 4 * qi + 0 && c == 16 + 0 + qj) || (c == 4 * qi + 0 && r == 16 + 0 + qj)
  let r1 := (r == 4 * qi + 1 && c == 16 + 4 + qj) || (c == 4 * qi + 1 && r == 16 + 4 + qj)
  let r2 := (r == 4 * qi + 2 && c == 16 + 8 + qj) || (c == 4 * qi + 2 && r == 16 + 8 + qj)
  let r3 := (r == 4 * qi + 3 && c == 16 + 12 + qj) || (c == 4 * qi + 3 && r == 16 + 12 + qj)
  bxor (bxor r0 r1) (bxor r2 r3)

theorem cOut_eq_cOutNat (i j : Fin 4) (r c : Fin 32) :
    cOut i j r c = cOutNat i.val j.val r.val c.val := rfl

def row8Nat (i0 j0 s : Nat) : Nat :=
  match s with
  | 0 => 4 * i0 + 0 | 1 => 4 * i0 + 1 | 2 => 4 * i0 + 2 | 3 => 4 * i0 + 3
  | 4 => 16 + 0 + j0 | 5 => 16 + 4 + j0 | 6 => 16 + 8 + j0 | _ => 16 + 12 + j0

def col8Nat (i0 j0 t : Nat) : Nat :=
  match t with
  | 0 => 16 + 0 + j0 | 1 => 16 + 4 + j0 | 2 => 16 + 8 + j0 | 3 => 16 + 12 + j0
  | 4 => 4 * i0 + 0 | 5 => 4 * i0 + 1 | 6 => 4 * i0 + 2 | _ => 4 * i0 + 3

private theorem cOutNat_submatrix_all :
    (finList 16).all (fun id0 =>
      (finList 8).all (fun sf =>
        (finList 8).all (fun tf =>
          (finList 16).all (fun qf =>
            cOutNat (qf.val / 4) (qf.val % 4)
              (row8Nat (id0.val / 4) (id0.val % 4) sf.val)
              (col8Nat (id0.val / 4) (id0.val % 4) tf.val) ==
            ((sf.val == tf.val) &&
             cOutNat (qf.val / 4) (qf.val % 4) (4 * (id0.val / 4)) (16 + id0.val % 4)))))) = true := by
  decide

theorem omegaMask_not_imDimLe_7 {mask : Nat} (hlt : mask < pow2 16) (hpos : mask > 0) :
    ¬ ImDimLe (omegaMask mask) 7 := by
  intro ⟨gs, hlen, hspan⟩
  have hcOutLen : cOutList.length = 16 := cOutList_len
  have henc : encodeBits evalCOutPivot 16 (omegaMask mask) = mask := by
    unfold omegaMask
    have h := encodeBits_comb_pivots quadXorMod cOutList evalCOutPivot
      evalCOutPivot_zero evalCOutPivot_add
      (fun i j hi hj => evalCOutPivot_cOutList i j (by rw [hcOutLen] at hi; exact hi) (by rw [hcOutLen] at hj; exact hj))
      mask (by rw [hcOutLen]; exact hlt)
    rw [hcOutLen] at h
    exact h
  have hex_bit : ∃ idx : Fin 16, evalCOutPivot idx.val (omegaMask mask) = true := by
    by_cases hex : ∃ idx : Fin 16, evalCOutPivot idx.val (omegaMask mask) = true
    · exact hex
    · have hall0 : ∀ j < 16, evalCOutPivot j (omegaMask mask) = false := by
        intro j hj
        cases hb : evalCOutPivot j (omegaMask mask)
        · rfl
        · exact False.elim (hex ⟨⟨j, hj⟩, hb⟩)
      have hz : ∀ (k : Nat) (f : Nat → QuadForm → Bool),
          (∀ j < k, f j (omegaMask mask) = false) → encodeBits f k (omegaMask mask) = 0 := by
        intro k f hf
        induction k generalizing f with
        | zero => rfl
        | succ k ih =>
          have hf0 : ¬ (f 0 (omegaMask mask) = true) := by simp [hf 0 (by omega)]
          simp only [encodeBits]
          rw [if_neg hf0, ih (fun i => f (i + 1)) (fun j hj => hf (j + 1) (by omega))]
      have := hz 16 evalCOutPivot hall0
      omega
  obtain ⟨idx, hbit⟩ := hex_bit
  let i0 : Fin 4 := ⟨idx.val / 4, by omega⟩
  let j0 : Fin 4 := ⟨idx.val % 4, by omega⟩
  let rows : List (Fin 32) := [
    ⟨4 * i0.val + 0, by omega⟩, ⟨4 * i0.val + 1, by omega⟩,
    ⟨4 * i0.val + 2, by omega⟩, ⟨4 * i0.val + 3, by omega⟩,
    ⟨16 + 0 + j0.val, by omega⟩, ⟨16 + 4 + j0.val, by omega⟩,
    ⟨16 + 8 + j0.val, by omega⟩, ⟨16 + 12 + j0.val, by omega⟩
  ]
  let cols : List (Fin 32) := [
    ⟨16 + 0 + j0.val, by omega⟩, ⟨16 + 4 + j0.val, by omega⟩,
    ⟨16 + 8 + j0.val, by omega⟩, ⟨16 + 12 + j0.val, by omega⟩,
    ⟨4 * i0.val + 0, by omega⟩, ⟨4 * i0.val + 1, by omega⟩,
    ⟨4 * i0.val + 2, by omega⟩, ⟨4 * i0.val + 3, by omega⟩
  ]
  let vs : List LinVec := rows.map (fun r => iota (omegaMask mask) r)
  let evalCol : Nat → LinVec → Bool := fun t v =>
    if _ : t < 8 then v (nthDef ⟨0, by omega⟩ cols t) else false
  have hpiv8 : ∀ s t, s < 8 → t < 8 → evalCol t (nthDef vZero vs s) = (s == t) := by
    intro s t hs ht
    let r_s := nthDef ⟨0, by omega⟩ rows s
    let c_t := nthDef ⟨0, by omega⟩ cols t
    have hvs : nthDef vZero vs s = iota (omegaMask mask) r_s := by
      have hs8 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 := by omega
      rcases hs8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hrs_val : r_s.val = row8Nat i0.val j0.val s := by
      have hs8 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 := by omega
      rcases hs8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hct_val : c_t.val = col8Nat i0.val j0.val t := by
      have ht8 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
      rcases ht8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hev : evalCol t (iota (omegaMask mask) r_s) = omegaMask mask r_s c_t := by
      dsimp only [evalCol]; rw [dif_pos ht]; rfl
    rw [hvs, hev]
    have hgen_eq : ∀ q ∈ cOutList,
        q r_s c_t = ((s == t) && evalCOutPivot idx.val q) := by
      intro q hq
      simp only [cOutList, List.mem_map] at hq
      obtain ⟨qid, _, rfl⟩ := hq
      have hlhs : cOutIdx qid r_s c_t =
          cOutNat (qid.val / 4) (qid.val % 4) (row8Nat (idx.val / 4) (idx.val % 4) s)
                  (col8Nat (idx.val / 4) (idx.val % 4) t) := by
        unfold cOutIdx
        rw [cOut_eq_cOutNat, hrs_val, hct_val]
      have hrhs : evalCOutPivot idx.val (cOutIdx qid) =
          cOutNat (qid.val / 4) (qid.val % 4) (4 * (idx.val / 4)) (16 + idx.val % 4) := by
        unfold evalCOutPivot; rw [dif_pos idx.isLt]; rfl
      rw [hlhs, hrhs]
      exact eq_of_beq (forall_fin_of_all _ (forall_fin_of_all _
        (forall_fin_of_all _ (forall_fin_of_all _ cOutNat_submatrix_all idx) ⟨s, hs⟩) ⟨t, ht⟩) qid)
    have hlift : ∀ (ws : List QuadForm) (m : Nat),
        (∀ q ∈ ws, q r_s c_t = ((s == t) && evalCOutPivot idx.val q)) →
        (comb quadXorMod ws m) r_s c_t = ((s == t) && evalCOutPivot idx.val (comb quadXorMod ws m)) := by
      intro ws m hws
      induction ws generalizing m with
      | nil =>
        simp [comb, quadXorMod, qZero, evalCOutPivot_zero]
      | cons w ws' ih =>
        simp only [comb]
        have hr := ih (m / 2) (fun q hq => hws q (List.Mem.tail _ hq))
        by_cases hb : (m % 2 == 1) = true
        · rw [if_pos hb]
          change bxor (w r_s c_t) ((comb quadXorMod ws' (m / 2)) r_s c_t) =
                 ((s == t) && evalCOutPivot idx.val (qAdd w (comb quadXorMod ws' (m / 2))))
          rw [evalCOutPivot_add, and_bxor_distrib_left, hws w (List.Mem.head _), hr]
        · rw [if_neg hb]; exact hr
    unfold omegaMask at hbit ⊢
    rw [hlift cOutList mask hgen_eq, hbit, Bool.and_true]
  have hvslen : vs.length = 8 := rfl
  have h8le : vs.length ≤ gs.length := by
    apply pivots_le_length linXorMod gs vs evalCol
    · intro t; dsimp only [evalCol]; by_cases ht : t < 8; { rw [dif_pos ht]; rfl }; { rw [dif_neg ht] }
    · intro t x y; dsimp only [evalCol]; by_cases ht : t < 8; { rw [dif_pos ht, dif_pos ht, dif_pos ht]; rfl }; { rw [dif_neg ht, dif_neg ht, dif_neg ht]; rfl }
    · intro s t hs ht; rw [hvslen] at hs ht; exact hpiv8 s t hs ht
    · intro v hv
      simp only [vs, List.mem_map] at hv
      obtain ⟨r, _, rfl⟩ := hv
      exact hspan r
  omega

/-- F_{16} companion matrices over F_2 (`x^4 + x + 1`). -/
def matMul4 (A B : Fin 4 → Fin 4 → Bool) (i j : Fin 4) : Bool :=
  let f0 : Fin 4 := ⟨0, by omega⟩
  let f1 : Fin 4 := ⟨1, by omega⟩
  let f2 : Fin 4 := ⟨2, by omega⟩
  let f3 : Fin 4 := ⟨3, by omega⟩
  bxor (bxor (A i f0 && B f0 j) (A i f1 && B f1 j))
       (bxor (A i f2 && B f2 j) (A i f3 && B f3 j))

def idMat4 (i j : Fin 4) : Bool := i.val == j.val

def compP1 (i j : Fin 4) : Bool :=
  match i.val, j.val with
  | 0, 3 => true
  | 1, 0 => true
  | 1, 3 => true
  | 2, 1 => true
  | 3, 2 => true
  | _, _ => false

def compP2 : Fin 4 → Fin 4 → Bool := matMul4 compP1 compP1
def compP3 : Fin 4 → Fin 4 → Bool := matMul4 compP1 compP2

def f16Mat (m : Fin 16) (i j : Fin 4) : Bool :=
  let b0 := (m.val % 2 == 1)
  let b1 := ((m.val / 2) % 2 == 1)
  let b2 := ((m.val / 4) % 2 == 1)
  let b3 := ((m.val / 8) % 2 == 1)
  bxor (bxor (b0 && idMat4 i j) (b1 && compP1 i j))
       (bxor (b2 && compP2 i j) (b3 && compP3 i j))

private theorem f16Mat_invertible_all :
    (finList 16).all (fun m =>
      !(decide (m.val > 0)) ||
      (finList 16).any (fun inv =>
        (finList 4).all (fun i =>
          (finList 4).all (fun j =>
            (matMul4 (f16Mat m) (f16Mat inv) i j == idMat4 i j) &&
            (matMul4 (f16Mat inv) (f16Mat m) i j == idMat4 i j))))) = true := by
  decide

theorem f16Mat_invertible :
    ∀ m : Fin 16, m.val > 0 →
      ∃ inv : Fin 16,
        (∀ i j : Fin 4, matMul4 (f16Mat m) (f16Mat inv) i j = idMat4 i j) ∧
        (∀ i j : Fin 4, matMul4 (f16Mat inv) (f16Mat m) i j = idMat4 i j) := by
  intro m hmpos
  have hm := forall_fin_of_all _ f16Mat_invertible_all m
  have hd : decide (m.val > 0) = true := decide_eq_true hmpos
  simp only [hd, Bool.not_true, Bool.false_or] at hm
  obtain ⟨inv, hinv⟩ := exists_fin_of_any _ hm
  refine ⟨inv, ?_, ?_⟩
  · intro i j
    have hij := forall_fin_of_all _ (forall_fin_of_all _ hinv i) j
    simp only [Bool.and_eq_true] at hij
    exact eq_of_beq hij.1
  · intro i j
    have hij := forall_fin_of_all _ (forall_fin_of_all _ hinv i) j
    simp only [Bool.and_eq_true] at hij
    exact eq_of_beq hij.2

def omegaMat4 (A : Fin 4 → Fin 4 → Bool) : QuadForm :=
  (finList 16).foldr (fun idx acc =>
    let i : Fin 4 := ⟨idx.val / 4, by omega⟩
    let j : Fin 4 := ⟨idx.val % 4, by omega⟩
    qAdd (qScale (A i j) (cOut i j)) acc) qZero

theorem finList16_explicit :
    finList 16 =
      [⟨0,by omega⟩, ⟨1,by omega⟩, ⟨2,by omega⟩, ⟨3,by omega⟩,
       ⟨4,by omega⟩, ⟨5,by omega⟩, ⟨6,by omega⟩, ⟨7,by omega⟩,
       ⟨8,by omega⟩, ⟨9,by omega⟩, ⟨10,by omega⟩, ⟨11,by omega⟩,
       ⟨12,by omega⟩, ⟨13,by omega⟩, ⟨14,by omega⟩, ⟨15,by omega⟩] := by decide

theorem omegaMat4_f16_decomp (m : Fin 16) :
    let b0 := (m.val % 2 == 1)
    let b1 := ((m.val / 2) % 2 == 1)
    let b2 := ((m.val / 4) % 2 == 1)
    let b3 := ((m.val / 8) % 2 == 1)
    omegaMat4 (f16Mat m) =
      qAdd (qAdd (qScale b0 (omegaMat4 idMat4)) (qScale b1 (omegaMat4 compP1)))
           (qAdd (qScale b2 (omegaMat4 compP2)) (qScale b3 (omegaMat4 compP3))) := by
  unfold omegaMat4
  let b0 := (m.val % 2 == 1)
  let b1 := ((m.val / 2) % 2 == 1)
  let b2 := ((m.val / 4) % 2 == 1)
  let b3 := ((m.val / 8) % 2 == 1)
  suffices ∀ ls : List (Fin 16),
      ls.foldr (fun idx acc => qAdd (qScale (f16Mat m ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩) (cOut ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩)) acc) qZero =
      qAdd (qAdd (qScale b0 (ls.foldr (fun idx acc => qAdd (qScale (idMat4 ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩) (cOut ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩)) acc) qZero))
                 (qScale b1 (ls.foldr (fun idx acc => qAdd (qScale (compP1 ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩) (cOut ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩)) acc) qZero)))
           (qAdd (qScale b2 (ls.foldr (fun idx acc => qAdd (qScale (compP2 ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩) (cOut ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩)) acc) qZero))
                 (qScale b3 (ls.foldr (fun idx acc => qAdd (qScale (compP3 ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩) (cOut ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩)) acc) qZero))) by
    exact this (finList 16)
  intro ls; induction ls with
  | nil => funext a b; dsimp only [List.foldr, qAdd, qScale, qZero]; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
  | cons idx rest ih =>
    simp only [List.foldr_cons]
    rw [ih]
    funext a b
    dsimp only [f16Mat, qAdd, qScale]
    let i : Fin 4 := ⟨idx.val / 4, by omega⟩
    let j : Fin 4 := ⟨idx.val % 4, by omega⟩
    let c := cOut i j a b
    let x0 := (rest.foldr (fun idx acc => qAdd (qScale (idMat4 ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩) (cOut ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩)) acc) qZero) a b
    let x1 := (rest.foldr (fun idx acc => qAdd (qScale (compP1 ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩) (cOut ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩)) acc) qZero) a b
    let x2 := (rest.foldr (fun idx acc => qAdd (qScale (compP2 ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩) (cOut ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩)) acc) qZero) a b
    let x3 := (rest.foldr (fun idx acc => qAdd (qScale (compP3 ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩) (cOut ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩)) acc) qZero) a b
    change bxor (bxor (bxor (b0 && idMat4 i j) (b1 && compP1 i j)) (bxor (b2 && compP2 i j) (b3 && compP3 i j)) && c)
                (bxor (bxor (b0 && x0) (b1 && x1)) (bxor (b2 && x2) (b3 && x3))) =
           bxor (bxor (b0 && bxor (idMat4 i j && c) x0) (b1 && bxor (compP1 i j && c) x1))
                (bxor (b2 && bxor (compP2 i j && c) x2) (b3 && bxor (compP3 i j && c) x3))
    have h1 : ∀ (u p x : Bool), (u && bxor (p && c) x) = bxor ((u && p) && c) (u && x) := by
      intro u p x; cases u <;> cases p <;> cases c <;> cases x <;> rfl
    have h2 : ∀ (p0 p1 p2 p3 : Bool), (bxor (bxor p0 p1) (bxor p2 p3) && c) = bxor (bxor (p0 && c) (p1 && c)) (bxor (p2 && c) (p3 && c)) := by
      intro p0 p1 p2 p3; cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;> cases c <;> rfl
    have h3 : ∀ (u0 u1 u2 u3 v0 v1 v2 v3 : Bool), bxor (bxor (bxor u0 u1) (bxor u2 u3)) (bxor (bxor v0 v1) (bxor v2 v3)) = bxor (bxor (bxor u0 v0) (bxor u1 v1)) (bxor (bxor u2 v2) (bxor u3 v3)) := by
      intro u0 u1 u2 u3 v0 v1 v2 v3; cases u0 <;> cases u1 <;> cases u2 <;> cases u3 <;> cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> rfl
    rw [h1 b0, h1 b1, h1 b2, h1 b3, h2, h3]

private theorem fold16_select (A : Fin 4 → Fin 4 → Bool) (b : Bool) (ic j : Fin 4) :
    (finList 16).foldr (fun idx acc =>
      bxor (A ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩ &&
            (b && (idx.val / 4 == ic.val) && (idx.val % 4 == j.val))) acc) false =
    (if b then A ic j else false) := by
  dsimp only [finList, List.map, Fin.succ, List.foldr]
  revert ic; apply fin4_cases <;> (revert j; apply fin4_cases) <;> cases b <;>
    simp [bxor_false, false_bxor]

private theorem cOutNat_rowB_lo_all :
    (finList 4).all (fun k' =>
      (finList 4).all (fun jf' =>
        (finList 4).all (fun ic' =>
          (finList 4).all (fun rem' =>
            (finList 16).map (fun idx =>
              cOutNat (idx.val / 4) (idx.val % 4) (16 + 4 * k'.val + jf'.val) (4 * ic'.val + rem'.val)) ==
            (finList 16).map (fun idx =>
              (rem'.val == k'.val) && (idx.val / 4 == ic'.val) && (idx.val % 4 == jf'.val)))))) = true := by
  decide

private theorem cOutNat_rowB_hi_all :
    (finList 4).all (fun k' =>
      (finList 4).all (fun jf' =>
        (finList 16).all (fun chi' =>
          (finList 16).all (fun idx =>
            !(cOutNat (idx.val / 4) (idx.val % 4) (16 + 4 * k'.val + jf'.val) (16 + chi'.val)))))) = true := by
  decide

private theorem cOutNat_rowA_hi_all :
    (finList 4).all (fun k' =>
      (finList 4).all (fun if' =>
        (finList 4).all (fun kc' =>
          (finList 4).all (fun jc' =>
            (finList 16).map (fun idx =>
              cOutNat (idx.val / 4) (idx.val % 4) (4 * if'.val + k'.val) (16 + 4 * kc'.val + jc'.val)) ==
            (finList 16).map (fun idx =>
              (kc'.val == k'.val) && (idx.val / 4 == if'.val) && (idx.val % 4 == jc'.val)))))) = true := by
  decide

private theorem cOutNat_rowA_lo_all :
    (finList 4).all (fun k' =>
      (finList 4).all (fun if' =>
        (finList 16).all (fun clo' =>
          (finList 16).all (fun idx =>
            !(cOutNat (idx.val / 4) (idx.val % 4) (4 * if'.val + k'.val) clo'.val))))) = true := by
  decide

private theorem foldr_eq_of_mem {α β : Type} (f g : α → β → β) (init : β) (ls : List α)
    (h : ∀ x ∈ ls, ∀ acc, f x acc = g x acc) :
    ls.foldr f init = ls.foldr g init := by
  induction ls with
  | nil => rfl
  | cons x tl ih =>
    simp only [List.foldr_cons]
    rw [h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

theorem invertible_mat4_imDim_32 {A B : Fin 4 → Fin 4 → Bool}
    (hAB : ∀ i j : Fin 4, matMul4 A B i j = idMat4 i j)
    (hBA : ∀ i j : Fin 4, matMul4 B A i j = idMat4 i j)
    (gs : List LinVec)
    (hspan : ∀ r : Fin 32, InSpan linXorMod gs (iota (omegaMat4 A) r)) :
    32 ≤ gs.length := by
  let f0 : Fin 4 := ⟨0, by omega⟩
  let f1 : Fin 4 := ⟨1, by omega⟩
  let f2 : Fin 4 := ⟨2, by omega⟩
  let f3 : Fin 4 := ⟨3, by omega⟩
  have hfold_eval : ∀ (ls : List (Fin 16)) (r' c' : Fin 32),
      (ls.foldr (fun idx acc =>
        qAdd (qScale (A ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩)
                     (cOut ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩)) acc) qZero) r' c' =
      ls.foldr (fun idx acc =>
        bxor (A ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩ &&
              cOutNat (idx.val / 4) (idx.val % 4) r'.val c'.val) acc) false := by
    intro ls r' c'
    induction ls with
    | nil => rfl
    | cons _ _ ih => simp [qAdd, qScale, cOut_eq_cOutNat, ih]
  have hunit : ∀ u : Fin 32, InSpan linXorMod gs (unitVec u) := by
    intro u
    by_cases hu16 : u.val < 16
    · let i0 : Fin 4 := ⟨u.val / 4, by omega⟩
      let k0 : Fin 4 := ⟨u.val % 4, by omega⟩
      let r0 : Fin 32 := ⟨16 + 4 * k0.val + 0, by omega⟩
      let r1 : Fin 32 := ⟨16 + 4 * k0.val + 1, by omega⟩
      let r2 : Fin 32 := ⟨16 + 4 * k0.val + 2, by omega⟩
      let r3 : Fin 32 := ⟨16 + 4 * k0.val + 3, by omega⟩
      let comb4 := vAdd (vAdd (vScale (B f0 i0) (iota (omegaMat4 A) r0))
                              (vScale (B f1 i0) (iota (omegaMat4 A) r1)))
                        (vAdd (vScale (B f2 i0) (iota (omegaMat4 A) r2))
                              (vScale (B f3 i0) (iota (omegaMat4 A) r3)))
      have hin : InSpan linXorMod gs comb4 := by
        apply inSpan_add linXorMod gs
        · apply inSpan_add linXorMod gs
          · exact inSpan_vScale gs _ (hspan r0)
          · exact inSpan_vScale gs _ (hspan r1)
        · apply inSpan_add linXorMod gs
          · exact inSpan_vScale gs _ (hspan r2)
          · exact inSpan_vScale gs _ (hspan r3)
      have heq : comb4 = unitVec u := by
        funext c
        have hstep : ∀ (j : Fin 4),
            omegaMat4 A ⟨16 + 4 * k0.val + j.val, by omega⟩ c =
            (if hlt : c.val < 16 then
               if c.val % 4 == k0.val then A ⟨c.val / 4, by omega⟩ j else false
             else false) := by
          intro j
          unfold omegaMat4
          rw [hfold_eval]
          dsimp
          by_cases hcf : c.val < 16
          · rw [dif_pos hcf]
            let ic : Fin 4 := ⟨c.val / 4, by omega⟩
            let rem : Fin 4 := ⟨c.val % 4, by omega⟩
            have hcval : c.val = 4 * ic.val + rem.val := by dsimp [ic, rem]; omega
            have hpoint : ∀ idx : Fin 16,
                cOutNat (idx.val / 4) (idx.val % 4) (16 + 4 * k0.val + j.val) c.val =
                ((rem.val == k0.val) && (idx.val / 4 == ic.val) && (idx.val % 4 == j.val)) := by
              intro idx
              rw [hcval]
              have hmap := eq_of_beq (forall_fin_of_all _ (forall_fin_of_all _
                (forall_fin_of_all _ (forall_fin_of_all _ cOutNat_rowB_lo_all k0) j) ic) rem)
              have hnth1 := nthDef_finList_map false (fun id' =>
                cOutNat (id'.val / 4) (id'.val % 4) (16 + 4 * k0.val + j.val) (4 * ic.val + rem.val)) idx
              have hnth2 := nthDef_finList_map false (fun id' =>
                (rem.val == k0.val) && (id'.val / 4 == ic.val) && (id'.val % 4 == j.val)) idx
              rw [← hnth1, ← hnth2, hmap]
            rw [foldr_eq_of_mem _ _ false (finList 16) (fun idx _ acc => by rw [hpoint idx])]
            exact fold16_select A (rem.val == k0.val) ic j
          · rw [dif_neg hcf]
            let chi : Fin 16 := ⟨c.val - 16, by omega⟩
            have hcval : c.val = 16 + chi.val := by dsimp [chi]; omega
            have hallf : ∀ idx : Fin 16,
                cOutNat (idx.val / 4) (idx.val % 4) (16 + 4 * k0.val + j.val) c.val = false := by
              intro idx
              rw [hcval]
              have hb := forall_fin_of_all _ (forall_fin_of_all _
                (forall_fin_of_all _ (forall_fin_of_all _ cOutNat_rowB_hi_all k0) j) chi) idx
              cases hcn : cOutNat (idx.val / 4) (idx.val % 4) (16 + 4 * k0.val + j.val) (16 + chi.val)
              · rfl
              · rw [hcn] at hb; cases hb
            suffices ∀ ls : List (Fin 16),
                ls.foldr (fun idx acc => bxor (A ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩ &&
                  cOutNat (idx.val / 4) (idx.val % 4) (16 + 4 * k0.val + j.val) c.val) acc) false = false by
              exact this (finList 16)
            intro ls
            induction ls with
            | nil => rfl
            | cons hd tl ih =>
              simp only [List.foldr_cons, hallf hd, Bool.and_false, false_bxor, ih]
        dsimp only [comb4, vAdd, vScale, iota]
        have hr0 : r0 = ⟨16 + 4 * k0.val + f0.val, by omega⟩ := rfl
        have hr1 : r1 = ⟨16 + 4 * k0.val + f1.val, by omega⟩ := rfl
        have hr2 : r2 = ⟨16 + 4 * k0.val + f2.val, by omega⟩ := rfl
        have hr3 : r3 = ⟨16 + 4 * k0.val + f3.val, by omega⟩ := rfl
        rw [hr0, hr1, hr2, hr3, hstep f0, hstep f1, hstep f2, hstep f3]
        by_cases hclt : c.val < 16
        · rw [dif_pos hclt, dif_pos hclt, dif_pos hclt, dif_pos hclt]
          by_cases hrem : (c.val % 4 == k0.val) = true
          · rw [if_pos hrem, if_pos hrem, if_pos hrem, if_pos hrem]
            have hmul := hAB ⟨c.val / 4, by omega⟩ i0
            unfold matMul4 idMat4 at hmul
            have hcomm : ∀ (x y : Bool), (x && y) = (y && x) := Bool.and_comm
            rw [hcomm (B f0 i0), hcomm (B f1 i0), hcomm (B f2 i0), hcomm (B f3 i0)]
            dsimp [f0, f1, f2, f3] at hmul ⊢
            rw [hmul]
            unfold unitVec
            have hk_eq : c.val % 4 = k0.val := eq_of_beq hrem
            by_cases hci : (c.val / 4 == i0.val) = true
            · have hcv : c.val / 4 = i0.val := eq_of_beq hci
              have hcu : c = u := Fin.ext (by dsimp [i0, k0] at hcv hk_eq; omega)
              rw [hci, beq_true_of_eq' hcu]
            · have hcne : c ≠ u := by
                intro he; subst he
                exact hci (beq_true_of_eq' rfl)
              rw [beq_false_of_ne' hcne]
              cases hcvb : (c.val / 4 == i0.val)
              · rfl
              · exact False.elim (hci hcvb)
          · rw [if_neg hrem, if_neg hrem, if_neg hrem, if_neg hrem]
            simp only [Bool.and_false, bxor_self]
            unfold unitVec
            have hcne : c ≠ u := by
              intro he; subst he
              exact hrem (beq_true_of_eq' rfl)
            rw [beq_false_of_ne' hcne]
        · rw [dif_neg hclt, dif_neg hclt, dif_neg hclt, dif_neg hclt]
          simp only [Bool.and_false, bxor_self]
          unfold unitVec
          have hcne : c ≠ u := by intro he; subst he; exact hclt hu16
          rw [beq_false_of_ne' hcne]
      rw [← heq]; exact hin
    · let k0 : Fin 4 := ⟨(u.val - 16) / 4, by omega⟩
      let j0 : Fin 4 := ⟨(u.val - 16) % 4, by omega⟩
      let r0 : Fin 32 := ⟨4 * 0 + k0.val, by omega⟩
      let r1 : Fin 32 := ⟨4 * 1 + k0.val, by omega⟩
      let r2 : Fin 32 := ⟨4 * 2 + k0.val, by omega⟩
      let r3 : Fin 32 := ⟨4 * 3 + k0.val, by omega⟩
      let comb4 := vAdd (vAdd (vScale (B j0 f0) (iota (omegaMat4 A) r0))
                              (vScale (B j0 f1) (iota (omegaMat4 A) r1)))
                        (vAdd (vScale (B j0 f2) (iota (omegaMat4 A) r2))
                              (vScale (B j0 f3) (iota (omegaMat4 A) r3)))
      have hin : InSpan linXorMod gs comb4 := by
        apply inSpan_add linXorMod gs
        · apply inSpan_add linXorMod gs
          · exact inSpan_vScale gs _ (hspan r0)
          · exact inSpan_vScale gs _ (hspan r1)
        · apply inSpan_add linXorMod gs
          · exact inSpan_vScale gs _ (hspan r2)
          · exact inSpan_vScale gs _ (hspan r3)
      have heq : comb4 = unitVec u := by
        funext c
        have hstep : ∀ (i : Fin 4),
            omegaMat4 A ⟨4 * i.val + k0.val, by omega⟩ c =
            (if hge : 16 ≤ c.val then
               if (c.val - 16) / 4 == k0.val then A i ⟨(c.val - 16) % 4, by omega⟩ else false
             else false) := by
          intro i
          unfold omegaMat4
          rw [hfold_eval]
          by_cases hcge : 16 ≤ c.val
          · rw [dif_pos hcge]
            let kc : Fin 4 := ⟨(c.val - 16) / 4, by omega⟩
            let jc : Fin 4 := ⟨(c.val - 16) % 4, by omega⟩
            have hcval : c.val = 16 + 4 * kc.val + jc.val := by dsimp [kc, jc]; omega
            have hpoint : ∀ idx : Fin 16,
                cOutNat (idx.val / 4) (idx.val % 4) (4 * i.val + k0.val) c.val =
                ((kc.val == k0.val) && (idx.val / 4 == i.val) && (idx.val % 4 == jc.val)) := by
              intro idx
              rw [hcval]
              have hmap := eq_of_beq (forall_fin_of_all _ (forall_fin_of_all _
                (forall_fin_of_all _ (forall_fin_of_all _ cOutNat_rowA_hi_all k0) i) kc) jc)
              have hnth1 := nthDef_finList_map false (fun id' =>
                cOutNat (id'.val / 4) (id'.val % 4) (4 * i.val + k0.val) (16 + 4 * kc.val + jc.val)) idx
              have hnth2 := nthDef_finList_map false (fun id' =>
                (kc.val == k0.val) && (id'.val / 4 == i.val) && (id'.val % 4 == jc.val)) idx
              rw [← hnth1, ← hnth2, hmap]
            rw [foldr_eq_of_mem _ _ false (finList 16) (fun idx _ acc => by rw [hpoint idx])]
            exact fold16_select A (kc.val == k0.val) i jc
          · rw [dif_neg hcge]
            let clo : Fin 16 := ⟨c.val, by omega⟩
            have hallf : ∀ idx : Fin 16,
                cOutNat (idx.val / 4) (idx.val % 4) (4 * i.val + k0.val) c.val = false := by
              intro idx
              have hb := forall_fin_of_all _ (forall_fin_of_all _
                (forall_fin_of_all _ (forall_fin_of_all _ cOutNat_rowA_lo_all k0) i) clo) idx
              dsimp [clo] at hb
              cases hcn : cOutNat (idx.val / 4) (idx.val % 4) (4 * i.val + k0.val) c.val
              · rfl
              · rw [hcn] at hb; cases hb
            suffices ∀ ls : List (Fin 16),
                ls.foldr (fun idx acc => bxor (A ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩ &&
                  cOutNat (idx.val / 4) (idx.val % 4) (4 * i.val + k0.val) c.val) acc) false = false by
              exact this (finList 16)
            intro ls
            induction ls with
            | nil => rfl
            | cons hd tl ih =>
              simp only [List.foldr_cons, hallf hd, Bool.and_false, false_bxor, ih]
        dsimp only [comb4, vAdd, vScale, iota]
        have hr0 : r0 = ⟨4 * f0.val + k0.val, by omega⟩ := rfl
        have hr1 : r1 = ⟨4 * f1.val + k0.val, by omega⟩ := rfl
        have hr2 : r2 = ⟨4 * f2.val + k0.val, by omega⟩ := rfl
        have hr3 : r3 = ⟨4 * f3.val + k0.val, by omega⟩ := rfl
        rw [hr0, hr1, hr2, hr3, hstep f0, hstep f1, hstep f2, hstep f3]
        by_cases hcge : 16 ≤ c.val
        · rw [dif_pos hcge, dif_pos hcge, dif_pos hcge, dif_pos hcge]
          by_cases hdiv : ((c.val - 16) / 4 == k0.val) = true
          · rw [if_pos hdiv, if_pos hdiv, if_pos hdiv, if_pos hdiv]
            have hmul := hBA j0 ⟨(c.val - 16) % 4, by omega⟩
            unfold matMul4 idMat4 at hmul
            dsimp [f0, f1, f2, f3] at hmul ⊢
            rw [hmul]
            unfold unitVec
            have hk_eq : (c.val - 16) / 4 = k0.val := eq_of_beq hdiv
            by_cases hcj : (j0.val == (c.val - 16) % 4) = true
            · have hjv : j0.val = (c.val - 16) % 4 := eq_of_beq hcj
              have hcu : c = u := Fin.ext (by dsimp [k0, j0] at hk_eq hjv; omega)
              rw [hcj, beq_true_of_eq' hcu]
            · have hcne : c ≠ u := by
                intro he; subst he
                exact hcj (beq_true_of_eq' rfl)
              rw [beq_false_of_ne' hcne]
              cases hjvb : (j0.val == (c.val - 16) % 4)
              · rfl
              · exact False.elim (hcj hjvb)
          · rw [if_neg hdiv, if_neg hdiv, if_neg hdiv, if_neg hdiv]
            simp only [Bool.and_false, bxor_self]
            unfold unitVec
            have hcne : c ≠ u := by
              intro he; subst he
              exact hdiv (beq_true_of_eq' rfl)
            rw [beq_false_of_ne' hcne]
        · rw [dif_neg hcge, dif_neg hcge, dif_neg hcge, dif_neg hcge]
          simp only [Bool.and_false, bxor_self]
          unfold unitVec
          have hcne : c ≠ u := by intro he; subst he; omega
          rw [beq_false_of_ne' hcne]
      rw [← heq]; exact hin
  let basis32 : List LinVec := (finList 32).map unitVec
  let eval32 : Nat → LinVec → Bool := fun j v => if h : j < 32 then v ⟨j, h⟩ else false
  have hlen32 : basis32.length = 32 := by simp [basis32, length_finList]
  have hpiv32 : ∀ i j, i < basis32.length → j < basis32.length →
      eval32 j (nthDef vZero basis32 i) = (i == j) := by
    intro i j hi hj
    rw [hlen32] at hi hj
    let fi : Fin 32 := ⟨i, hi⟩
    let fj : Fin 32 := ⟨j, hj⟩
    change eval32 fj.val (nthDef vZero basis32 fi.val) = (fi.val == fj.val)
    rw [nthDef_finList_map vZero unitVec fi]
    dsimp only [eval32]
    rw [dif_pos fj.isLt]
    unfold unitVec
    by_cases he : fj = fi
    · rw [he, beq_true_of_eq' rfl, beq_true_of_eq' rfl]
    · have hvne : fi.val ≠ fj.val := fun hv => he (Fin.ext hv.symm)
      rw [beq_false_of_ne' he, beq_false_of_ne' hvne]
  have hle := pivots_le_length linXorMod gs basis32 eval32
    (fun j => by dsimp only [eval32]; by_cases hj : j < 32; { rw [dif_pos hj]; rfl }; { rw [dif_neg hj] })
    (fun j x y => by dsimp only [eval32]; by_cases hj : j < 32; { rw [dif_pos hj, dif_pos hj, dif_pos hj]; rfl }; { rw [dif_neg hj, dif_neg hj, dif_neg hj]; rfl })
    hpiv32
    (fun v hv => by
      simp only [basis32, List.mem_map] at hv
      obtain ⟨u, _, rfl⟩ := hv
      exact hunit u)
  rw [hlen32] at hle
  exact hle

def activeVecs : List (LinVec × LinVec) → Nat → List LinVec
  | [], _ => []
  | (u, v) :: rest, mask =>
    let tail := activeVecs rest (mask / 2)
    if mask % 2 == 1 then u :: v :: tail else tail

def maskWt : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, mask => (if mask % 2 == 1 then 1 else 0) + maskWt k (mask / 2)

@[simp] theorem maskWt_zero (mask : Nat) : maskWt 0 mask = 0 := rfl
@[simp] theorem maskWt_succ (k mask : Nat) :
    maskWt (k + 1) mask = (if mask % 2 == 1 then 1 else 0) + maskWt k (mask / 2) := rfl

private theorem plotkin_col_le_8_all :
    [false, true].all (fun x0 =>
      [false, true].all (fun x1 =>
        [false, true].all (fun x2 =>
          [false, true].all (fun x3 =>
            decide (sumList (fun (f : Fin 16) =>
              let b0 := (f.val % 2 == 1)
              let b1 := ((f.val / 2) % 2 == 1)
              let b2 := ((f.val / 4) % 2 == 1)
              let b3 := ((f.val / 8) % 2 == 1)
              if bxor (bxor (b0 && x0) (b1 && x1)) (bxor (b2 && x2) (b3 && x3)) then 1 else 0)
              (finList 16) ≤ 8))))) = true := by
  decide

private theorem plotkin_col_le_8 (x0 x1 x2 x3 : Bool) :
    sumList (fun (f : Fin 16) =>
      let b0 := (f.val % 2 == 1)
      let b1 := ((f.val / 2) % 2 == 1)
      let b2 := ((f.val / 4) % 2 == 1)
      let b3 := ((f.val / 8) % 2 == 1)
      if bxor (bxor (b0 && x0) (b1 && x1)) (bxor (b2 && x2) (b3 && x3)) then 1 else 0)
      (finList 16) ≤ 8 := by
  have hall := plotkin_col_le_8_all
  rw [List.all_eq_true] at hall
  have hx0 : x0 ∈ [false, true] := by cases x0 <;> simp
  have hx1 : x1 ∈ [false, true] := by cases x1 <;> simp
  have hx2 : x2 ∈ [false, true] := by cases x2 <;> simp
  have hx3 : x3 ∈ [false, true] := by cases x3 <;> simp
  have h1 := hall x0 hx0; rw [List.all_eq_true] at h1
  have h2 := h1 x1 hx1; rw [List.all_eq_true] at h2
  have h3 := h2 x2 hx2; rw [List.all_eq_true] at h3
  exact of_decide_eq_true (h3 x3 hx3)

/-- Plotkin Double-Counting Theorem over F_{16}:
    If all 16 `cOut i j` lie in the `quadXorMod`-span of `wedges.map (fun uv => wedge uv.1 uv.2)`,
    then `wedges.length ≥ 30`! -/
theorem wedges_len_ge_30 (wedges : List (LinVec × LinVec))
    (hspan : ∀ i j : Fin 4, InSpan quadXorMod (wedges.map (fun uv => wedge uv.1 uv.2)) (cOut i j)) :
    wedges.length ≥ 30 := by
  let wForms := wedges.map (fun uv => wedge uv.1 uv.2)
  have homega_span : ∀ A : Fin 4 → Fin 4 → Bool, InSpan quadXorMod wForms (omegaMat4 A) := by
    intro A; unfold omegaMat4
    suffices ∀ ls : List (Fin 16),
        InSpan quadXorMod wForms (ls.foldr (fun idx acc =>
          qAdd (qScale (A ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩)
                       (cOut ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩)) acc) qZero) by
      exact this (finList 16)
    intro ls
    induction ls with
    | nil => exact inSpan_zero quadXorMod wForms
    | cons idx rest ih =>
      simp only [List.foldr_cons]
      apply inSpan_add quadXorMod wForms _ ih
      cases A ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩
      · have hz : qScale false (cOut ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩) = qZero := by
          funext a b; rfl
        rw [hz]; exact inSpan_zero quadXorMod wForms
      · have h1 : qScale true (cOut ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩) =
                  cOut ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩ := by
          funext a b; simp [qScale]
        rw [h1]; exact hspan _ _
  obtain ⟨m0, _, hm0⟩ := homega_span idMat4
  obtain ⟨m1, _, hm1⟩ := homega_span compP1
  obtain ⟨m2, _, hm2⟩ := homega_span compP2
  obtain ⟨m3, _, hm3⟩ := homega_span compP3
  let selMask (b : Bool) (m : Nat) : Nat := if b then m else 0
  let fMask (f : Fin 16) : Nat :=
    let b0 := (f.val % 2 == 1)
    let b1 := ((f.val / 2) % 2 == 1)
    let b2 := ((f.val / 4) % 2 == 1)
    let b3 := ((f.val / 8) % 2 == 1)
    maskXor wForms.length
      (maskXor wForms.length (selMask b0 m0) (selMask b1 m1))
      (maskXor wForms.length (selMask b2 m2) (selMask b3 m3))
  have hf_comb : ∀ f : Fin 16, comb quadXorMod wForms (fMask f) = omegaMat4 (f16Mat f) := by
    intro f
    have hsel : ∀ (b : Bool) (m : Nat) (Q : QuadForm),
        comb quadXorMod wForms m = Q → comb quadXorMod wForms (selMask b m) = qScale b Q := by
      intro b m Q hQ
      cases b
      · simp [selMask, comb_zero]; funext a b'; rfl
      · simp [selMask, hQ]; funext a b'; simp [qScale]
    dsimp [fMask]
    rw [comb_maskXor, comb_maskXor, comb_maskXor,
        hsel _ m0 _ hm0, hsel _ m1 _ hm1, hsel _ m2 _ hm2, hsel _ m3 _ hm3]
    exact (omegaMat4_f16_decomp f).symm
  have hact_len : ∀ (ws : List (LinVec × LinVec)) (mask : Nat),
      (activeVecs ws mask).length = 2 * maskWt ws.length mask := by
    intro ws
    induction ws with
    | nil => intro _; rfl
    | cons uv rest ih =>
      rcases uv with ⟨u, v⟩
      intro mask
      simp only [activeVecs, List.length_cons, maskWt_succ]
      have ihr := ih (mask / 2)
      by_cases hb : (mask % 2 == 1) = true
      · rw [if_pos hb, if_pos hb]
        simp only [List.length_cons]
        omega
      · rw [if_neg hb, if_neg hb]
        omega
  have hact_span : ∀ (ws : List (LinVec × LinVec)) (mask : Nat) (r : Fin 32),
      InSpan linXorMod (activeVecs ws mask)
        (iota (comb quadXorMod (ws.map (fun uv => wedge uv.1 uv.2)) mask) r) := by
    intro ws
    induction ws with
    | nil =>
      intro _ r
      simp [activeVecs, comb]
      exact inSpan_zero linXorMod []
    | cons uv rest ih =>
      rcases uv with ⟨u, v⟩
      intro mask r
      simp only [List.map_cons, comb, activeVecs]
      have ihr := ih (mask / 2) r
      by_cases hb : (mask % 2 == 1) = true
      · rw [if_pos hb, if_pos hb]
        change InSpan linXorMod (u :: v :: activeVecs rest (mask / 2))
                 (vAdd (iota (wedge u v) r) _)
        apply inSpan_add linXorMod
        · rw [iota_wedge]
          apply inSpan_add linXorMod
          · exact inSpan_vScale _ _ (inSpan_mem linXorMod _ (List.Mem.tail _ (List.Mem.head _)))
          · exact inSpan_vScale _ _ (inSpan_mem linXorMod _ (List.Mem.head _))
        · exact inSpan_mono linXorMod (activeVecs rest (mask / 2))
            (fun g hg => inSpan_mem linXorMod _ (List.Mem.tail _ (List.Mem.tail _ hg))) ihr
      · rw [if_neg hb, if_neg hb]; exact ihr
  have hwt_ge_16 : ∀ f : Fin 16, f.val > 0 → maskWt wedges.length (fMask f) ≥ 16 := by
    intro f hfpos
    obtain ⟨inv, hAB, hBA⟩ := f16Mat_invertible f hfpos
    have hsp := hact_span wedges (fMask f)
    rw [show wedges.map (fun uv => wedge uv.1 uv.2) = wForms from rfl, hf_comb f] at hsp
    have h32 := invertible_mat4_imDim_32 hAB hBA (activeVecs wedges (fMask f)) hsp
    rw [hact_len] at h32
    omega
  have hplotkin : ∀ (k a0 a1 a2 a3 : Nat),
      sumList (fun (f : Fin 16) =>
        let b0 := (f.val % 2 == 1)
        let b1 := ((f.val / 2) % 2 == 1)
        let b2 := ((f.val / 4) % 2 == 1)
        let b3 := ((f.val / 8) % 2 == 1)
        maskWt k (maskXor k (maskXor k (if b0 then a0 else 0) (if b1 then a1 else 0))
                            (maskXor k (if b2 then a2 else 0) (if b3 then a3 else 0))))
        (finList 16) ≤ 8 * k := by
    intro k
    induction k with
    | zero =>
      intro _ _ _ _
      rw [finList16_explicit]; simp only [sumList_cons, sumList_nil, maskWt_zero]; omega
    | succ k ih =>
      intro a0 a1 a2 a3
      have htail := ih (a0 / 2) (a1 / 2) (a2 / 2) (a3 / 2)
      let c0 := (a0 % 2 == 1)
      let c1 := (a1 % 2 == 1)
      let c2 := (a2 % 2 == 1)
      let c3 := (a3 % 2 == 1)
      have hstep_f : ∀ f : Fin 16,
          let b0 := (f.val % 2 == 1)
          let b1 := ((f.val / 2) % 2 == 1)
          let b2 := ((f.val / 4) % 2 == 1)
          let b3 := ((f.val / 8) % 2 == 1)
          maskWt (k + 1) (maskXor (k + 1)
            (maskXor (k + 1) (if b0 then a0 else 0) (if b1 then a1 else 0))
            (maskXor (k + 1) (if b2 then a2 else 0) (if b3 then a3 else 0))) =
          (if bxor (bxor (b0 && c0) (b1 && c1)) (bxor (b2 && c2) (b3 && c3)) then 1 else 0) +
          maskWt k (maskXor k
            (maskXor k (if b0 then a0 / 2 else 0) (if b1 then a1 / 2 else 0))
            (maskXor k (if b2 then a2 / 2 else 0) (if b3 then a3 / 2 else 0))) := by
        intro f
        let b0 := (f.val % 2 == 1)
        let b1 := ((f.val / 2) % 2 == 1)
        let b2 := ((f.val / 4) % 2 == 1)
        let b3 := ((f.val / 8) % 2 == 1)
        have hbit_div : ∀ x y : Nat, (maskXor (k + 1) x y % 2 == 1) = bxor (x % 2 == 1) (y % 2 == 1) := by
          intro x y; simp only [maskXor]
          cases bxor (x % 2 == 1) (y % 2 == 1)
          · have h0 : (0 + 2 * maskXor k (x / 2) (y / 2)) % 2 = 0 := by omega
            simp [h0]
          · have h1 : (1 + 2 * maskXor k (x / 2) (y / 2)) % 2 = 1 := by omega
            simp [h1]
        have hdiv2 : ∀ x y : Nat, maskXor (k + 1) x y / 2 = maskXor k (x / 2) (y / 2) := by
          intro x y; simp only [maskXor]
          cases bxor (x % 2 == 1) (y % 2 == 1)
          · change (0 + 2 * maskXor k (x / 2) (y / 2)) / 2 = _; omega
          · change (1 + 2 * maskXor k (x / 2) (y / 2)) / 2 = _; omega
        have hif_mod : ∀ (b : Bool) (a : Nat), ((if b then a else 0) % 2 == 1) = (b && (a % 2 == 1)) := by
          intro b a; cases b <;> simp
        have hif_div : ∀ (b : Bool) (a : Nat), (if b then a else 0) / 2 = (if b then a / 2 else 0) := by
          intro b a; cases b <;> simp
        simp only [maskWt_succ]
        rw [hbit_div, hdiv2, hbit_div, hbit_div, hdiv2, hdiv2,
            hif_mod b0 a0, hif_mod b1 a1, hif_mod b2 a2, hif_mod b3 a3,
            hif_div b0 a0, hif_div b1 a1, hif_div b2 a2, hif_div b3 a3]
      have hsum_eq :
          sumList (fun (f : Fin 16) =>
            let b0 := (f.val % 2 == 1)
            let b1 := ((f.val / 2) % 2 == 1)
            let b2 := ((f.val / 4) % 2 == 1)
            let b3 := ((f.val / 8) % 2 == 1)
            maskWt (k + 1) (maskXor (k + 1)
              (maskXor (k + 1) (if b0 then a0 else 0) (if b1 then a1 else 0))
              (maskXor (k + 1) (if b2 then a2 else 0) (if b3 then a3 else 0))))
            (finList 16) =
          sumList (fun (f : Fin 16) =>
            let b0 := (f.val % 2 == 1)
            let b1 := ((f.val / 2) % 2 == 1)
            let b2 := ((f.val / 4) % 2 == 1)
            let b3 := ((f.val / 8) % 2 == 1)
            if bxor (bxor (b0 && c0) (b1 && c1)) (bxor (b2 && c2) (b3 && c3)) then 1 else 0)
            (finList 16) +
          sumList (fun (f : Fin 16) =>
            let b0 := (f.val % 2 == 1)
            let b1 := ((f.val / 2) % 2 == 1)
            let b2 := ((f.val / 4) % 2 == 1)
            let b3 := ((f.val / 8) % 2 == 1)
            maskWt k (maskXor k
              (maskXor k (if b0 then a0 / 2 else 0) (if b1 then a1 / 2 else 0))
              (maskXor k (if b2 then a2 / 2 else 0) (if b3 then a3 / 2 else 0))))
            (finList 16) := by
        rw [← sumList_add]
        suffices ∀ ls : List (Fin 16),
            sumList (fun f => maskWt (k + 1) (maskXor (k + 1)
              (maskXor (k + 1) (if f.val % 2 == 1 then a0 else 0) (if (f.val / 2) % 2 == 1 then a1 else 0))
              (maskXor (k + 1) (if (f.val / 4) % 2 == 1 then a2 else 0) (if (f.val / 8) % 2 == 1 then a3 else 0)))) ls =
            sumList (fun f =>
              (if bxor (bxor ((f.val % 2 == 1) && c0) (((f.val / 2) % 2 == 1) && c1))
                       (bxor (((f.val / 4) % 2 == 1) && c2) (((f.val / 8) % 2 == 1) && c3)) then 1 else 0) +
              maskWt k (maskXor k
                (maskXor k (if f.val % 2 == 1 then a0 / 2 else 0) (if (f.val / 2) % 2 == 1 then a1 / 2 else 0))
                (maskXor k (if (f.val / 4) % 2 == 1 then a2 / 2 else 0) (if (f.val / 8) % 2 == 1 then a3 / 2 else 0)))) ls by
          exact this (finList 16)
        intro ls
        induction ls with
        | nil => rfl
        | cons f tl ih_ls =>
          simp only [sumList_cons, hstep_f f, ih_ls]
      rw [hsum_eq]
      have h8 := plotkin_col_le_8 c0 c1 c2 c3
      omega
  have hwlen : wForms.length = wedges.length := List.length_map _
  have h240 : 240 ≤ sumList (fun f : Fin 16 => maskWt wedges.length (fMask f)) (finList 16) := by
    let g : Fin 16 → Nat := fun f => maskWt wedges.length (fMask f)
    change 240 ≤ sumList g (finList 16)
    rw [finList16_explicit]
    have h1 : g ⟨1, by omega⟩ ≥ 16 := hwt_ge_16 ⟨1, by omega⟩ (show 1 > 0 by omega)
    have h2 : g ⟨2, by omega⟩ ≥ 16 := hwt_ge_16 ⟨2, by omega⟩ (show 2 > 0 by omega)
    have h3 : g ⟨3, by omega⟩ ≥ 16 := hwt_ge_16 ⟨3, by omega⟩ (show 3 > 0 by omega)
    have h4 : g ⟨4, by omega⟩ ≥ 16 := hwt_ge_16 ⟨4, by omega⟩ (show 4 > 0 by omega)
    have h5 : g ⟨5, by omega⟩ ≥ 16 := hwt_ge_16 ⟨5, by omega⟩ (show 5 > 0 by omega)
    have h6 : g ⟨6, by omega⟩ ≥ 16 := hwt_ge_16 ⟨6, by omega⟩ (show 6 > 0 by omega)
    have h7 : g ⟨7, by omega⟩ ≥ 16 := hwt_ge_16 ⟨7, by omega⟩ (show 7 > 0 by omega)
    have h8 : g ⟨8, by omega⟩ ≥ 16 := hwt_ge_16 ⟨8, by omega⟩ (show 8 > 0 by omega)
    have h9 : g ⟨9, by omega⟩ ≥ 16 := hwt_ge_16 ⟨9, by omega⟩ (show 9 > 0 by omega)
    have h10 : g ⟨10, by omega⟩ ≥ 16 := hwt_ge_16 ⟨10, by omega⟩ (show 10 > 0 by omega)
    have h11 : g ⟨11, by omega⟩ ≥ 16 := hwt_ge_16 ⟨11, by omega⟩ (show 11 > 0 by omega)
    have h12 : g ⟨12, by omega⟩ ≥ 16 := hwt_ge_16 ⟨12, by omega⟩ (show 12 > 0 by omega)
    have h13 : g ⟨13, by omega⟩ ≥ 16 := hwt_ge_16 ⟨13, by omega⟩ (show 13 > 0 by omega)
    have h14 : g ⟨14, by omega⟩ ≥ 16 := hwt_ge_16 ⟨14, by omega⟩ (show 14 > 0 by omega)
    have h15 : g ⟨15, by omega⟩ ≥ 16 := hwt_ge_16 ⟨15, by omega⟩ (show 15 > 0 by omega)
    simp only [sumList_cons, sumList_nil]
    omega
  have hub := hplotkin wedges.length m0 m1 m2 m3
  have hfMask_eq : sumList (fun f : Fin 16 => maskWt wedges.length (fMask f)) (finList 16) =
      sumList (fun (f : Fin 16) =>
        let b0 := (f.val % 2 == 1)
        let b1 := ((f.val / 2) % 2 == 1)
        let b2 := ((f.val / 4) % 2 == 1)
        let b3 := ((f.val / 8) % 2 == 1)
        maskWt wedges.length (maskXor wedges.length
          (maskXor wedges.length (if b0 then m0 else 0) (if b1 then m1 else 0))
          (maskXor wedges.length (if b2 then m2 else 0) (if b3 then m3 else 0))))
        (finList 16) := by
    dsimp [fMask, selMask]
    rw [hwlen]
  rw [hfMask_eq] at h240
  omega

end Matmul4x4.Proofs.Algebra
end
