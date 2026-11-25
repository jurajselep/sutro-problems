import Matmul4x4.Locked.Spec
import Matmul4x4.Proofs.Basic
import Matmul4x4.Proofs.Algebra

namespace Matmul4x4.Proofs.QuadAddBound

open Matmul4x4.Spec
open Matmul4x4.Proofs.Basic
open Matmul4x4.Proofs.Algebra

theorem inList_append_iff {α : Type _} (x : α) (xs ys : List α) :
    InList x (xs ++ ys) ↔ (InList x xs ∨ InList x ys) := by
  induction xs with
  | nil =>
    exact ⟨fun h => Or.inr h, (fun h => by
      cases h with
      | inl hf => cases hf
      | inr hy => exact hy)⟩
  | cons a rest ih =>
    constructor
    · intro h
      cases h with
      | inl heq => exact Or.inl (Or.inl heq)
      | inr hm =>
        cases (ih).mp hm with
        | inl hl => exact Or.inl (Or.inr hl)
        | inr hr => exact Or.inr hr
    · intro h
      cases h with
      | inl hl =>
        cases hl with
        | inl heq => exact Or.inl heq
        | inr hm => exact Or.inr ((ih).mpr (Or.inl hm))
      | inr hr => exact Or.inr ((ih).mpr (Or.inr hr))

/-! ## 1. Rank-2 & Weight-≤3 Alternating Bilinear Predicates -/

def IsRank2Fun (f : (Nat → Bool) → (Nat → Bool) → Bool) : Prop :=
  ∃ l1 l2 : (Nat → Bool) → Bool, ∀ z z',
    f z z' = bxor (l1 z && l2 z') (l1 z' && l2 z)

def Weight3Fun (f : (Nat → Bool) → (Nat → Bool) → Bool) : Prop :=
  ∃ f1 f2 f3, IsRank2Fun f1 ∧ IsRank2Fun f2 ∧ IsRank2Fun f3 ∧
    ∀ z z', f z z' = bxor (f1 z z') (bxor (f2 z z') (f3 z z'))

theorem isRank2Fun_zero : IsRank2Fun (fun _ _ => false) :=
  ⟨fun _ => false, fun _ => false, fun _ _ => rfl⟩

theorem weight3Fun_zero : Weight3Fun (fun _ _ => false) :=
  ⟨_, _, _, isRank2Fun_zero, isRank2Fun_zero, isRank2Fun_zero, fun _ _ => rfl⟩

theorem weight3Fun_of_rank2 {f : (Nat → Bool) → (Nat → Bool) → Bool} (h : IsRank2Fun f) :
    Weight3Fun f := by
  refine ⟨f, fun _ _ => false, fun _ _ => false, h, isRank2Fun_zero, isRank2Fun_zero, ?_⟩
  intro z z'
  exact (bxor_false_right _).symm

theorem weight3Fun_of_two_rank2 {f1 f2 f : (Nat → Bool) → (Nat → Bool) → Bool}
    (h1 : IsRank2Fun f1) (h2 : IsRank2Fun f2)
    (hf : ∀ z z', f z z' = bxor (f1 z z') (f2 z z')) :
    Weight3Fun f := by
  refine ⟨f1, f2, fun _ _ => false, h1, h2, isRank2Fun_zero, ?_⟩
  intro z z'
  rw [hf z z', bxor_false_right]

/-! ## 2. `I_8` Submatrix Injection: No Single Output or Output Pair is `Weight3Fun` -/

def zProbe8 (i0 j0 : Nat) (v : List Bool) (u : Nat) : Bool :=
  if u < 16 then
    if u / 4 == i0 then nthDef false v (u % 4) else false
  else if u < 32 then
    if (u - 16) % 4 == j0 then nthDef false v (4 + (u - 16) / 4) else false
  else false

def eProbe8 (i0 j0 s : Nat) (u : Nat) : Bool :=
  if s < 4 then u == (16 + 4 * s + j0)
  else u == (4 * i0 + (s - 4))

theorem omegaPoly_cPoly_lt4 {i : Nat} (hi : i < 4) (j : Nat) (z z' : Nat → Bool) :
    omegaPoly z z' (cPoly i j) =
      bxor (bxor (z (4 * i) && z' (16 + j)) (z (16 + j) && z' (4 * i)))
        (bxor (bxor (z (4 * i + 1) && z' (20 + j)) (z (20 + j) && z' (4 * i + 1)))
          (bxor (bxor (z (4 * i + 2) && z' (24 + j)) (z (24 + j) && z' (4 * i + 2)))
            (bxor (z (4 * i + 3) && z' (28 + j)) (z (28 + j) && z' (4 * i + 3))))) := by
  have h0 : 4 * i < 16 + j := by omega
  have h1 : 4 * i + 1 < 20 + j := by omega
  have h2 : 4 * i + 2 < 24 + j := by omega
  have h3 : 4 * i + 3 < 28 + j := by omega
  have ho : intOdd 1 = true := rfl
  dsimp only [cPoly, omegaPoly, polyHom, List.foldl, omegaTerm]
  rw [ho]
  rw [if_pos h0, if_pos h1, if_pos h2, if_pos h3, bxor_false_right]; rfl

theorem probe8_on_cPoly {i0 j0 i j s : Nat}
    (hi0 : i0 < 4) (hj0 : j0 < 4) (hi : i < 4) (hj : j < 4) (hs : s < 8)
    (v : List Bool) :
    omegaPoly (zProbe8 i0 j0 v) (eProbe8 i0 j0 s) (cPoly i j) =
      if i = i0 ∧ j = j0 then nthDef false v s else false := by
  rw [omegaPoly_cPoly_lt4 hi j]
  by_cases hs4 : s < 4
  · have he_a : ∀ k, k < 4 → eProbe8 i0 j0 s (4 * i + k) = false := by
      intro k hk
      unfold eProbe8
      rw [if_pos hs4]
      exact nat_beq_false_of_ne (by omega)
    have hza_off : ∀ b : Bool, (b && false) = false := fun b => by cases b <;> rfl
    have ht0 : eProbe8 i0 j0 s (4 * i) = false := he_a 0 (by omega)
    have ht1 : eProbe8 i0 j0 s (4 * i + 1) = false := he_a 1 (by omega)
    have ht2 : eProbe8 i0 j0 s (4 * i + 2) = false := he_a 2 (by omega)
    have ht3 : eProbe8 i0 j0 s (4 * i + 3) = false := he_a 3 (by omega)
    rw [ht0, ht1, ht2, ht3, hza_off, hza_off, hza_off, hza_off,
      bxor_false_right, bxor_false_right, bxor_false_right, bxor_false_right]
    have hz_a : ∀ k, k < 4 → zProbe8 i0 j0 v (4 * i + k) =
        if i = i0 then nthDef false v k else false := by
      intro k hk
      unfold zProbe8
      have hlt16 : 4 * i + k < 16 := by omega
      have hdiv : (4 * i + k) / 4 = i := by omega
      have hmod : (4 * i + k) % 4 = k := by omega
      rw [if_pos hlt16, hdiv, hmod]
      by_cases hii : i = i0
      · rw [if_pos hii, nat_beq_of_eq hii]; rfl
      · rw [if_neg hii, nat_beq_false_of_ne hii]; rfl
    have he_b : ∀ k, k < 4 → eProbe8 i0 j0 s (16 + 4 * k + j) =
        if k = s ∧ j = j0 then true else false := by
      intro k hk
      unfold eProbe8
      rw [if_pos hs4]
      by_cases hkj : k = s ∧ j = j0
      · rw [if_pos hkj]; exact nat_beq_of_eq (by omega)
      · rw [if_neg hkj]; exact nat_beq_false_of_ne (by omega)
    have hb0 : 16 + j = 16 + 4 * 0 + j := by omega
    have hb1 : 20 + j = 16 + 4 * 1 + j := by omega
    have hb2 : 24 + j = 16 + 4 * 2 + j := by omega
    have hb3 : 28 + j = 16 + 4 * 3 + j := by omega
    have ha0 : 4 * i = 4 * i + 0 := by omega
    rw [hb0, hb1, hb2, hb3,
      he_b 0 (by omega), he_b 1 (by omega), he_b 2 (by omega), he_b 3 (by omega)]
    rw [ha0, hz_a 0 (by omega)]
    have hza1 := hz_a 1 (by omega)
    have hza2 := hz_a 2 (by omega)
    have hza3 := hz_a 3 (by omega)
    rw [hza1, hza2, hza3]
    by_cases hij : i = i0 ∧ j = j0
    · obtain ⟨hii, hjj⟩ := hij
      rw [if_pos (⟨hii, hjj⟩ : i = i0 ∧ j = j0)]; simp only [if_pos hii]
      match s with
      | 0 =>
        rw [if_pos (⟨rfl, hjj⟩ : 0 = 0 ∧ j = j0), if_neg (by omega : ¬(1 = 0 ∧ j = j0)), if_neg (by omega : ¬(2 = 0 ∧ j = j0)), if_neg (by omega : ¬(3 = 0 ∧ j = j0))]
        cases nthDef false v 0 <;> cases nthDef false v 1 <;>
          cases nthDef false v 2 <;> cases nthDef false v 3 <;> rfl
      | 1 =>
        rw [if_neg (by omega : ¬(0 = 1 ∧ j = j0)), if_pos (⟨rfl, hjj⟩ : 1 = 1 ∧ j = j0), if_neg (by omega : ¬(2 = 1 ∧ j = j0)), if_neg (by omega : ¬(3 = 1 ∧ j = j0))]
        cases nthDef false v 0 <;> cases nthDef false v 1 <;>
          cases nthDef false v 2 <;> cases nthDef false v 3 <;> rfl
      | 2 =>
        rw [if_neg (by omega : ¬(0 = 2 ∧ j = j0)), if_neg (by omega : ¬(1 = 2 ∧ j = j0)), if_pos (⟨rfl, hjj⟩ : 2 = 2 ∧ j = j0), if_neg (by omega : ¬(3 = 2 ∧ j = j0))]
        cases nthDef false v 0 <;> cases nthDef false v 1 <;>
          cases nthDef false v 2 <;> cases nthDef false v 3 <;> rfl
      | 3 =>
        rw [if_neg (by omega : ¬(0 = 3 ∧ j = j0)), if_neg (by omega : ¬(1 = 3 ∧ j = j0)), if_neg (by omega : ¬(2 = 3 ∧ j = j0)), if_pos (⟨rfl, hjj⟩ : 3 = 3 ∧ j = j0)]
        cases nthDef false v 0 <;> cases nthDef false v 1 <;>
          cases nthDef false v 2 <;> cases nthDef false v 3 <;> rfl
      | _ + 4 => omega
    · rw [if_neg hij]
      by_cases hii : i = i0
      · have hjj : j ≠ j0 := fun h => hij ⟨hii, h⟩
        simp only [if_pos hii,
          if_neg (fun h : 0 = s ∧ j = j0 => hjj h.2),
          if_neg (fun h : 1 = s ∧ j = j0 => hjj h.2),
          if_neg (fun h : 2 = s ∧ j = j0 => hjj h.2),
          if_neg (fun h : 3 = s ∧ j = j0 => hjj h.2)]
        cases nthDef false v 0 <;> cases nthDef false v 1 <;>
          cases nthDef false v 2 <;> cases nthDef false v 3 <;> rfl
      · simp only [if_neg hii]
        cases (if 0 = s ∧ j = j0 then true else false) <;>
          cases (if 1 = s ∧ j = j0 then true else false) <;>
          cases (if 2 = s ∧ j = j0 then true else false) <;>
          cases (if 3 = s ∧ j = j0 then true else false) <;> rfl
  · have he_b : ∀ k, k < 4 → eProbe8 i0 j0 s (16 + 4 * k + j) = false := by
      intro k hk
      unfold eProbe8
      rw [if_neg hs4]
      exact nat_beq_false_of_ne (by omega)
    have hza_off : ∀ b : Bool, (b && false) = false := fun b => by cases b <;> rfl
    have hb0 : 16 + j = 16 + 4 * 0 + j := by omega
    have hb1 : 20 + j = 16 + 4 * 1 + j := by omega
    have hb2 : 24 + j = 16 + 4 * 2 + j := by omega
    have hb3 : 28 + j = 16 + 4 * 3 + j := by omega
    rw [hb0, hb1, hb2, hb3,
      he_b 0 (by omega), he_b 1 (by omega), he_b 2 (by omega), he_b 3 (by omega),
      hza_off, hza_off, hza_off, hza_off,
      bxor_false_left, bxor_false_left, bxor_false_left, bxor_false_left]
    have hz_b : ∀ k, k < 4 → zProbe8 i0 j0 v (16 + 4 * k + j) =
        if j = j0 then nthDef false v (4 + k) else false := by
      intro k hk
      unfold zProbe8
      have hn16 : ¬ (16 + 4 * k + j < 16) := by omega
      have hlt32 : 16 + 4 * k + j < 32 := by omega
      have hmod : (16 + 4 * k + j - 16) % 4 = j := by omega
      have hdiv : (16 + 4 * k + j - 16) / 4 = k := by omega
      rw [if_neg hn16, if_pos hlt32, hmod, hdiv]
      by_cases hjj : j = j0
      · rw [if_pos hjj, nat_beq_of_eq hjj]; rfl
      · rw [if_neg hjj, nat_beq_false_of_ne hjj]; rfl
    have he_a : ∀ k, k < 4 → eProbe8 i0 j0 s (4 * i + k) =
        if i = i0 ∧ k = s - 4 then true else false := by
      intro k hk
      unfold eProbe8
      rw [if_neg hs4]
      by_cases hik : i = i0 ∧ k = s - 4
      · rw [if_pos hik]; exact nat_beq_of_eq (by omega)
      · rw [if_neg hik]; exact nat_beq_false_of_ne (by omega)
    have ha0 : 4 * i = 4 * i + 0 := by omega
    rw [hz_b 0 (by omega), hz_b 1 (by omega), hz_b 2 (by omega), hz_b 3 (by omega)]
    rw [ha0, he_a 0 (by omega)]
    have hea1 := he_a 1 (by omega)
    have hea2 := he_a 2 (by omega)
    have hea3 := he_a 3 (by omega)
    rw [hea1, hea2, hea3]
    by_cases hij : i = i0 ∧ j = j0
    · obtain ⟨hii, hjj⟩ := hij
      rw [if_pos (⟨hii, hjj⟩ : i = i0 ∧ j = j0)]; simp only [if_pos hjj]
      match s with
      | 0 | 1 | 2 | 3 => omega
      | 4 =>
        rw [if_pos (⟨hii, rfl⟩ : i = i0 ∧ 0 = 4 - 4), if_neg (by omega : ¬(i = i0 ∧ 1 = 4 - 4)), if_neg (by omega : ¬(i = i0 ∧ 2 = 4 - 4)), if_neg (by omega : ¬(i = i0 ∧ 3 = 4 - 4))]
        cases nthDef false v 4 <;> cases nthDef false v 5 <;>
          cases nthDef false v 6 <;> cases nthDef false v 7 <;> rfl
      | 5 =>
        rw [if_neg (by omega : ¬(i = i0 ∧ 0 = 5 - 4)), if_pos (⟨hii, rfl⟩ : i = i0 ∧ 1 = 5 - 4), if_neg (by omega : ¬(i = i0 ∧ 2 = 5 - 4)), if_neg (by omega : ¬(i = i0 ∧ 3 = 5 - 4))]
        cases nthDef false v 4 <;> cases nthDef false v 5 <;>
          cases nthDef false v 6 <;> cases nthDef false v 7 <;> rfl
      | 6 =>
        rw [if_neg (by omega : ¬(i = i0 ∧ 0 = 6 - 4)), if_neg (by omega : ¬(i = i0 ∧ 1 = 6 - 4)), if_pos (⟨hii, rfl⟩ : i = i0 ∧ 2 = 6 - 4), if_neg (by omega : ¬(i = i0 ∧ 3 = 6 - 4))]
        cases nthDef false v 4 <;> cases nthDef false v 5 <;>
          cases nthDef false v 6 <;> cases nthDef false v 7 <;> rfl
      | 7 =>
        rw [if_neg (by omega : ¬(i = i0 ∧ 0 = 7 - 4)), if_neg (by omega : ¬(i = i0 ∧ 1 = 7 - 4)), if_neg (by omega : ¬(i = i0 ∧ 2 = 7 - 4)), if_pos (⟨hii, rfl⟩ : i = i0 ∧ 3 = 7 - 4)]
        cases nthDef false v 4 <;> cases nthDef false v 5 <;>
          cases nthDef false v 6 <;> cases nthDef false v 7 <;> rfl
      | _ + 8 => omega
    · rw [if_neg hij]
      by_cases hjj : j = j0
      · have hii : i ≠ i0 := fun h => hij ⟨h, hjj⟩
        simp only [if_pos hjj,
          if_neg (fun h : i = i0 ∧ 0 = s - 4 => hii h.1),
          if_neg (fun h : i = i0 ∧ 1 = s - 4 => hii h.1),
          if_neg (fun h : i = i0 ∧ 2 = s - 4 => hii h.1),
          if_neg (fun h : i = i0 ∧ 3 = s - 4 => hii h.1)]
        cases nthDef false v 4 <;> cases nthDef false v 5 <;>
          cases nthDef false v 6 <;> cases nthDef false v 7 <;> rfl
      · simp only [if_neg hjj]
        cases (if i = i0 ∧ 0 = s - 4 then true else false) <;>
          cases (if i = i0 ∧ 1 = s - 4 then true else false) <;>
          cases (if i = i0 ∧ 2 = s - 4 then true else false) <;>
          cases (if i = i0 ∧ 3 = s - 4 then true else false) <;> rfl

theorem nthDef_expectedList4 (idx : Nat) (h : idx < 16) :
    nthDef [] expectedList4 idx = cPoly (idx / 4) (idx % 4) := by
  match idx with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
  | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl
  | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl
  | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl
  | _ + 16 => omega

theorem list8_ext {v : List Bool} (hv : v.length = 8) :
    [nthDef false v 0, nthDef false v 1, nthDef false v 2, nthDef false v 3,
     nthDef false v 4, nthDef false v 5, nthDef false v 6, nthDef false v 7] = v := by
  cases v with | nil => cases hv | cons b0 v1 =>
  cases v1 with | nil => cases hv | cons b1 v2 =>
  cases v2 with | nil => cases hv | cons b2 v3 =>
  cases v3 with | nil => cases hv | cons b3 v4 =>
  cases v4 with | nil => cases hv | cons b4 v5 =>
  cases v5 with | nil => cases hv | cons b5 v6 =>
  cases v6 with | nil => cases hv | cons b6 v7 =>
  cases v7 with | nil => cases hv | cons b7 v8 =>
  cases v8 with
  | nil => rfl
  | cons _ _ =>
    simp only [List.length_cons] at hv
    omega

theorem not_weight3Fun_of_probe8 (i0 j0 : Nat)
    (F : (Nat → Bool) → (Nat → Bool) → Bool)
    (hprobe : ∀ v s, s < 8 → F (zProbe8 i0 j0 v) (eProbe8 i0 j0 s) = nthDef false v s) :
    ¬ Weight3Fun F := by
  intro hw3
  obtain ⟨f1, f2, f3, ⟨l11, l12, hf1⟩, ⟨l21, l22, hf2⟩, ⟨l31, l32, hf3⟩, hF⟩ := hw3
  let enc : List Bool → List Bool := fun v =>
    let z := zProbe8 i0 j0 v
    [l11 z, l12 z, l21 z, l22 z, l31 z, l32 z]
  let decS : Nat → List Bool → Bool := fun s bits =>
    let e := eProbe8 i0 j0 s
    let g1 := bxor (nthDef false bits 0 && l12 e) (l11 e && nthDef false bits 1)
    let g2 := bxor (nthDef false bits 2 && l22 e) (l21 e && nthDef false bits 3)
    let g3 := bxor (nthDef false bits 4 && l32 e) (l31 e && nthDef false bits 5)
    bxor g1 (bxor g2 g3)
  let dec : List Bool → List Bool := fun bits =>
    [decS 0 bits, decS 1 bits, decS 2 bits, decS 3 bits,
     decS 4 bits, decS 5 bits, decS 6 bits, decS 7 bits]
  have hdecS : ∀ v s, s < 8 → decS s (enc v) = nthDef false v s := by
    intro v s hs
    dsimp only [decS, enc, nthDef]
    rw [← hf1, ← hf2, ← hf3, ← hF]
    exact hprobe v s hs
  have h86 : 8 ≤ 6 := by
    apply inj_bvec_le 8 6 enc dec
    · intro _ _; rfl
    · intro v hv
      dsimp only [dec]
      rw [hdecS v 0 (by omega), hdecS v 1 (by omega), hdecS v 2 (by omega), hdecS v 3 (by omega),
          hdecS v 4 (by omega), hdecS v 5 (by omega), hdecS v 6 (by omega), hdecS v 7 (by omega)]
      exact list8_ext hv
  omega

theorem not_weight3_single_out {idx0 : Nat} (h0 : idx0 < 16) :
    ¬ Weight3Fun (fun z z' => omegaPoly z z' (nthDef [] expectedList4 idx0)) := by
  apply not_weight3Fun_of_probe8 (idx0 / 4) (idx0 % 4)
  intro v s hs
  rw [nthDef_expectedList4 idx0 h0]
  rw [probe8_on_cPoly (by omega) (by omega) (by omega) (by omega) hs v]
  rw [if_pos ⟨rfl, rfl⟩]

theorem not_weight3_pair_out {idx0 idx1 : Nat}
    (h0 : idx0 < 16) (h1 : idx1 < 16) (hne : idx0 ≠ idx1) :
    ¬ Weight3Fun (fun z z' =>
      bxor (omegaPoly z z' (nthDef [] expectedList4 idx0))
           (omegaPoly z z' (nthDef [] expectedList4 idx1))) := by
  apply not_weight3Fun_of_probe8 (idx0 / 4) (idx0 % 4)
  intro v s hs
  rw [nthDef_expectedList4 idx0 h0, nthDef_expectedList4 idx1 h1]
  rw [probe8_on_cPoly (by omega) (by omega) (by omega) (by omega) hs v]
  rw [probe8_on_cPoly (by omega) (by omega) (by omega) (by omega) hs v]
  rw [if_pos ⟨rfl, rfl⟩]
  have hne_ij : ¬ (idx1 / 4 = idx0 / 4 ∧ idx1 % 4 = idx0 % 4) := by omega
  rw [if_neg hne_ij, bxor_false_right]

/-! ## 3. Cleaned Quadratic Addition DAG (`cs`) & `25 ≤ quadStack.length` -/

def Weight1 (mulProds : List Poly) (x : Poly) : Prop :=
  InPool mulProds [] x

def Weight2 (mulProds : List Poly) (x : Poly) : Prop :=
  ∃ u v, Weight1 mulProds u ∧ Weight1 mulProds v ∧
    ∀ z z', omegaPoly z z' x = bxor (omegaPoly z z' u) (omegaPoly z z' v)

theorem isRank2_of_weight1 {mulProds : List Poly}
    (hmul : ∀ m, InList m mulProds → IsRank2Fun (fun z z' => omegaPoly z z' m))
    {x : Poly} (hx : Weight1 mulProds x) :
    IsRank2Fun (fun z z' => omegaPoly z z' x) := by
  cases hx with
  | inl hz =>
    refine ⟨fun _ => false, fun _ => false, fun z z' => ?_⟩
    exact hz z z'
  | inr hmw =>
    cases hmw with
    | inl hm =>
      obtain ⟨m, hm_in, hxm⟩ := hm
      obtain ⟨l1, l2, hml⟩ := hmul m hm_in
      exact ⟨l1, l2, fun z z' => Eq.trans (hxm z z') (hml z z')⟩
    | inr hw => obtain ⟨_, hf, _⟩ := hw; cases hf

theorem weight3_of_w1_w2 {mulProds : List Poly}
    (hmul : ∀ m, InList m mulProds → IsRank2Fun (fun z z' => omegaPoly z z' m))
    {u v : Poly} (hu : Weight1 mulProds u) (hv : Weight2 mulProds v) :
    Weight3Fun (fun z z' => bxor (omegaPoly z z' u) (omegaPoly z z' v)) := by
  obtain ⟨v1, v2, hv1, hv2, hvv⟩ := hv
  refine ⟨_, _, _, isRank2_of_weight1 hmul hu, isRank2_of_weight1 hmul hv1, isRank2_of_weight1 hmul hv2, ?_⟩
  intro z z'
  change bxor (omegaPoly z z' u) (omegaPoly z z' v) = _
  rw [hvv z z']

theorem weight2_quadEq {mulProds : List Poly} {x y : Poly}
    (hxy : QuadEq x y) (hy : Weight2 mulProds y) : Weight2 mulProds x := by
  obtain ⟨u, v, hu, hv, hyuv⟩ := hy
  exact ⟨u, v, hu, hv, fun z z' => Eq.trans (hxy z z') (hyuv z z')⟩

open Classical in
noncomputable def cleanStack (mulProds : List Poly) : List Poly → List Poly
  | [] => []
  | r :: older =>
    let cs := cleanStack mulProds older
    if InPool mulProds cs r then cs else r :: cs

def CleanGood (mulProds : List Poly) : List Poly → Prop
  | [] => True
  | r :: older =>
    CleanGood mulProds older ∧
    ¬ InPool mulProds older r ∧
    ∃ u v, InPool mulProds older u ∧ InPool mulProds older v ∧
      ∀ z z', omegaPoly z z' r = bxor (omegaPoly z z' u) (omegaPoly z z' v)

open Classical in
theorem cleanStack_props (mulProds stack : List Poly) (hg : GoodStack mulProds stack) :
    let cs := cleanStack mulProds stack
    cs.length ≤ stack.length ∧
    CleanGood mulProds cs ∧
    (∀ x, InPool mulProds stack x → InPool mulProds cs x) := by
  induction stack with
  | nil =>
    exact ⟨Nat.le_refl 0, trivial, fun _ hx => hx⟩
  | cons r older ih =>
    obtain ⟨hgo, u, v, hu, hv, hom⟩ := hg
    obtain ⟨hlen, hcg, hpool⟩ := ih hgo
    let cs := cleanStack mulProds older
    change (if InPool mulProds cs r then cs else r :: cs).length ≤ older.length + 1 ∧
      CleanGood mulProds (if InPool mulProds cs r then cs else r :: cs) ∧
      (∀ x, InPool mulProds (r :: older) x →
        InPool mulProds (if InPool mulProds cs r then cs else r :: cs) x)
    by_cases hin : InPool mulProds cs r
    · rw [if_pos hin]
      refine ⟨(by dsimp only [cs]; omega), hcg, ?_⟩
      intro x hx
      cases hx with
      | inl hz => exact Or.inl hz
      | inr hmw =>
        cases hmw with
        | inl hm => exact Or.inr (Or.inl hm)
        | inr hw =>
          obtain ⟨w, hw_in, hxw⟩ := hw
          cases hw_in with
          | inl heq =>
            rw [heq] at hxw
            exact inPool_quadEq hxw hin
          | inr hr_in =>
            exact hpool x (Or.inr (Or.inr ⟨w, hr_in, hxw⟩))
    · rw [if_neg hin]
      refine ⟨?_, ⟨hcg, hin, u, v, hpool u hu, hpool v hv, hom⟩, ?_⟩
      · simp only [List.length_cons]
        dsimp only [cs]
        omega
      · intro x hx
        cases hx with
        | inl hz => exact Or.inl hz
        | inr hmw =>
          cases hmw with
          | inl hm => exact Or.inr (Or.inl hm)
          | inr hw =>
            obtain ⟨w, hw_in, hxw⟩ := hw
            cases hw_in with
            | inl heq =>
              rw [heq] at hxw
              exact Or.inr (Or.inr ⟨r, Or.inl rfl, hxw⟩)
            | inr hr_in =>
              exact inPool_cons_older (hpool x (Or.inr (Or.inr ⟨w, hr_in, hxw⟩)))

theorem cleanGood_nodup {mulProds cs : List Poly} (hcg : CleanGood mulProds cs) :
    NoDupList cs ∧ (∀ x y, InList x cs → InList y cs → QuadEq x y → x = y) := by
  induction cs with
  | nil => exact ⟨trivial, (fun _ _ hx => by cases hx)⟩
  | cons r older ih =>
    obtain ⟨hcgo, hnot, _⟩ := hcg
    obtain ⟨hnd_o, heq_o⟩ := ih hcgo
    have hnot_eq : ∀ w, InList w older → ¬ QuadEq r w := by
      intro w hw hrw
      exact hnot (Or.inr (Or.inr ⟨w, hw, hrw⟩))
    refine ⟨⟨fun y hy hyr => hnot_eq y hy (by rw [hyr]; intro _ _; rfl), hnd_o⟩, ?_⟩
    intro x y hx hy hxy
    cases hx with
    | inl hxr =>
      cases hy with
      | inl hyr => exact Eq.trans hxr hyr.symm
      | inr hyo =>
        rw [hxr] at hxy
        exact False.elim (hnot_eq y hyo hxy)
    | inr hxo =>
      cases hy with
      | inl hyr =>
        rw [hyr] at hxy
        exact False.elim (hnot_eq x hxo (fun z z' => (hxy z z').symm))
      | inr hyo => exact heq_o x y hxo hyo hxy

def IsOutPoly (w : Poly) : Prop :=
  ∃ idx, idx < 16 ∧ QuadEq w (nthDef [] expectedList4 idx)

def evalXorList (z z' : Nat → Bool) : List Poly → List Bool → Bool
  | [], _ => false
  | _, [] => false
  | g :: gs, b :: bs => bxor (if b then omegaPoly z z' g else false) (evalXorList z z' gs bs)

def InQuadSpan (gen : List Poly) (x : Poly) : Prop :=
  ∃ coeffs : List Bool, coeffs.length = gen.length ∧
    ∀ z z', omegaPoly z z' x = evalXorList z z' gen coeffs

theorem inQuadSpan_quadEq {gen : List Poly} {x y : Poly}
    (hxy : QuadEq x y) (hy : InQuadSpan gen y) : InQuadSpan gen x := by
  obtain ⟨c, hcl, hyc⟩ := hy
  exact ⟨c, hcl, fun z z' => Eq.trans (hxy z z') (hyc z z')⟩

theorem inQuadSpan_mem {gen : List Poly} {g : Poly} (hg : InList g gen) :
    InQuadSpan gen g := by
  induction gen with
  | nil => cases hg
  | cons a rest ih =>
    cases hg with
    | inl heq =>
      rw [heq]
      refine ⟨true :: rest.map (fun _ => false), ?_, ?_⟩
      · change (rest.map _).length + 1 = rest.length + 1
        rw [map_len]
      · intro z z'
        have hz0 : ∀ rs : List Poly, evalXorList z z' rs (rs.map (fun _ => false)) = false := by
          intro rs
          induction rs with
          | nil => rfl
          | cons _ rs' ihr =>
            dsimp only [List.map, evalXorList]
            rw [ihr]
            rfl
        dsimp only [evalXorList]
        rw [hz0 rest, bxor_false_right]; rfl
    | inr hm =>
      obtain ⟨c, hcl, hc⟩ := ih hm
      refine ⟨false :: c, ?_, ?_⟩
      · change c.length + 1 = rest.length + 1
        rw [hcl]
      · intro z z'
        change omegaPoly z z' g = bxor false (evalXorList z z' rest c)
        rw [bxor_false_left]
        exact hc z z'

theorem evalXorList_bxor (z z' : Nat → Bool) (gen : List Poly) (c1 c2 : List Bool)
    (h1 : c1.length = gen.length) (h2 : c2.length = gen.length) :
    evalXorList z z' gen (List.zipWith bxor c1 c2) =
      bxor (evalXorList z z' gen c1) (evalXorList z z' gen c2) := by
  induction gen generalizing c1 c2 with
  | nil => rfl
  | cons g gs ih =>
    cases c1 with
    | nil => cases h1
    | cons b1 r1 =>
      cases c2 with
      | nil => cases h2
      | cons b2 r2 =>
        simp only [List.length_cons] at h1 h2
        have hr1 : r1.length = gs.length := by omega
        have hr2 : r2.length = gs.length := by omega
        dsimp only [List.zipWith, evalXorList]
        rw [ih r1 r2 hr1 hr2]
        cases b1 <;> cases b2 <;> cases omegaPoly z z' g <;>
          cases evalXorList z z' gs r1 <;> cases evalXorList z z' gs r2 <;> rfl

theorem zipWith_len_eq {α β γ : Type _} (f : α → β → γ) (xs : List α) (ys : List β)
    (h : xs.length = ys.length) : (List.zipWith f xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => rfl
  | cons _ rx ih =>
    cases ys with
    | nil => cases h
    | cons _ ry =>
      simp only [List.length_cons] at h
      have hr : rx.length = ry.length := by omega
      change (List.zipWith f rx ry).length + 1 = rx.length + 1
      rw [ih ry hr]

theorem inQuadSpan_add {gen : List Poly} {u v r : Poly}
    (hu : InQuadSpan gen u) (hv : InQuadSpan gen v)
    (hr : ∀ z z', omegaPoly z z' r = bxor (omegaPoly z z' u) (omegaPoly z z' v)) :
    InQuadSpan gen r := by
  obtain ⟨c1, hl1, hc1⟩ := hu
  obtain ⟨c2, hl2, hc2⟩ := hv
  refine ⟨List.zipWith bxor c1 c2, ?_, ?_⟩
  · rw [zipWith_len_eq bxor c1 c2 (Eq.trans hl1 hl2.symm), hl1]
  · intro z z'
    rw [hr z z', hc1 z z', hc2 z z', ← evalXorList_bxor z z' gen c1 c2 hl1 hl2]

theorem inQuadSpan_mono {g1 g2 : List Poly} {x : Poly}
    (hsub : ∀ g, InList g g1 → InList g g2) (hsp : InQuadSpan g1 x) :
    InQuadSpan g2 x := by
  obtain ⟨c, hcl, hce⟩ := hsp
  have hrec : ∀ (l1 : List Poly) (cs1 : List Bool),
      cs1.length = l1.length → (∀ g, InList g l1 → InList g g2) →
      ∃ cs2 : List Bool, cs2.length = g2.length ∧
        ∀ z z', evalXorList z z' l1 cs1 = evalXorList z z' g2 cs2 := by
    intro l1
    induction l1 with
    | nil =>
      intro cs1 _ _
      refine ⟨g2.map (fun _ => false), map_len _ g2, fun z z' => ?_⟩
      dsimp only [evalXorList]
      change false = evalXorList z z' g2 (g2.map (fun _ => false))
      have hz0 : ∀ rs : List Poly, false = evalXorList z z' rs (rs.map (fun _ => false)) := by
        intro rs; induction rs with
        | nil => rfl
        | cons _ rrs ihr => change false = bxor false (evalXorList z z' rrs (rrs.map (fun _ => false))); rw [← ihr]; rfl
      exact hz0 g2
    | cons g0 rl1 ihl =>
      intro cs1 hcs1 hsub1
      cases cs1 with
      | nil => cases hcs1
      | cons b0 rcs1 =>
        simp only [List.length_cons] at hcs1
        have hrlen : rcs1.length = rl1.length := by omega
        obtain ⟨cs_tail, htl, hte⟩ := ihl rcs1 hrlen (fun g hg => hsub1 g (Or.inr hg))
        cases b0 with
        | false =>
          refine ⟨cs_tail, htl, fun z z' => ?_⟩
          change bxor false (evalXorList z z' rl1 rcs1) = _
          rw [bxor_false_left]
          exact hte z z'
        | true =>
          obtain ⟨cs_g0, hg0l, hg0e⟩ := inQuadSpan_mem (hsub1 g0 (Or.inl rfl))
          refine ⟨List.zipWith bxor cs_g0 cs_tail, ?_, fun z z' => ?_⟩
          · rw [zipWith_len_eq bxor cs_g0 cs_tail (Eq.trans hg0l htl.symm), hg0l]
          · change bxor (omegaPoly z z' g0) (evalXorList z z' rl1 rcs1) = _
            rw [evalXorList_bxor z z' g2 cs_g0 cs_tail hg0l htl, ← hg0e z z', ← hte z z']
  obtain ⟨c2, hl2, he2⟩ := hrec g1 c hcl hsub
  exact ⟨c2, hl2, fun z z' => Eq.trans (hce z z') (he2 z z')⟩

/-! ### 16-Dim Span Bound via `(X_v, 0)` and `(0, I_4)` -/

def zOfVec16 (v : List Bool) (u : Nat) : Bool :=
  if u < 16 then nthDef false v u else false

def zI4B (u : Nat) : Bool :=
  (u == 16) || (u == 21) || (u == 26) || (u == 31)

theorem omegaPoly_zVec16_zI4B (idx : Nat) (h : idx < 16) (v : List Bool) :
    omegaPoly (zOfVec16 v) zI4B (nthDef [] expectedList4 idx) = nthDef false v idx := by
  match idx with
  | 0 =>
    change omegaPoly (zOfVec16 v) zI4B (cPoly 0 0) = nthDef false v 0
    rw [omegaPoly_cPoly_lt4 (by omega) 0]; dsimp only [zOfVec16, zI4B]
    cases nthDef false v 0 <;> cases nthDef false v 1 <;> cases nthDef false v 2 <;> cases nthDef false v 3 <;> rfl
  | 1 =>
    change omegaPoly (zOfVec16 v) zI4B (cPoly 0 1) = nthDef false v 1
    rw [omegaPoly_cPoly_lt4 (by omega) 1]; dsimp only [zOfVec16, zI4B]
    cases nthDef false v 0 <;> cases nthDef false v 1 <;> cases nthDef false v 2 <;> cases nthDef false v 3 <;> rfl
  | 2 =>
    change omegaPoly (zOfVec16 v) zI4B (cPoly 0 2) = nthDef false v 2
    rw [omegaPoly_cPoly_lt4 (by omega) 2]; dsimp only [zOfVec16, zI4B]
    cases nthDef false v 0 <;> cases nthDef false v 1 <;> cases nthDef false v 2 <;> cases nthDef false v 3 <;> rfl
  | 3 =>
    change omegaPoly (zOfVec16 v) zI4B (cPoly 0 3) = nthDef false v 3
    rw [omegaPoly_cPoly_lt4 (by omega) 3]; dsimp only [zOfVec16, zI4B]
    cases nthDef false v 0 <;> cases nthDef false v 1 <;> cases nthDef false v 2 <;> cases nthDef false v 3 <;> rfl
  | 4 =>
    change omegaPoly (zOfVec16 v) zI4B (cPoly 1 0) = nthDef false v 4
    rw [omegaPoly_cPoly_lt4 (by omega) 0]; dsimp only [zOfVec16, zI4B]
    cases nthDef false v 4 <;> cases nthDef false v 5 <;> cases nthDef false v 6 <;> cases nthDef false v 7 <;> rfl
  | 5 =>
    change omegaPoly (zOfVec16 v) zI4B (cPoly 1 1) = nthDef false v 5
    rw [omegaPoly_cPoly_lt4 (by omega) 1]; dsimp only [zOfVec16, zI4B]
    cases nthDef false v 4 <;> cases nthDef false v 5 <;> cases nthDef false v 6 <;> cases nthDef false v 7 <;> rfl
  | 6 =>
    change omegaPoly (zOfVec16 v) zI4B (cPoly 1 2) = nthDef false v 6
    rw [omegaPoly_cPoly_lt4 (by omega) 2]; dsimp only [zOfVec16, zI4B]
    cases nthDef false v 4 <;> cases nthDef false v 5 <;> cases nthDef false v 6 <;> cases nthDef false v 7 <;> rfl
  | 7 =>
    change omegaPoly (zOfVec16 v) zI4B (cPoly 1 3) = nthDef false v 7
    rw [omegaPoly_cPoly_lt4 (by omega) 3]; dsimp only [zOfVec16, zI4B]
    cases nthDef false v 4 <;> cases nthDef false v 5 <;> cases nthDef false v 6 <;> cases nthDef false v 7 <;> rfl
  | 8 =>
    change omegaPoly (zOfVec16 v) zI4B (cPoly 2 0) = nthDef false v 8
    rw [omegaPoly_cPoly_lt4 (by omega) 0]; dsimp only [zOfVec16, zI4B]
    cases nthDef false v 8 <;> cases nthDef false v 9 <;> cases nthDef false v 10 <;> cases nthDef false v 11 <;> rfl
  | 9 =>
    change omegaPoly (zOfVec16 v) zI4B (cPoly 2 1) = nthDef false v 9
    rw [omegaPoly_cPoly_lt4 (by omega) 1]; dsimp only [zOfVec16, zI4B]
    cases nthDef false v 8 <;> cases nthDef false v 9 <;> cases nthDef false v 10 <;> cases nthDef false v 11 <;> rfl
  | 10 =>
    change omegaPoly (zOfVec16 v) zI4B (cPoly 2 2) = nthDef false v 10
    rw [omegaPoly_cPoly_lt4 (by omega) 2]; dsimp only [zOfVec16, zI4B]
    cases nthDef false v 8 <;> cases nthDef false v 9 <;> cases nthDef false v 10 <;> cases nthDef false v 11 <;> rfl
  | 11 =>
    change omegaPoly (zOfVec16 v) zI4B (cPoly 2 3) = nthDef false v 11
    rw [omegaPoly_cPoly_lt4 (by omega) 3]; dsimp only [zOfVec16, zI4B]
    cases nthDef false v 8 <;> cases nthDef false v 9 <;> cases nthDef false v 10 <;> cases nthDef false v 11 <;> rfl
  | 12 =>
    change omegaPoly (zOfVec16 v) zI4B (cPoly 3 0) = nthDef false v 12
    rw [omegaPoly_cPoly_lt4 (by omega) 0]; dsimp only [zOfVec16, zI4B]
    cases nthDef false v 12 <;> cases nthDef false v 13 <;> cases nthDef false v 14 <;> cases nthDef false v 15 <;> rfl
  | 13 =>
    change omegaPoly (zOfVec16 v) zI4B (cPoly 3 1) = nthDef false v 13
    rw [omegaPoly_cPoly_lt4 (by omega) 1]; dsimp only [zOfVec16, zI4B]
    cases nthDef false v 12 <;> cases nthDef false v 13 <;> cases nthDef false v 14 <;> cases nthDef false v 15 <;> rfl
  | 14 =>
    change omegaPoly (zOfVec16 v) zI4B (cPoly 3 2) = nthDef false v 14
    rw [omegaPoly_cPoly_lt4 (by omega) 2]; dsimp only [zOfVec16, zI4B]
    cases nthDef false v 12 <;> cases nthDef false v 13 <;> cases nthDef false v 14 <;> cases nthDef false v 15 <;> rfl
  | 15 =>
    change omegaPoly (zOfVec16 v) zI4B (cPoly 3 3) = nthDef false v 15
    rw [omegaPoly_cPoly_lt4 (by omega) 3]; dsimp only [zOfVec16, zI4B]
    cases nthDef false v 12 <;> cases nthDef false v 13 <;> cases nthDef false v 14 <;> cases nthDef false v 15 <;> rfl
  | _ + 16 => omega

def dotBool : List Bool → List Bool → Bool
  | [], _ => false
  | _, [] => false
  | c :: cs, b :: bs => bxor (if c then b else false) (dotBool cs bs)

theorem dotBool_evalXorList (z z' : Nat → Bool) (gen : List Poly) (coeffs : List Bool) :
    dotBool coeffs (gen.map (fun g => omegaPoly z z' g)) = evalXorList z z' gen coeffs := by
  induction gen generalizing coeffs with
  | nil =>
    cases coeffs <;> rfl
  | cons g gs ih =>
    cases coeffs with
    | nil => rfl
    | cons c cs =>
      change bxor (if c then omegaPoly z z' g else false) (dotBool cs (gs.map _)) = _
      rw [ih cs]
      rfl

def indices16 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

theorem mem_indices16_lt {i : Nat} (hi : InList i indices16) : i < 16 := by
  have hall : ∀ xs : List Nat, xs.all (fun x => decide (x < 16)) = true →
      ∀ y, InList y xs → y < 16 := by
    intro xs hxs y hy
    induction xs with
    | nil => cases hy
    | cons a rs ihr =>
      have ha := lt_16_of_decide (bool_and_left hxs)
      have hrs := bool_and_right hxs
      cases hy with
      | inl heq => rw [heq]; exact ha
      | inr hm => exact ihr hrs hm
  exact hall indices16 rfl i hi

theorem list16_ext {v : List Bool} (hv : v.length = 16) :
    indices16.map (fun idx => nthDef false v idx) = v := by
  cases v with | nil => cases hv | cons b0 v1 =>
  cases v1 with | nil => cases hv | cons b1 v2 =>
  cases v2 with | nil => cases hv | cons b2 v3 =>
  cases v3 with | nil => cases hv | cons b3 v4 =>
  cases v4 with | nil => cases hv | cons b4 v5 =>
  cases v5 with | nil => cases hv | cons b5 v6 =>
  cases v6 with | nil => cases hv | cons b6 v7 =>
  cases v7 with | nil => cases hv | cons b7 v8 =>
  cases v8 with | nil => cases hv | cons b8 v9 =>
  cases v9 with | nil => cases hv | cons b9 v10 =>
  cases v10 with | nil => cases hv | cons b10 v11 =>
  cases v11 with | nil => cases hv | cons b11 v12 =>
  cases v12 with | nil => cases hv | cons b12 v13 =>
  cases v13 with | nil => cases hv | cons b13 v14 =>
  cases v14 with | nil => cases hv | cons b14 v15 =>
  cases v15 with | nil => cases hv | cons b15 v16 =>
  cases v16 with
  | nil => rfl
  | cons _ _ => simp only [List.length_cons] at hv; omega

open Classical in
theorem gen_span_16_le {gen : List Poly}
    (hspan : ∀ idx, idx < 16 → InQuadSpan gen (nthDef [] expectedList4 idx)) :
    16 ≤ gen.length := by
  let getC : Nat → List Bool := fun idx =>
    if h : idx < 16 then Classical.choose (hspan idx h) else []
  let enc : List Bool → List Bool := fun v =>
    gen.map (fun g => omegaPoly (zOfVec16 v) zI4B g)
  let dec : List Bool → List Bool := fun bits =>
    indices16.map (fun idx => dotBool (getC idx) bits)
  apply inj_bvec_le 16 gen.length enc dec
  · intro _ _; exact map_len _ gen
  · intro v hv
    have hidx : ∀ idx, idx < 16 → dotBool (getC idx) (enc v) = nthDef false v idx := by
      intro idx hlt
      dsimp only [getC, enc]
      rw [dif_pos hlt]
      obtain ⟨_, hceval⟩ := Classical.choose_spec (hspan idx hlt)
      rw [dotBool_evalXorList, ← hceval]
      exact omegaPoly_zVec16_zI4B idx hlt v
    dsimp only [dec, indices16, List.map]
    rw [hidx 0 (by omega), hidx 1 (by omega), hidx 2 (by omega), hidx 3 (by omega),
        hidx 4 (by omega), hidx 5 (by omega), hidx 6 (by omega), hidx 7 (by omega),
        hidx 8 (by omega), hidx 9 (by omega), hidx 10 (by omega), hidx 11 (by omega),
        hidx 12 (by omega), hidx 13 (by omega), hidx 14 (by omega), hidx 15 (by omega)]
    exact list16_ext hv

theorem not_quadEq_outputs {i j : Nat} (hi : i < 16) (hj : j < 16) (hne : i ≠ j) :
    ¬ QuadEq (nthDef [] expectedList4 i) (nthDef [] expectedList4 j) := by
  intro heq
  have h1 := not_weight3_pair_out hi hj hne
  apply h1
  have h0 : (fun z z' => bxor (omegaPoly z z' (nthDef [] expectedList4 i))
      (omegaPoly z z' (nthDef [] expectedList4 j))) = (fun _ _ => false) := by
    funext z z'
    rw [heq z z', bxor_self]
  rw [h0]
  exact weight3Fun_zero

/-! ### Main `25 ≤ quadStack.length` Theorem -/

open Classical in
theorem quadStack_ge_25 {mulProds quadStack : List Poly}
    (hmul : ∀ m, InList m mulProds → IsRank2Fun (fun z z' => omegaPoly z z' m))
    (hgs : GoodStack mulProds quadStack)
    (hout : ∀ idx, idx < 16 → InPool mulProds quadStack (nthDef [] expectedList4 idx)) :
    25 ≤ quadStack.length := by
  obtain ⟨hlen_cs, hcg, hpool_cs⟩ := cleanStack_props mulProds quadStack hgs
  let cs := cleanStack mulProds quadStack
  change cs.length ≤ quadStack.length at hlen_cs
  change CleanGood mulProds cs at hcg
  obtain ⟨hnd_cs, heq_cs⟩ := cleanGood_nodup hcg
  have hout_cs : ∀ idx, idx < 16 → ∃ w, InList w cs ∧ QuadEq (nthDef [] expectedList4 idx) w := by
    intro idx hlt
    cases hpool_cs _ (hout idx hlt) with
    | inl hz =>
      exfalso
      apply not_weight3_single_out hlt
      have h0 : (fun z z' => omegaPoly z z' (nthDef [] expectedList4 idx)) = (fun _ _ => false) := by
        funext z z'; exact hz z z'
      rw [h0]; exact weight3Fun_zero
    | inr hmw =>
      cases hmw with
      | inl hm =>
        obtain ⟨m, hm_in, hcm⟩ := hm
        exfalso
        apply not_weight3_single_out hlt
        apply weight3Fun_of_rank2
        obtain ⟨l1, l2, hml⟩ := hmul m hm_in
        exact ⟨l1, l2, fun z z' => Eq.trans (hcm z z') (hml z z')⟩
      | inr hw => exact hw
  have hw2_not_out : ∀ p, Weight2 mulProds p → ¬ IsOutPoly p := by
    intro p hp2 ⟨idx, hlt, hp_eq⟩
    obtain ⟨pu, pv, hpu, hpv, hpuv⟩ := hp2
    apply not_weight3_single_out hlt
    exact weight3Fun_of_two_rank2 (isRank2_of_weight1 hmul hpu) (isRank2_of_weight1 hmul hpv)
      (fun z z' => Eq.trans ((hp_eq z z').symm) (hpuv z z'))
  -- Inductively partition `sub` into `(outs, w2, w3, outAlpha)`
  have hpart : ∀ sub : List Poly, CleanGood mulProds sub →
      ∃ (outs w2 w3 outAlpha : List Poly),
        outs.length + w2.length + w3.length = sub.length ∧
        NoDupList outs ∧
        NoDupList outAlpha ∧
        (∀ x, InList x outs ↔ (InList x sub ∧ IsOutPoly x)) ∧
        (∀ x, InList x w2 ↔ (InList x sub ∧ ¬ IsOutPoly x ∧ Weight2 mulProds x)) ∧
        (∀ x, InList x w3 ↔ (InList x sub ∧ ¬ IsOutPoly x ∧ ¬ Weight2 mulProds x)) ∧
        (∀ x, InList x outAlpha → InList x outs) ∧
        (sub ≠ [] → 1 ≤ w2.length) ∧
        (∀ a, InList a outAlpha → ∃ p w, Weight1 mulProds p ∧ InList w w3 ∧
          ∀ z z', omegaPoly z z' a = bxor (omegaPoly z z' p) (omegaPoly z z' w)) ∧
        (∀ x, InList x sub → InQuadSpan (w2 ++ w3 ++ outAlpha) x) := by
    intro sub
    induction sub with
    | nil =>
      intro _
      refine ⟨[], [], [], [], rfl, trivial, trivial,
        (fun _ => ⟨(fun h => by cases h), (fun ⟨h, _⟩ => by cases h)⟩),
        (fun _ => ⟨(fun h => by cases h), (fun ⟨h, _⟩ => by cases h)⟩),
        (fun _ => ⟨(fun h => by cases h), (fun ⟨h, _⟩ => by cases h)⟩),
        (fun _ h => by cases h),
        (fun h => False.elim (h rfl)),
        (fun _ h => by cases h),
        (fun _ h => by cases h)⟩
    | cons r older ih =>
      intro hcg_sub
      obtain ⟨hcg_old, hnot_r, u, v, hu_pool, hv_pool, hom_r⟩ := hcg_sub
      obtain ⟨outs, w2, w3, outAlpha, hsum, hnd_outs, hnd_alpha, houts_iff, hw2_iff, hw3_iff,
        halpha_sub, hne_w2, halpha_wit, hspan_old⟩ := ih hcg_old
      have hr_notin_old : ¬ InList r older := by
        intro hrin
        exact hnot_r (Or.inr (Or.inr ⟨r, hrin, fun _ _ => rfl⟩))
      -- Helper extracting Weight1 vs `older` representative from `InPool mulProds older`
      have pool_cases : ∀ q, InPool mulProds older q →
          Weight1 mulProds q ∨ (∃ w, InList w older ∧ QuadEq q w) := by
        intro q hqp
        cases hqp with
        | inl hz => exact Or.inl (Or.inl hz)
        | inr hmw =>
          cases hmw with
          | inl hm => exact Or.inl (Or.inr (Or.inl hm))
          | inr hw => exact Or.inr hw
      have hne_older_w2 : 1 ≤ (if ¬ IsOutPoly r ∧ Weight2 mulProds r then r :: w2 else w2).length := by
        cases older with
        | nil =>
          -- When `older = []`, `u` and `v` are both in `Weight1`, so `r` is in `Weight2` and not `IsOutPoly`!
          have hu1 : Weight1 mulProds u := by
            cases pool_cases u hu_pool with
            | inl h => exact h
            | inr hw => obtain ⟨_, hf, _⟩ := hw; cases hf
          have hv1 : Weight1 mulProds v := by
            cases pool_cases v hv_pool with
            | inl h => exact h
            | inr hw => obtain ⟨_, hf, _⟩ := hw; cases hf
          have hr_w2 : Weight2 mulProds r := ⟨u, v, hu1, hv1, hom_r⟩
          have hr_no : ¬ IsOutPoly r := hw2_not_out r hr_w2
          rw [if_pos ⟨hr_no, hr_w2⟩]
          simp only [List.length_cons]
          omega
        | cons a0 r0 =>
          have h1 := hne_w2 (fun h => by cases h)
          by_cases hc : ¬ IsOutPoly r ∧ Weight2 mulProds r
          · rw [if_pos hc]; simp only [List.length_cons]; omega
          · rw [if_neg hc]; exact h1
      -- Helper finding a `w3` witness when `IsOutPoly r` and one operand `p` is `Weight1` and other `q` is `InPool`
      have find_w3_of_w1 : ∀ p q, IsOutPoly r → Weight1 mulProds p → InPool mulProds older q →
          (∀ z z', omegaPoly z z' r = bxor (omegaPoly z z' p) (omegaPoly z z' q)) →
          ∃ w, InList w w3 ∧ ∀ z z', omegaPoly z z' r = bxor (omegaPoly z z' p) (omegaPoly z z' w) := by
        intro p q ⟨idx_r, hlt_r, hreq⟩ hp1 hq_pool hr_pq
        cases pool_cases q hq_pool with
        | inl hq1 =>
          exfalso
          exact hw2_not_out r ⟨p, q, hp1, hq1, hr_pq⟩ ⟨idx_r, hlt_r, hreq⟩
        | inr hqw =>
          obtain ⟨w, hw_old, hqw_eq⟩ := hqw
          have hr_pw : ∀ z z', omegaPoly z z' r = bxor (omegaPoly z z' p) (omegaPoly z z' w) := by
            intro z z'; rw [hr_pq z z', hqw_eq z z']
          have hw_not_w2 : ¬ Weight2 mulProds w := by
            intro hw2
            apply not_weight3_single_out hlt_r
            obtain ⟨f1, f2, f3, hf1, hf2, hf3, hpw3⟩ := weight3_of_w1_w2 hmul hp1 hw2
            exact ⟨f1, f2, f3, hf1, hf2, hf3, fun z z' =>
              Eq.trans ((hreq z z').symm) (Eq.trans (hr_pw z z') (hpw3 z z'))⟩
          have hw_not_out : ¬ IsOutPoly w := by
            intro ⟨idx_w, hlt_w, hweq⟩
            by_cases hij : idx_r = idx_w
            · rw [← hij] at hweq
              apply hnot_r
              exact Or.inr (Or.inr ⟨w, hw_old, fun z z' => Eq.trans (hreq z z') ((hweq z z').symm)⟩)
            · apply not_weight3_pair_out hlt_r hlt_w hij
              apply weight3Fun_of_rank2
              obtain ⟨l1, l2, hpl⟩ := isRank2_of_weight1 hmul hp1
              refine ⟨l1, l2, fun z z' => ?_⟩
              change bxor (omegaPoly z z' (nthDef [] expectedList4 idx_r)) (omegaPoly z z' (nthDef [] expectedList4 idx_w)) = _
              rw [← hreq z z', ← hweq z z', hr_pw z z', bxor_assoc, bxor_self, bxor_false_right]
              exact hpl z z'
          exact ⟨w, (hw3_iff w).mpr ⟨hw_old, hw_not_out, hw_not_w2⟩, hr_pw⟩
      by_cases hout_r : IsOutPoly r
      · by_cases htypeA : (Weight1 mulProds u ∨ Weight1 mulProds v)
        · -- `r` goes into `outs` AND `outAlpha`
          have hwit_r : ∃ p w, Weight1 mulProds p ∧ InList w w3 ∧
              ∀ z z', omegaPoly z z' r = bxor (omegaPoly z z' p) (omegaPoly z z' w) := by
            cases htypeA with
            | inl hu1 =>
              obtain ⟨w, hw, hrw⟩ := find_w3_of_w1 u v hout_r hu1 hv_pool hom_r
              exact ⟨u, w, hu1, hw, hrw⟩
            | inr hv1 =>
              obtain ⟨w, hw, hrw⟩ := find_w3_of_w1 v u hout_r hv1 hu_pool
                (fun z z' => Eq.trans (hom_r z z') (bxor_comm _ _))
              exact ⟨v, w, hv1, hw, hrw⟩
          have hsub_gen : ∀ g, InList g (w2 ++ w3 ++ outAlpha) → InList g (w2 ++ w3 ++ (r :: outAlpha)) := by
            intro g hg
            cases (inList_append_iff g (w2 ++ w3) outAlpha).mp hg with
            | inl hl => exact (inList_append_iff g (w2 ++ w3) (r :: outAlpha)).mpr (Or.inl hl)
            | inr hr => exact (inList_append_iff g (w2 ++ w3) (r :: outAlpha)).mpr (Or.inr (Or.inr hr))
          refine ⟨r :: outs, w2, w3, r :: outAlpha, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [List.length_cons]
            omega
          · refine ⟨fun y hy hyr => hr_notin_old (by rw [← hyr]; exact ((houts_iff y).mp hy).1), hnd_outs⟩
          · refine ⟨fun y hy hyr => hr_notin_old (by rw [← hyr]; exact ((houts_iff y).mp (halpha_sub y hy)).1), hnd_alpha⟩
          · intro x
            constructor
            · intro hx
              cases hx with
              | inl heq => rw [heq]; exact ⟨Or.inl rfl, hout_r⟩
              | inr hm =>
                obtain ⟨h1, h2⟩ := (houts_iff x).mp hm
                exact ⟨Or.inr h1, h2⟩
            · intro ⟨hx_sub, hx_out⟩
              cases hx_sub with
              | inl heq => exact Or.inl heq
              | inr hm => exact Or.inr ((houts_iff x).mpr ⟨hm, hx_out⟩)
          · intro x
            constructor
            · intro hx
              obtain ⟨h1, h2, h3⟩ := (hw2_iff x).mp hx
              exact ⟨Or.inr h1, h2, h3⟩
            · intro ⟨hx_sub, hno, hw2x⟩
              cases hx_sub with
              | inl heq => rw [heq] at hno; exact False.elim (hno hout_r)
              | inr hm => exact (hw2_iff x).mpr ⟨hm, hno, hw2x⟩
          · intro x
            constructor
            · intro hx
              obtain ⟨h1, h2, h3⟩ := (hw3_iff x).mp hx
              exact ⟨Or.inr h1, h2, h3⟩
            · intro ⟨hx_sub, hno, hnw2x⟩
              cases hx_sub with
              | inl heq => rw [heq] at hno; exact False.elim (hno hout_r)
              | inr hm => exact (hw3_iff x).mpr ⟨hm, hno, hnw2x⟩
          · intro x hx
            cases hx with
            | inl heq => exact Or.inl heq
            | inr hm => exact Or.inr (halpha_sub x hm)
          · intro _
            have hnw2_r : ¬ (¬ IsOutPoly r ∧ Weight2 mulProds r) := fun h => h.1 hout_r
            rw [if_neg hnw2_r] at hne_older_w2
            exact hne_older_w2
          · intro a ha
            cases ha with
            | inl heq => rw [heq]; exact hwit_r
            | inr hm => exact halpha_wit a hm
          · intro x hx
            cases hx with
            | inl heq =>
              rw [heq]
              exact inQuadSpan_mem ((inList_append_iff r (w2 ++ w3) (r :: outAlpha)).mpr (Or.inr (Or.inl rfl)))
            | inr hm => exact inQuadSpan_mono hsub_gen (hspan_old x hm)
        · -- `r` is an output NOT in `Type α`: neither `u` nor `v` is `Weight1`, so both lie in `older`!
          have hu_old : ∃ wu, InList wu older ∧ QuadEq u wu := by
            cases pool_cases u hu_pool with
            | inl hu1 => exact False.elim (htypeA (Or.inl hu1))
            | inr hw => exact hw
          have hv_old : ∃ wv, InList wv older ∧ QuadEq v wv := by
            cases pool_cases v hv_pool with
            | inl hv1 => exact False.elim (htypeA (Or.inr hv1))
            | inr hw => exact hw
          obtain ⟨wu, hwu_in, hwu_eq⟩ := hu_old
          obtain ⟨wv, hwv_in, hwv_eq⟩ := hv_old
          have hr_span : InQuadSpan (w2 ++ w3 ++ outAlpha) r :=
            inQuadSpan_add (inQuadSpan_quadEq hwu_eq (hspan_old wu hwu_in))
              (inQuadSpan_quadEq hwv_eq (hspan_old wv hwv_in)) hom_r
          refine ⟨r :: outs, w2, w3, outAlpha, ?_, ?_, hnd_alpha, ?_, ?_, ?_, ?_, ?_, halpha_wit, ?_⟩
          · simp only [List.length_cons]
            omega
          · refine ⟨fun y hy hyr => hr_notin_old (by rw [← hyr]; exact ((houts_iff y).mp hy).1), hnd_outs⟩
          · intro x
            constructor
            · intro hx
              cases hx with
              | inl heq => rw [heq]; exact ⟨Or.inl rfl, hout_r⟩
              | inr hm =>
                obtain ⟨h1, h2⟩ := (houts_iff x).mp hm
                exact ⟨Or.inr h1, h2⟩
            · intro ⟨hx_sub, hx_out⟩
              cases hx_sub with
              | inl heq => exact Or.inl heq
              | inr hm => exact Or.inr ((houts_iff x).mpr ⟨hm, hx_out⟩)
          · intro x
            constructor
            · intro hx
              obtain ⟨h1, h2, h3⟩ := (hw2_iff x).mp hx
              exact ⟨Or.inr h1, h2, h3⟩
            · intro ⟨hx_sub, hno, hw2x⟩
              cases hx_sub with
              | inl heq => rw [heq] at hno; exact False.elim (hno hout_r)
              | inr hm => exact (hw2_iff x).mpr ⟨hm, hno, hw2x⟩
          · intro x
            constructor
            · intro hx
              obtain ⟨h1, h2, h3⟩ := (hw3_iff x).mp hx
              exact ⟨Or.inr h1, h2, h3⟩
            · intro ⟨hx_sub, hno, hnw2x⟩
              cases hx_sub with
              | inl heq => rw [heq] at hno; exact False.elim (hno hout_r)
              | inr hm => exact (hw3_iff x).mpr ⟨hm, hno, hnw2x⟩
          · intro x hx
            exact Or.inr (halpha_sub x hx)
          · intro _
            have hnw2_r : ¬ (¬ IsOutPoly r ∧ Weight2 mulProds r) := fun h => h.1 hout_r
            rw [if_neg hnw2_r] at hne_older_w2
            exact hne_older_w2
          · intro x hx
            cases hx with
            | inl heq => rw [heq]; exact hr_span
            | inr hm => exact hspan_old x hm
      · -- `¬ IsOutPoly r`: `r` goes into `w2` or `w3`!
        by_cases hr_w2 : Weight2 mulProds r
        · have hsub_gen : ∀ g, InList g (w2 ++ w3 ++ outAlpha) → InList g ((r :: w2) ++ w3 ++ outAlpha) := by
            intro g hg
            cases (inList_append_iff g (w2 ++ w3) outAlpha).mp hg with
            | inl hl =>
              cases (inList_append_iff g w2 w3).mp hl with
              | inl h2 =>
                exact (inList_append_iff g ((r :: w2) ++ w3) outAlpha).mpr
                  (Or.inl ((inList_append_iff g (r :: w2) w3).mpr (Or.inl (Or.inr h2))))
              | inr h3 =>
                exact (inList_append_iff g ((r :: w2) ++ w3) outAlpha).mpr
                  (Or.inl ((inList_append_iff g (r :: w2) w3).mpr (Or.inr h3)))
            | inr ha =>
              exact (inList_append_iff g ((r :: w2) ++ w3) outAlpha).mpr (Or.inr ha)
          refine ⟨outs, r :: w2, w3, outAlpha, ?_, hnd_outs, hnd_alpha, ?_, ?_, ?_, halpha_sub, ?_, halpha_wit, ?_⟩
          · simp only [List.length_cons]
            omega
          · intro x
            constructor
            · intro hx
              obtain ⟨h1, h2⟩ := (houts_iff x).mp hx
              exact ⟨Or.inr h1, h2⟩
            · intro ⟨hx_sub, hx_out⟩
              cases hx_sub with
              | inl heq => rw [heq] at hx_out; exact False.elim (hout_r hx_out)
              | inr hm => exact (houts_iff x).mpr ⟨hm, hx_out⟩
          · intro x
            constructor
            · intro hx
              cases hx with
              | inl heq => rw [heq]; exact ⟨Or.inl rfl, hout_r, hr_w2⟩
              | inr hm =>
                obtain ⟨h1, h2, h3⟩ := (hw2_iff x).mp hm
                exact ⟨Or.inr h1, h2, h3⟩
            · intro ⟨hx_sub, hno, hw2x⟩
              cases hx_sub with
              | inl heq => exact Or.inl heq
              | inr hm => exact Or.inr ((hw2_iff x).mpr ⟨hm, hno, hw2x⟩)
          · intro x
            constructor
            · intro hx
              obtain ⟨h1, h2, h3⟩ := (hw3_iff x).mp hx
              exact ⟨Or.inr h1, h2, h3⟩
            · intro ⟨hx_sub, hno, hnw2x⟩
              cases hx_sub with
              | inl heq => rw [heq] at hnw2x; exact False.elim (hnw2x hr_w2)
              | inr hm => exact (hw3_iff x).mpr ⟨hm, hno, hnw2x⟩
          · intro _
            rw [if_pos ⟨hout_r, hr_w2⟩] at hne_older_w2
            exact hne_older_w2
          · intro x hx
            cases hx with
            | inl heq =>
              rw [heq]
              exact inQuadSpan_mem ((inList_append_iff r ((r :: w2) ++ w3) outAlpha).mpr
                (Or.inl ((inList_append_iff r (r :: w2) w3).mpr (Or.inl (Or.inl rfl)))))
            | inr hm => exact inQuadSpan_mono hsub_gen (hspan_old x hm)
        · -- `r` goes into `w3`!
          have hsub_gen : ∀ g, InList g (w2 ++ w3 ++ outAlpha) → InList g (w2 ++ (r :: w3) ++ outAlpha) := by
            intro g hg
            cases (inList_append_iff g (w2 ++ w3) outAlpha).mp hg with
            | inl hl =>
              cases (inList_append_iff g w2 w3).mp hl with
              | inl h2 =>
                exact (inList_append_iff g (w2 ++ (r :: w3)) outAlpha).mpr
                  (Or.inl ((inList_append_iff g w2 (r :: w3)).mpr (Or.inl h2)))
              | inr h3 =>
                exact (inList_append_iff g (w2 ++ (r :: w3)) outAlpha).mpr
                  (Or.inl ((inList_append_iff g w2 (r :: w3)).mpr (Or.inr (Or.inr h3))))
            | inr ha =>
              exact (inList_append_iff g (w2 ++ (r :: w3)) outAlpha).mpr (Or.inr ha)
          refine ⟨outs, w2, r :: w3, outAlpha, ?_, hnd_outs, hnd_alpha, ?_, ?_, ?_, halpha_sub, ?_, ?_, ?_⟩
          · simp only [List.length_cons]
            omega
          · intro x
            constructor
            · intro hx
              obtain ⟨h1, h2⟩ := (houts_iff x).mp hx
              exact ⟨Or.inr h1, h2⟩
            · intro ⟨hx_sub, hx_out⟩
              cases hx_sub with
              | inl heq => rw [heq] at hx_out; exact False.elim (hout_r hx_out)
              | inr hm => exact (houts_iff x).mpr ⟨hm, hx_out⟩
          · intro x
            constructor
            · intro hx
              obtain ⟨h1, h2, h3⟩ := (hw2_iff x).mp hx
              exact ⟨Or.inr h1, h2, h3⟩
            · intro ⟨hx_sub, hno, hw2x⟩
              cases hx_sub with
              | inl heq => rw [heq] at hw2x; exact False.elim (hr_w2 hw2x)
              | inr hm => exact (hw2_iff x).mpr ⟨hm, hno, hw2x⟩
          · intro x
            constructor
            · intro hx
              cases hx with
              | inl heq => rw [heq]; exact ⟨Or.inl rfl, hout_r, hr_w2⟩
              | inr hm =>
                obtain ⟨h1, h2, h3⟩ := (hw3_iff x).mp hm
                exact ⟨Or.inr h1, h2, h3⟩
            · intro ⟨hx_sub, hno, hnw2x⟩
              cases hx_sub with
              | inl heq => exact Or.inl heq
              | inr hm => exact Or.inr ((hw3_iff x).mpr ⟨hm, hno, hnw2x⟩)
          · intro _
            have hnw2_r : ¬ (¬ IsOutPoly r ∧ Weight2 mulProds r) := fun h => hr_w2 h.2
            rw [if_neg hnw2_r] at hne_older_w2
            exact hne_older_w2
          · intro a ha
            obtain ⟨p, w, hp1, hw, hapw⟩ := halpha_wit a ha
            exact ⟨p, w, hp1, Or.inr hw, hapw⟩
          · intro x hx
            cases hx with
            | inl heq =>
              rw [heq]
              exact inQuadSpan_mem ((inList_append_iff r (w2 ++ (r :: w3)) outAlpha).mpr
                (Or.inl ((inList_append_iff r w2 (r :: w3)).mpr (Or.inr (Or.inl rfl)))))
            | inr hm => exact inQuadSpan_mono hsub_gen (hspan_old x hm)
  obtain ⟨outs, w2, w3, outAlpha, hsum, hnd_outs, hnd_alpha, houts_iff, hw2_iff, hw3_iff,
    halpha_sub, hne_w2, halpha_wit, hspan_cs⟩ := hpart cs hcg
  -- 1) `16 ≤ outs.length` because all 16 outputs map injectively into `outs`
  let outRep : Nat → Poly := fun idx =>
    if h : idx < 16 then Classical.choose (hout_cs idx h) else []
  have h16_outs : 16 ≤ outs.length := by
    have hmap_nd : NoDupList (indices16.map outRep) := by
      apply nodup_map_of_injOn outRep
      · exact allDistinct_to_NoDupN (by rfl : allDistinct indices16 = true)
      · intro i j hi hj hrep_eq
        have hi_lt : i < 16 := mem_indices16_lt hi
        have hj_lt : j < 16 := mem_indices16_lt hj
        dsimp only [outRep] at hrep_eq
        rw [dif_pos hi_lt, dif_pos hj_lt] at hrep_eq
        obtain ⟨_, hqi⟩ := Classical.choose_spec (hout_cs i hi_lt)
        obtain ⟨_, hqj⟩ := Classical.choose_spec (hout_cs j hj_lt)
        by_cases hij : i = j
        · exact hij
        · exfalso
          apply not_quadEq_outputs hi_lt hj_lt hij
          intro z z'
          rw [hqi z z', hqj z z', hrep_eq]
    have hsub_outs : ∀ q, InList q (indices16.map outRep) → InList q outs := by
      intro q hq
      obtain ⟨idx, hidx_in, hq_eq⟩ := (inList_map_iff outRep indices16 q).mp hq
      have hidx_lt : idx < 16 := mem_indices16_lt hidx_in
      rw [← hq_eq]
      dsimp only [outRep]
      rw [dif_pos hidx_lt]
      obtain ⟨hw_cs, hcw_eq⟩ := Classical.choose_spec (hout_cs idx hidx_lt)
      exact (houts_iff _).mpr ⟨hw_cs, idx, hidx_lt, fun z z' => (hcw_eq z z').symm⟩
    have hlen_le := length_le_of_subset_nodup hmap_nd hsub_outs
    rw [map_len] at hlen_le
    exact hlen_le
  -- 2) `cs ≠ []`, hence `1 ≤ w2.length`
  have hcs_ne : cs ≠ [] := by
    intro hnil
    have h0 : cs.length = 0 := by rw [hnil]; rfl
    omega
  have hw2_ge1 : 1 ≤ w2.length := hne_w2 hcs_ne
  -- 3) `outAlpha.length ≤ w3.length` via injective witness map into `w3`
  let witW3 : Poly → Poly := fun a =>
    if ha : InList a outAlpha then
      Classical.choose (Classical.choose_spec (halpha_wit a ha))
    else []
  have halpha_le_w3 : outAlpha.length ≤ w3.length := by
    have hnd_map : NoDupList (outAlpha.map witW3) := by
      apply nodup_map_of_injOn witW3 hnd_alpha
      intro a1 a2 ha1 ha2 hw12
      dsimp only [witW3] at hw12
      rw [dif_pos ha1, dif_pos ha2] at hw12
      let p1 := Classical.choose (halpha_wit a1 ha1)
      let p2 := Classical.choose (halpha_wit a2 ha2)
      obtain ⟨hp1, _, ha1_eq⟩ := Classical.choose_spec (Classical.choose_spec (halpha_wit a1 ha1))
      obtain ⟨hp2, _, ha2_eq⟩ := Classical.choose_spec (Classical.choose_spec (halpha_wit a2 ha2))
      obtain ⟨ha1_cs, ⟨i1, hi1, hq1⟩⟩ := (houts_iff a1).mp (halpha_sub a1 ha1)
      obtain ⟨ha2_cs, ⟨i2, hi2, hq2⟩⟩ := (houts_iff a2).mp (halpha_sub a2 ha2)
      by_cases hi12 : i1 = i2
      · apply heq_cs a1 a2 ha1_cs ha2_cs
        intro z z'
        rw [hq1 z z', hq2 z z', hi12]
      · exfalso
        apply not_weight3_pair_out hi1 hi2 hi12
        refine weight3Fun_of_two_rank2 (isRank2_of_weight1 hmul hp1) (isRank2_of_weight1 hmul hp2) ?_
        intro z z'
        rw [← hq1 z z', ← hq2 z z', ha1_eq z z', ha2_eq z z', hw12]
        generalize omegaPoly z z' p1 = b1
        generalize omegaPoly z z' p2 = b2
        generalize omegaPoly z z' (Classical.choose (Classical.choose_spec (halpha_wit a2 ha2))) = bw
        cases b1 <;> cases b2 <;> cases bw <;> rfl
    have hsub_w3 : ∀ y, InList y (outAlpha.map witW3) → InList y w3 := by
      intro y hy
      obtain ⟨a, ha, hya⟩ := (inList_map_iff witW3 outAlpha y).mp hy
      rw [← hya]
      dsimp only [witW3]
      rw [dif_pos ha]
      exact (Classical.choose_spec (Classical.choose_spec (halpha_wit a ha))).2.1
    have hle := length_le_of_subset_nodup hnd_map hsub_w3
    rw [map_len] at hle
    exact hle
  -- 4) `16 ≤ (w2 ++ w3 ++ outAlpha).length = w2.length + w3.length + outAlpha.length`
  have h16_gen : 16 ≤ (w2 ++ w3 ++ outAlpha).length := by
    apply gen_span_16_le
    intro idx hlt
    obtain ⟨w, hw_cs, hcw_eq⟩ := hout_cs idx hlt
    exact inQuadSpan_quadEq hcw_eq (hspan_cs w hw_cs)
  have hlen_app : ∀ (l1 l2 : List Poly), (l1 ++ l2).length = l1.length + l2.length := by
    intro l1 l2
    induction l1 with
    | nil => simp only [List.nil_append, List.length_nil]; omega
    | cons _ r1 ihr =>
      simp only [List.cons_append, List.length_cons]
      rw [ihr]; omega
  rw [hlen_app (w2 ++ w3) outAlpha, hlen_app w2 w3] at h16_gen
  omega

end Matmul4x4.Proofs.QuadAddBound
