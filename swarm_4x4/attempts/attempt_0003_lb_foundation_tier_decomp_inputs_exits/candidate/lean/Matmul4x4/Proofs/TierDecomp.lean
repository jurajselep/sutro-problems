import Matmul4x4.Locked.Spec

namespace Matmul4x4.Proofs.TierDecomp

open Matmul4x4.Spec

/-!
  Reusable Address-Cost, Abel Tier Decomposition, and Distinct-Address Cost Injection Lemmas.
  Pure Lean 4 kernel proofs only (no `sorry`, no custom `axiom`, no `native_decide`).
-/

theorem ceilSqrtAux_ge : (fuel a t : Nat) → t ≤ ceilSqrtAux fuel a t
  | 0, _, _ => by
    unfold ceilSqrtAux
    omega
  | fuel + 1, a, t => by
    unfold ceilSqrtAux
    split
    · omega
    · have ih := ceilSqrtAux_ge fuel a (t + 1)
      omega

theorem ceilSqrtAux_mono (a b : Nat) (hab : a ≤ b) :
    (fuel1 fuel2 t : Nat) → fuel1 ≤ fuel2 →
    ceilSqrtAux fuel1 a t ≤ ceilSqrtAux fuel2 b t
  | 0, fuel2, t, _ => ceilSqrtAux_ge fuel2 b t
  | _ + 1, 0, _, hf => by omega
  | fuel1 + 1, fuel2 + 1, t, hf => by
    simp only [ceilSqrtAux]
    split
    · split
      · omega
      · have h := ceilSqrtAux_ge fuel2 b (t + 1)
        omega
    · split
      · omega
      · exact ceilSqrtAux_mono a b hab fuel1 fuel2 (t + 1) (by omega)

theorem addrCost_ge_one (a : Nat) : 1 ≤ addrCost a :=
  ceilSqrtAux_ge a a 1

theorem addrCost_mono {a b : Nat} (hab : a ≤ b) : addrCost a ≤ addrCost b :=
  ceilSqrtAux_mono a b hab a b 1 hab

theorem addrCost_1  : addrCost 1  = 1 := rfl
theorem addrCost_2  : addrCost 2  = 2 := rfl
theorem addrCost_5  : addrCost 5  = 3 := rfl
theorem addrCost_10 : addrCost 10 = 4 := rfl
theorem addrCost_17 : addrCost 17 = 5 := rfl
theorem addrCost_26 : addrCost 26 = 6 := rfl
theorem addrCost_37 : addrCost 37 = 7 := rfl

/-- Pointwise Abel tier indicator sum across scratchpads S ∈ {0, 1, 4, 9, 16, 25, 36}. -/
def tierPointScore (a : Nat) : Nat :=
  (if 0 < a then 1 else 0) +
  (if 1 < a then 1 else 0) +
  (if 4 < a then 1 else 0) +
  (if 9 < a then 1 else 0) +
  (if 16 < a then 1 else 0) +
  (if 25 < a then 1 else 0) +
  (if 36 < a then 1 else 0)

theorem ite_le_one (p : Prop) [Decidable p] : (if p then 1 else 0) ≤ 1 := by
  split <;> omega

theorem ite_eq_zero_of_not {p : Prop} [Decidable p] (hp : ¬ p) : (if p then 1 else 0) = 0 := by
  split
  · next h => exact absurd h hp
  · rfl

theorem tierPointScore_le_addrCost (a : Nat) : tierPointScore a ≤ addrCost a := by
  unfold tierPointScore
  have b0  := ite_le_one (0 < a)
  have b1  := ite_le_one (1 < a)
  have b4  := ite_le_one (4 < a)
  have b9  := ite_le_one (9 < a)
  have b16 := ite_le_one (16 < a)
  have b25 := ite_le_one (25 < a)
  have b36 := ite_le_one (36 < a)
  if h0 : a = 0 then
    have z0  := ite_eq_zero_of_not (p := 0 < a)  (by omega)
    have z1  := ite_eq_zero_of_not (p := 1 < a)  (by omega)
    have z4  := ite_eq_zero_of_not (p := 4 < a)  (by omega)
    have z9  := ite_eq_zero_of_not (p := 9 < a)  (by omega)
    have z16 := ite_eq_zero_of_not (p := 16 < a) (by omega)
    have z25 := ite_eq_zero_of_not (p := 25 < a) (by omega)
    have z36 := ite_eq_zero_of_not (p := 36 < a) (by omega)
    omega
  else if h1 : a ≤ 1 then
    have z1  := ite_eq_zero_of_not (p := 1 < a)  (by omega)
    have z4  := ite_eq_zero_of_not (p := 4 < a)  (by omega)
    have z9  := ite_eq_zero_of_not (p := 9 < a)  (by omega)
    have z16 := ite_eq_zero_of_not (p := 16 < a) (by omega)
    have z25 := ite_eq_zero_of_not (p := 25 < a) (by omega)
    have z36 := ite_eq_zero_of_not (p := 36 < a) (by omega)
    have hm  := addrCost_mono (a := 1) (b := a) (by omega)
    have hv  := addrCost_1
    omega
  else if h4 : a ≤ 4 then
    have z4  := ite_eq_zero_of_not (p := 4 < a)  (by omega)
    have z9  := ite_eq_zero_of_not (p := 9 < a)  (by omega)
    have z16 := ite_eq_zero_of_not (p := 16 < a) (by omega)
    have z25 := ite_eq_zero_of_not (p := 25 < a) (by omega)
    have z36 := ite_eq_zero_of_not (p := 36 < a) (by omega)
    have hm  := addrCost_mono (a := 2) (b := a) (by omega)
    have hv  := addrCost_2
    omega
  else if h9 : a ≤ 9 then
    have z9  := ite_eq_zero_of_not (p := 9 < a)  (by omega)
    have z16 := ite_eq_zero_of_not (p := 16 < a) (by omega)
    have z25 := ite_eq_zero_of_not (p := 25 < a) (by omega)
    have z36 := ite_eq_zero_of_not (p := 36 < a) (by omega)
    have hm  := addrCost_mono (a := 5) (b := a) (by omega)
    have hv  := addrCost_5
    omega
  else if h16 : a ≤ 16 then
    have z16 := ite_eq_zero_of_not (p := 16 < a) (by omega)
    have z25 := ite_eq_zero_of_not (p := 25 < a) (by omega)
    have z36 := ite_eq_zero_of_not (p := 36 < a) (by omega)
    have hm  := addrCost_mono (a := 10) (b := a) (by omega)
    have hv  := addrCost_10
    omega
  else if h25 : a ≤ 25 then
    have z25 := ite_eq_zero_of_not (p := 25 < a) (by omega)
    have z36 := ite_eq_zero_of_not (p := 36 < a) (by omega)
    have hm  := addrCost_mono (a := 17) (b := a) (by omega)
    have hv  := addrCost_17
    omega
  else if h36 : a ≤ 36 then
    have z36 := ite_eq_zero_of_not (p := 36 < a) (by omega)
    have hm  := addrCost_mono (a := 26) (b := a) (by omega)
    have hv  := addrCost_26
    omega
  else
    have hm  := addrCost_mono (a := 37) (b := a) (by omega)
    have hv  := addrCost_37
    omega

/-- Structural sum of `addrCost` over a list of addresses. -/
def sumAddrCost : List Nat → Nat
  | [] => 0
  | a :: as => addrCost a + sumAddrCost as

theorem sumAddrCost_append :
    (xs ys : List Nat) → sumAddrCost (xs ++ ys) = sumAddrCost xs + sumAddrCost ys
  | [], ys => by
    change sumAddrCost ys = 0 + sumAddrCost ys
    omega
  | x :: xs, ys => by
    change addrCost x + sumAddrCost (xs ++ ys) = (addrCost x + sumAddrCost xs) + sumAddrCost ys
    have ih := sumAddrCost_append xs ys
    omega

theorem foldl_addrCost_eq :
    (as : List Nat) → (init : Nat) →
    as.foldl (fun acc a => acc + addrCost a) init = init + sumAddrCost as
  | [], init => by
    change init = init + 0
    omega
  | a :: as, init => by
    change as.foldl (fun acc x => acc + addrCost x) (init + addrCost a) =
      init + (addrCost a + sumAddrCost as)
    have ih := foldl_addrCost_eq as (init + addrCost a)
    omega

theorem sumAddrCost_ge_length : (as : List Nat) → as.length ≤ sumAddrCost as
  | [] => by
    simp only [List.length, sumAddrCost]
    omega
  | a :: as => by
    simp only [List.length, sumAddrCost]
    have h1 := addrCost_ge_one a
    have ih := sumAddrCost_ge_length as
    omega

/-- Count of read addresses strictly exceeding scratchpad capacity `s`. -/
def countGt (s : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => (if s < a then 1 else 0) + countGt s as

/-- Reusable Abel tier decomposition lower bound on any list of read addresses. -/
theorem tier_sum_le_sumAddrCost :
    (as : List Nat) →
    countGt 0 as + countGt 1 as + countGt 4 as + countGt 9 as +
      countGt 16 as + countGt 25 as + countGt 36 as ≤ sumAddrCost as
  | [] => by
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 ≤ 0
    omega
  | a :: as => by
    simp only [countGt, sumAddrCost]
    have ha := tierPointScore_le_addrCost a
    unfold tierPointScore at ha
    have ih := tier_sum_le_sumAddrCost as
    omega

/-! ### Self-Contained Membership, Distinctness, Sorting, and Multiset Injection -/

def MemNat (x : Nat) : List Nat → Prop
  | [] => False
  | y :: ys => x = y ∨ MemNat x ys

def NoDupNat : List Nat → Prop
  | [] => True
  | x :: xs => ¬ MemNat x xs ∧ NoDupNat xs

def AllGe (m : Nat) : List Nat → Prop
  | [] => True
  | x :: xs => m ≤ x ∧ AllGe m xs

theorem allGe_append (m : Nat) :
    (xs ys : List Nat) → AllGe m xs → AllGe m ys → AllGe m (xs ++ ys)
  | [], _, _, hys => hys
  | _ :: xs, ys, ⟨hx, hxs⟩, hys => ⟨hx, allGe_append m xs ys hxs hys⟩

theorem allGe_memNat (m x : Nat) :
    (xs : List Nat) → AllGe m xs → MemNat x xs → m ≤ x
  | [], _, hmem => False.elim hmem
  | y :: ys, ⟨hy, hys⟩, hmem => by
    cases hmem with
    | inl hxy => omega
    | inr hin => exact allGe_memNat m x ys hys hin

theorem nat_beq_iff : (a b : Nat) → ((a == b) = true ↔ a = b)
  | 0, 0 => ⟨fun _ => rfl, fun _ => rfl⟩
  | 0, _ + 1 => ⟨fun h => (by cases h), fun h => (by omega)⟩
  | _ + 1, 0 => ⟨fun h => (by cases h), fun h => (by omega)⟩
  | a + 1, b + 1 => by
    change (a == b) = true ↔ a + 1 = b + 1
    have ih := nat_beq_iff a b
    exact ⟨fun h => (by have := ih.mp h; omega), fun h => ih.mpr (by omega)⟩

theorem memNat_or_not (x : Nat) : (xs : List Nat) → MemNat x xs ∨ ¬ MemNat x xs
  | [] => Or.inr (fun h => h)
  | y :: ys => by
    have ⟨b0, hxy⟩ : ∃ b0, (x == y) = b0 := ⟨_, rfl⟩
    cases b0 with
    | false =>
      have hne : x ≠ y := fun heq => by
        have ht := (nat_beq_iff x y).mpr heq
        rw [hxy] at ht
        cases ht
      cases memNat_or_not x ys with
      | inl hm => exact Or.inl (Or.inr hm)
      | inr hnm =>
        exact Or.inr (fun h => match h with
          | Or.inl heq => hne heq
          | Or.inr hm => hnm hm)
    | true => exact Or.inl (Or.inl ((nat_beq_iff x y).mp hxy))

def insNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insNat x ys

def sortNat : List Nat → List Nat
  | [] => []
  | x :: xs => insNat x (sortNat xs)

theorem sumAddrCost_insNat (x : Nat) :
    (ys : List Nat) → sumAddrCost (insNat x ys) = addrCost x + sumAddrCost ys
  | [] => rfl
  | y :: ys => by
    simp only [insNat]
    split
    · rfl
    · simp only [sumAddrCost]
      have ih := sumAddrCost_insNat x ys
      omega

theorem sumAddrCost_sortNat : (xs : List Nat) → sumAddrCost (sortNat xs) = sumAddrCost xs
  | [] => rfl
  | x :: xs => by
    simp only [sortNat, sumAddrCost]
    have h1 := sumAddrCost_insNat x (sortNat xs)
    have ih := sumAddrCost_sortNat xs
    omega

theorem length_insNat (x : Nat) : (ys : List Nat) → (insNat x ys).length = ys.length + 1
  | [] => rfl
  | y :: ys => by
    simp only [insNat]
    split
    · rfl
    · simp only [List.length]
      have ih := length_insNat x ys
      omega

theorem length_sortNat : (xs : List Nat) → (sortNat xs).length = xs.length
  | [] => rfl
  | x :: xs => by
    simp only [sortNat, List.length]
    have h1 := length_insNat x (sortNat xs)
    have ih := length_sortNat xs
    omega

theorem memNat_insNat (z x : Nat) :
    (ys : List Nat) → (MemNat z (insNat x ys) ↔ z = x ∨ MemNat z ys)
  | [] => Iff.rfl
  | y :: ys => by
    simp only [insNat]
    split
    · exact Iff.rfl
    · simp only [MemNat]
      have ih := memNat_insNat z x ys
      exact ⟨
        fun h => match h with
          | Or.inl hy => Or.inr (Or.inl hy)
          | Or.inr hrest => match ih.mp hrest with
            | Or.inl hx => Or.inl hx
            | Or.inr hys => Or.inr (Or.inr hys),
        fun h => match h with
          | Or.inl hx => Or.inr (ih.mpr (Or.inl hx))
          | Or.inr (Or.inl hy) => Or.inl hy
          | Or.inr (Or.inr hys) => Or.inr (ih.mpr (Or.inr hys))
      ⟩

theorem memNat_sortNat (z : Nat) : (xs : List Nat) → (MemNat z (sortNat xs) ↔ MemNat z xs)
  | [] => Iff.rfl
  | x :: xs => by
    simp only [sortNat, MemNat]
    have h1 := memNat_insNat z x (sortNat xs)
    have ih := memNat_sortNat z xs
    exact ⟨
      fun h => match h1.mp h with
        | Or.inl hx => Or.inl hx
        | Or.inr hs => Or.inr (ih.mp hs),
      fun h => match h with
        | Or.inl hx => h1.mpr (Or.inl hx)
        | Or.inr hxs => h1.mpr (Or.inr (ih.mpr hxs))
    ⟩

def StrictIncFrom (m : Nat) : List Nat → Prop
  | [] => True
  | x :: xs => m ≤ x ∧ StrictIncFrom (x + 1) xs

theorem strictIncFrom_insNat (x : Nat) :
    (ys : List Nat) → (m : Nat) → m ≤ x → StrictIncFrom m ys → ¬ MemNat x ys →
    StrictIncFrom m (insNat x ys)
  | [], m, hmx, _, _ => ⟨hmx, True.intro⟩
  | y :: ys, m, hmx, ⟨hmy, hys⟩, hnmem => by
    have hxy_ne : x ≠ y := fun heq => hnmem (Or.inl heq)
    have hnmem_ys : ¬ MemNat x ys := fun hm => hnmem (Or.inr hm)
    simp only [insNat]
    split
    · exact ⟨hmx, ⟨(by omega), hys⟩⟩
    · exact ⟨hmy, strictIncFrom_insNat x ys (y + 1) (by omega) hys hnmem_ys⟩

theorem strictIncFrom_sortNat :
    (xs : List Nat) → (m : Nat) → AllGe m xs → NoDupNat xs → StrictIncFrom m (sortNat xs)
  | [], _, _, _ => True.intro
  | x :: xs, m, ⟨hmx, hmxs⟩, ⟨hnmem, hnd⟩ => by
    simp only [sortNat]
    have ih := strictIncFrom_sortNat xs m hmxs hnd
    have hnmem' : ¬ MemNat x (sortNat xs) := fun h => hnmem ((memNat_sortNat x xs).mp h)
    exact strictIncFrom_insNat x (sortNat xs) m hmx ih hnmem'

/-- Sum of `addrCost` over consecutive addresses `m, m + 1, ..., m + k - 1`. -/
def seqCost (m : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => addrCost m + seqCost (m + 1) k

theorem seqCost_mono_start : (k m1 m2 : Nat) → m1 ≤ m2 → seqCost m1 k ≤ seqCost m2 k
  | 0, _, _, _ => by
    simp only [seqCost]
    omega
  | k + 1, m1, m2, hm => by
    simp only [seqCost]
    have h1 := addrCost_mono hm
    have ih := seqCost_mono_start k (m1 + 1) (m2 + 1) (by omega)
    omega

theorem seqCost_le_sumAddrCost :
    (ys : List Nat) → (m : Nat) → StrictIncFrom m ys → seqCost m ys.length ≤ sumAddrCost ys
  | [], _, _ => by
    simp only [List.length, seqCost, sumAddrCost]
    omega
  | y :: ys, m, ⟨hmy, hys⟩ => by
    simp only [List.length, seqCost, sumAddrCost]
    have h1 := addrCost_mono hmy
    have h2 := seqCost_mono_start ys.length (m + 1) (y + 1) (by omega)
    have ih := seqCost_le_sumAddrCost ys (y + 1) hys
    omega

/-- Reusable theorem: any duplicate-free list of positive addresses pays at least `seqCost 1 L.length`. -/
theorem distinct_pos_cost_ge (xs : List Nat) (hpos : AllGe 1 xs) (hnd : NoDupNat xs) :
    seqCost 1 xs.length ≤ sumAddrCost xs := by
  have hsort := strictIncFrom_sortNat xs 1 hpos hnd
  have hle := seqCost_le_sumAddrCost (sortNat xs) 1 hsort
  rw [length_sortNat xs, sumAddrCost_sortNat xs] at hle
  exact hle

/-- Remove one occurrence of `x` from `R`. -/
def removeOne (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if x == y then ys else y :: removeOne x ys

/-- Remove one occurrence of each element in `S` from `R`. -/
def removeList : List Nat → List Nat → List Nat
  | [], R => R
  | x :: xs, R => removeList xs (removeOne x R)

theorem sumAddrCost_removeOne (x : Nat) :
    (R : List Nat) → MemNat x R → addrCost x + sumAddrCost (removeOne x R) = sumAddrCost R
  | [], h => False.elim h
  | y :: ys, h => by
    simp only [removeOne]
    split
    · next hxy =>
      have heq : x = y := (nat_beq_iff x y).mp hxy
      rw [heq]
      rfl
    · next hxy =>
      have hne : x ≠ y := fun heq => hxy ((nat_beq_iff x y).mpr heq)
      cases h with
      | inl heq => exact absurd heq hne
      | inr hmem =>
        simp only [sumAddrCost]
        have ih := sumAddrCost_removeOne x ys hmem
        omega

theorem length_removeOne (x : Nat) :
    (R : List Nat) → MemNat x R → (removeOne x R).length + 1 = R.length
  | [], h => False.elim h
  | y :: ys, h => by
    simp only [removeOne]
    split
    · rfl
    · next hxy =>
      have hne : x ≠ y := fun heq => hxy ((nat_beq_iff x y).mpr heq)
      cases h with
      | inl heq => exact absurd heq hne
      | inr hmem =>
        simp only [List.length]
        have ih := length_removeOne x ys hmem
        omega

theorem memNat_removeOne_of_ne (z x : Nat) (hne : z ≠ x) :
    (R : List Nat) → MemNat z R → MemNat z (removeOne x R)
  | [], h => False.elim h
  | y :: ys, h => by
    simp only [removeOne]
    split
    · next hxy =>
      have heq : x = y := (nat_beq_iff x y).mp hxy
      cases h with
      | inl hzy => exact absurd (Eq.trans hzy (Eq.symm heq)) hne
      | inr hmem => exact hmem
    · cases h with
      | inl hzy => exact Or.inl hzy
      | inr hmem => exact Or.inr (memNat_removeOne_of_ne z x hne ys hmem)

/-- Reusable multiset-injection decomposition: removing a duplicate-free subset `S` from `R`
    partitions `sumAddrCost R` into `sumAddrCost S + sumAddrCost (removeList S R)`. -/
theorem sumAddrCost_removeList :
    (S R : List Nat) → NoDupNat S → (∀ z, MemNat z S → MemNat z R) →
    sumAddrCost S + sumAddrCost (removeList S R) = sumAddrCost R ∧
    (removeList S R).length + S.length = R.length
  | [], R, _, _ => by
    simp only [removeList, sumAddrCost, List.length]
    omega
  | x :: xs, R, ⟨hnmem, hnd⟩, hsub => by
    simp only [removeList, sumAddrCost, List.length]
    have hxR : MemNat x R := hsub x (Or.inl rfl)
    have hsum1 := sumAddrCost_removeOne x R hxR
    have hlen1 := length_removeOne x R hxR
    have hsub' : ∀ z, MemNat z xs → MemNat z (removeOne x R) := by
      intro z hz
      have hne : z ≠ x := fun heq => by
        rw [heq] at hz
        exact hnmem hz
      exact memNat_removeOne_of_ne z x hne R (hsub z (Or.inr hz))
    have ⟨ih_sum, ih_len⟩ := sumAddrCost_removeList xs (removeOne x R) hnd hsub'
    omega

theorem seqCost_1_16 : seqCost 1 16 = 50 := rfl
theorem seqCost_1_32 : seqCost 1 32 = 137 := rfl

end Matmul4x4.Proofs.TierDecomp
