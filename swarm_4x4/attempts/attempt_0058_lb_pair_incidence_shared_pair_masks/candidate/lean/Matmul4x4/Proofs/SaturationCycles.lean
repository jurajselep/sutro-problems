import Matmul4x4.Proofs.Pigeonhole

namespace Matmul4x4.Proofs.SaturationCycles

open Pigeonhole

/-- The six-edge masks whose selected graph has only nonsingular
    nonempty components. The list consists of the cyclic masks with odd
    positive runs, including the empty mask. -/
def admissibleSix : List (Fin 64) :=
  [0, 1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 17, 18, 20, 21, 23, 28, 29,
   31, 32, 34, 35, 36, 40, 42, 43, 46, 47, 49, 53, 55, 56, 58, 59, 61, 62]

def oddRuns (mask : Fin 64) : Bool :=
  mask != 63 && (finList 6).all (fun i =>
    let bit := fun j : Nat => mask.val.testBit ((i.val + j) % 6)
    -- A zero followed by an even positive run and another zero is forbidden.
    !( (!bit 0 && bit 1 && bit 2 && !bit 3) ||
       (!bit 0 && bit 1 && bit 2 && bit 3 && bit 4 && !bit 5)))

theorem mem_admissibleSix (mask : Fin 64) : mask ∈ admissibleSix ↔ oddRuns mask = true := by
  have h : (finList 64).all (fun m => decide (m ∈ admissibleSix ↔ oddRuns m = true)) = true := by
    decide
  exact of_decide_eq_true (forall_fin_of_all _ h mask)

private def good (m : Fin 64) : Bool := (7900102223763818423 : Nat).testBit m.val

private theorem good_of_mem (m : Fin 64) (h : m ∈ admissibleSix) : good m = true := by
  have hall : (finList 64).all (fun m => decide (m ∈ admissibleSix → good m = true)) = true := by decide
  exact (of_decide_eq_true (forall_fin_of_all _ hall m)) h

private def insertMask (x : Fin 64) : List (Fin 64) → List (Fin 64)
  | [] => [x]
  | y :: ys => if x.val ≤ y.val then x :: y :: ys else y :: insertMask x ys

private theorem mem_insertMask (m x : Fin 64) (xs : List (Fin 64)) :
    m ∈ insertMask x xs ↔ m = x ∨ m ∈ xs := by
  induction xs with
  | nil => simp [insertMask]
  | cons y ys ih =>
    by_cases h : x.val ≤ y.val <;> simp [insertMask, h, ih, or_left_comm]

private def sortMasks : List (Fin 64) → List (Fin 64)
  | [] => []
  | x :: xs => insertMask x (sortMasks xs)

private theorem mem_sortMasks (m : Fin 64) (xs : List (Fin 64)) :
    m ∈ sortMasks xs ↔ m ∈ xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sortMasks, mem_insertMask, ih]

private def dedup : List (List (Fin 64)) → List (List (Fin 64))
  | [] => []
  | x :: xs => if xs.contains x then dedup xs else x :: dedup xs

private theorem mem_dedup (m : List (Fin 64)) (xs : List (List (Fin 64))) :
    m ∈ dedup xs ↔ m ∈ xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · simp only [dedup, List.contains_eq_mem, h, decide_true, ite_true, ih, List.mem_cons]
      exact ⟨Or.inr, fun hv => hv.elim (fun he => he ▸ h) id⟩
    · simp [dedup, List.contains_eq_mem, h, ih]

private def extend (vs : List (Fin 64)) (t : Fin 64) : List (Fin 64) :=
  sortMasks (vs ++ vs.map (fun a => a ^^^ t))

private def extendAll (vs : List (Fin 64)) : List (List (Fin 64)) :=
  (admissibleSix.filter fun t =>
    !(vs.contains t) && vs.all (fun a => good (a ^^^ t))).map (extend vs)

private def spans : Nat → List (List (Fin 64))
  | 0 => [[0]]
  | n + 1 => dedup ((spans n).flatMap extendAll)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem no_four_dimensional_span : spans 4 = [] := by decide +kernel

private theorem extend_mem {n : Nat} {vs : List (Fin 64)} {t : Fin 64}
    (hv : vs ∈ spans n) (ht : t ∈ admissibleSix) (hne : t ∉ vs)
    (ha : ∀ a ∈ vs, a ^^^ t ∈ admissibleSix) : extend vs t ∈ spans (n+1) := by
  apply (mem_dedup _ _).mpr
  apply List.mem_flatMap.mpr
  refine ⟨vs, hv, List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, ?_⟩, rfl⟩⟩
  simp [hne, List.all_eq_true]
  exact fun a h => good_of_mem _ (ha a h)

private def initialChars (n : Nat) : List (Fin 16) :=
  (finList (2 ^ n)).map (fun f => Fin.ofNat 16 f.val)

private theorem initialChars_step {n : Nat} (hn : n < 4) :
    initialChars (n+1) = initialChars n ++ (initialChars n).map (fun f => f ^^^ Fin.ofNat 16 (2 ^ n)) := by
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> decide

private theorem pivot_not_mem {n : Nat} (hn : n < 4) :
    Fin.ofNat 16 (2 ^ n) ∉ initialChars n := by
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> decide

/-- Six-cycle character masks in an admissible pencil have a nontrivial
    common annihilator, even without testing the specialized determinant. -/
theorem six_inactive (mask : Fin 16 → Fin 64)
    (hadd : ∀ a b, mask (a ^^^ b) = mask a ^^^ mask b)
    (hgood : ∀ f, mask f ∈ admissibleSix) :
    ∃ f : Fin 16, f ≠ 0 ∧ mask f = 0 := by
  have xor_val {n : Nat} (a b : Fin (2^n)) : (a ^^^ b).val = a.val ^^^ b.val := by
    rw [Fin.xor_val, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow a.isLt b.isLt)]
  have self {n : Nat} (a : Fin (2^n)) : a ^^^ a = 0 := by
    apply Fin.ext
    rw [xor_val, Nat.xor_self]
    rfl
  have hz : mask 0 = 0 := by
    have h := hadd 0 0
    rw [self (n := 4) (0 : Fin 16), self (n := 6) (mask 0)] at h
    exact h
  apply Classical.byContradiction
  intro h
  have hinj (a b : Fin 16) (he : mask a = mask b) : a = b := by
    have hab : mask (a ^^^ b) = 0 := by rw [hadd, he, self (n := 6) (mask b)]
    have hab' : a ^^^ b = 0 := Classical.byContradiction (fun hn => h ⟨_, hn, hab⟩)
    have hnat : a.val ^^^ b.val = 0 := by
      have hr := congrArg Fin.val hab'
      change (a ^^^ b).val = 0 at hr
      rwa [xor_val (n := 4) a b] at hr
    apply Fin.ext
    have he' := congrArg (fun x : Nat => x ^^^ b.val) hnat
    simpa [Nat.xor_assoc] using he'
  have hs : ∀ n, n ≤ 4 → ∃ vs ∈ spans n, ∀ m, m ∈ vs ↔ m ∈ (initialChars n).map mask := by
    intro n hn
    induction n with
    | zero =>
      refine ⟨[0], by simp [spans], ?_⟩
      intro m
      simp [initialChars, finList, hz]
    | succ n ih =>
      have hl : n < 4 := by omega
      obtain ⟨vs, hv, hsv⟩ := ih (by omega)
      let t : Fin 16 := Fin.ofNat 16 (2 ^ n)
      have hnew : extend vs (mask t) ∈ spans (n+1) := by
        apply extend_mem hv (hgood t)
        · intro ht
          obtain ⟨a, ha, he⟩ := List.mem_map.mp ((hsv _).mp ht)
          have e := hinj _ _ he
          subst a
          exact pivot_not_mem hl ha
        · intro a ha
          obtain ⟨b, _, rfl⟩ := List.mem_map.mp ((hsv _).mp ha)
          rw [← hadd]
          exact hgood _
      refine ⟨_, hnew, fun m => ?_⟩
      unfold extend
      rw [mem_sortMasks]
      rw [initialChars_step hl, List.map_append, List.map_map]
      simp only [List.mem_append, List.mem_map]
      constructor
      · rintro (hm | ⟨a, ha, rfl⟩)
        · exact Or.inl (List.mem_map.mp ((hsv _).mp hm))
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ((hsv _).mp ha)
          exact Or.inr ⟨b, hb, hadd b t⟩
      · rintro (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
        · exact Or.inl ((hsv _).mpr (List.mem_map.mpr ⟨b, hb, rfl⟩))
        · exact Or.inr ⟨mask b, (hsv _).mpr (List.mem_map.mpr ⟨b, hb, rfl⟩),
            (hadd b t).symm⟩
  obtain ⟨vs, hv, _⟩ := hs 4 (by decide)
  simp [no_four_dimensional_span] at hv

end Matmul4x4.Proofs.SaturationCycles
