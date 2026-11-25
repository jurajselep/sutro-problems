import Matmul4x4.Locked.Spec

namespace Matmul4x4.Proofs.Basic

open Matmul4x4.Spec

/-! ## 1. Elementary Boolean, List Membership & Option Helpers -/

def InList {α : Type _} (x : α) : List α → Prop
  | [] => False
  | y :: ys => x = y ∨ InList x ys

theorem inList_append_left {α : Type _} {x : α} {xs ys : List α} (h : InList x xs) :
    InList x (xs ++ ys) := by
  induction xs with
  | nil => cases h
  | cons a rest ih =>
    cases h with
    | inl heq => exact Or.inl heq
    | inr hm => exact Or.inr (ih hm)

theorem inList_append_right {α : Type _} {x : α} {xs ys : List α} (h : InList x ys) :
    InList x (xs ++ ys) := by
  induction xs with
  | nil => exact h
  | cons _ _ ih => exact Or.inr ih

theorem map_len {α β : Type _} (f : α → β) (xs : List α) :
    (xs.map f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ rest ih =>
    change (rest.map f).length + 1 = rest.length + 1
    rw [ih]

def nthDef {α : Type _} (d : α) : List α → Nat → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, k + 1 => nthDef d xs k

theorem nthDef_inList {α : Type _} (d : α) (xs : List α) (k : Nat) (hk : k < xs.length) :
    InList (nthDef d xs k) xs := by
  induction xs generalizing k with
  | nil => cases hk
  | cons x rest ih =>
    cases k with
    | zero => exact Or.inl rfl
    | succ k' =>
      simp only [List.length_cons] at hk
      exact Or.inr (ih k' (by omega))

def bxor : Bool → Bool → Bool
  | false, b => b
  | true, false => true
  | true, true => false

theorem bxor_false_left (b : Bool) : bxor false b = b := rfl

theorem bxor_false_right (b : Bool) : bxor b false = b := by
  cases b <;> rfl

theorem bxor_self (b : Bool) : bxor b b = false := by
  cases b <;> rfl

theorem bxor_comm (a b : Bool) : bxor a b = bxor b a := by
  cases a <;> cases b <;> rfl

theorem bxor_assoc (a b c : Bool) : bxor (bxor a b) c = bxor a (bxor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bxor_left_comm (a b c : Bool) : bxor a (bxor b c) = bxor b (bxor a c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bxor_eq_false_iff (a b : Bool) : bxor a b = false ↔ a = b := by
  cases a <;> cases b
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem and_bxor_distrib_left (a b c : Bool) :
    (a && bxor b c) = bxor (a && b) (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem and_bxor_distrib_right (a b c : Bool) :
    (bxor a b && c) = bxor (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem and_comm_bool (a b : Bool) : (a && b) = (b && a) := by
  cases a <;> cases b <;> rfl

theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a
  · cases h
  · rfl

theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a
  · cases h
  · exact h

theorem bool_or_false_left {a b : Bool} (h : (a || b) = false) : a = false := by
  cases a
  · rfl
  · cases h

theorem bool_or_false_right {a b : Bool} (h : (a || b) = false) : b = false := by
  cases a
  · exact h
  · cases h

theorem bool_not_eq_false {b : Bool} (h : (!b) = false) : b = true := by
  cases b
  · cases h
  · rfl

theorem bool_not_eq_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b
  · rfl
  · cases h

theorem ite_true_bool {α : Type _} {b : Bool} {x y : α} (hb : b = true) :
    (if b then x else y) = x := by
  rw [hb]; rfl

theorem ite_false_bool {α : Type _} {b : Bool} {x y : α} (hb : b = false) :
    (if b then x else y) = y := by
  rw [hb]; rfl

theorem if_true_eq {α : Type _} (x y : α) : (if (true : Bool) then x else y) = x := rfl

theorem if_false_eq {α : Type _} (x y : α) : (if (false : Bool) then x else y) = y := rfl

theorem pos_of_lt_one_false {n : Nat} (h : decide (n < 1) = false) : 1 ≤ n := by
  cases n with
  | zero => cases h
  | succ _ => omega

theorem pos_of_ge_one_true {n : Nat} (h : decide (n ≥ 1) = true) : 1 ≤ n := by
  cases n with
  | zero => cases h
  | succ _ => omega

/-! ## 2. Equality & Parity (`intOdd`) without `Int.emod` Dependencies -/

theorem nat_beq_refl (a : Nat) : (a == a) = true := by
  induction a with
  | zero => rfl
  | succ _ ih => exact ih

theorem nat_eq_of_beq {a b : Nat} (h : (a == b) = true) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ _ => cases h
  | succ _ ih =>
    cases b with
    | zero => cases h
    | succ _ => exact congrArg Nat.succ (ih h)

theorem nat_beq_of_eq {a b : Nat} (h : a = b) : (a == b) = true := by
  rw [h]; exact nat_beq_refl b

theorem nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  cases hab : (a == b) with
  | false => rfl
  | true => exact False.elim (h (nat_eq_of_beq hab))

theorem nat_ne_of_beq_false {a b : Nat} (h : (a == b) = false) : a ≠ b := by
  intro heq
  rw [nat_beq_of_eq heq] at h
  cases h

theorem monom_beq_refl (m : Monom) : (m == m) = true := by
  induction m with
  | nil => rfl
  | cons x xs ih =>
    change ((x == x) && (xs == xs)) = true
    rw [nat_beq_refl x, ih]
    rfl

theorem monom_eq_of_beq {m1 m2 : Monom} (h : (m1 == m2) = true) : m1 = m2 := by
  induction m1 generalizing m2 with
  | nil =>
    cases m2 with
    | nil => rfl
    | cons _ _ => cases h
  | cons x xs ih =>
    cases m2 with
    | nil => cases h
    | cons y ys =>
      have hx : (x == y) = true := bool_and_left h
      have hxs : (xs == ys) = true := bool_and_right h
      rw [nat_eq_of_beq hx, ih hxs]

theorem monom_beq_of_eq {m1 m2 : Monom} (h : m1 = m2) : (m1 == m2) = true := by
  rw [h]; exact monom_beq_refl m2

theorem monom_beq_comm (m1 m2 : Monom) : (m1 == m2) = (m2 == m1) := by
  cases h1 : (m1 == m2) with
  | true =>
    have heq := monom_eq_of_beq h1
    exact (monom_beq_of_eq heq.symm).symm
  | false =>
    cases h2 : (m2 == m1) with
    | false => rfl
    | true =>
      have heq := monom_eq_of_beq h2
      rw [monom_beq_of_eq heq.symm] at h1
      cases h1

theorem int_eq_zero_of_beq {c : Int} (h : (c == (0 : Int)) = true) : c = 0 := by
  cases c with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ _ => cases h
  | negSucc _ => cases h

theorem int_ne_zero_of_beq_false {c : Int} (h : (c == (0 : Int)) = false) : c ≠ 0 := by
  intro heq
  rw [heq] at h
  cases h

theorem int_eq_one_of_beq {c : Int} (h : (c == (1 : Int)) = true) : c = 1 := by
  cases c with
  | ofNat n =>
    cases n with
    | zero => cases h
    | succ n1 =>
      cases n1 with
      | zero => rfl
      | succ _ => cases h
  | negSucc _ => cases h

def natOdd : Nat → Bool
  | 0 => false
  | n + 1 => !(natOdd n)

theorem natOdd_add (m n : Nat) : natOdd (m + n) = bxor (natOdd m) (natOdd n) := by
  induction n with
  | zero =>
    exact (bxor_false_right (natOdd m)).symm
  | succ k ih =>
    change (!natOdd (m + k)) = bxor (natOdd m) (!natOdd k)
    rw [ih]
    cases natOdd m <;> cases natOdd k <;> rfl

theorem natOdd_mul (m n : Nat) : natOdd (m * n) = (natOdd m && natOdd n) := by
  induction n with
  | zero =>
    cases natOdd m <;> rfl
  | succ k ih =>
    change natOdd (m * k + m) = (natOdd m && (!natOdd k))
    rw [natOdd_add, ih]
    cases natOdd m <;> cases natOdd k <;> rfl

theorem succ_sub_succ (a b : Nat) : (a + 1) - (b + 1) = a - b := by
  induction b with
  | zero => rfl
  | succ k ih =>
    change Nat.pred ((a + 1) - (k + 1)) = Nat.pred (a - k)
    rw [ih]

theorem zero_sub_nat (a : Nat) : 0 - a = 0 := by
  induction a with
  | zero => rfl
  | succ k ih =>
    change Nat.pred (0 - k) = 0
    rw [ih]
    rfl

def intOdd : Int → Bool
  | Int.ofNat n => natOdd n
  | Int.negSucc n => !(natOdd n)

theorem intOdd_subNatNat (m n : Nat) :
    intOdd (Int.subNatNat m n) = bxor (natOdd m) (natOdd n) := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ k => rfl
  | succ m' ih =>
    cases n with
    | zero =>
      unfold Int.subNatNat
      rw [zero_sub_nat (m' + 1)]
      change natOdd (m' + 1) = bxor (natOdd (m' + 1)) false
      exact (bxor_false_right _).symm
    | succ n' =>
      have hsub : Int.subNatNat (m' + 1) (n' + 1) = Int.subNatNat m' n' := by
        unfold Int.subNatNat
        rw [succ_sub_succ, succ_sub_succ]
      rw [hsub, ih n']
      change bxor (natOdd m') (natOdd n') = bxor (!natOdd m') (!natOdd n')
      cases natOdd m' <;> cases natOdd n' <;> rfl

theorem intOdd_negOfNat (n : Nat) : intOdd (Int.negOfNat n) = natOdd n := by
  cases n with
  | zero => rfl
  | succ _ => rfl

theorem intOdd_add (a b : Int) : intOdd (a + b) = bxor (intOdd a) (intOdd b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact natOdd_add m n
    | negSucc n =>
      change intOdd (Int.subNatNat m (n + 1)) = bxor (natOdd m) (!natOdd n)
      exact intOdd_subNatNat m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      change intOdd (Int.subNatNat n (m + 1)) = bxor (!natOdd m) (natOdd n)
      rw [intOdd_subNatNat n (m + 1)]
      exact bxor_comm (natOdd n) (!natOdd m)
    | negSucc n =>
      change (!(!natOdd (m + n))) = bxor (!natOdd m) (!natOdd n)
      rw [natOdd_add]
      cases natOdd m <;> cases natOdd n <;> rfl

theorem intOdd_mul (a b : Int) : intOdd (a * b) = (intOdd a && intOdd b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact natOdd_mul m n
    | negSucc n =>
      change intOdd (Int.negOfNat (m * (n + 1))) = (natOdd m && !(natOdd n))
      rw [intOdd_negOfNat, natOdd_mul]
      rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      change intOdd (Int.negOfNat ((m + 1) * n)) = (!(natOdd m) && natOdd n)
      rw [intOdd_negOfNat, natOdd_mul]
      rfl
    | negSucc n =>
      change natOdd ((m + 1) * (n + 1)) = (!(natOdd m) && !(natOdd n))
      exact natOdd_mul (m + 1) (n + 1)

/-! ## 3. `addrCost` Tier Decomposition & Distinct-Address Pigeonhole -/

theorem ceilSqrtAux_ge (fuel a t : Nat) : t ≤ ceilSqrtAux fuel a t := by
  induction fuel generalizing t with
  | zero => exact Nat.le_refl t
  | succ f ih =>
    unfold ceilSqrtAux
    by_cases h : a ≤ t * t
    · rw [if_pos h]
      exact Nat.le_refl t
    · rw [if_neg h]
      have h1 := ih (t + 1)
      omega

def gtNat (k a : Nat) : Nat :=
  if k < a then 1 else 0

def addrTierLB (a : Nat) : Nat :=
  gtNat 0 a + gtNat 1 a + gtNat 4 a + gtNat 9 a + gtNat 16 a + gtNat 25 a

theorem gtNat_le_one (k a : Nat) : gtNat k a ≤ 1 := by
  unfold gtNat
  by_cases h : k < a
  · rw [if_pos h]; decide
  · rw [if_neg h]; decide

theorem addrTierLB_le_six (a : Nat) : addrTierLB a ≤ 6 := by
  unfold addrTierLB
  have h0 := gtNat_le_one 0 a
  have h1 := gtNat_le_one 1 a
  have h4 := gtNat_le_one 4 a
  have h9 := gtNat_le_one 9 a
  have h16 := gtNat_le_one 16 a
  have h25 := gtNat_le_one 25 a
  omega

theorem addrCost_ge_six_of_ge_26 (b : Nat) : 6 ≤ addrCost (b + 26) := by
  unfold addrCost
  have h1 : ¬ (b + 26 ≤ 1 * 1) := by omega
  have h2 : ¬ (b + 26 ≤ 2 * 2) := by omega
  have h3 : ¬ (b + 26 ≤ 3 * 3) := by omega
  have h4 : ¬ (b + 26 ≤ 4 * 4) := by omega
  have h5 : ¬ (b + 26 ≤ 5 * 5) := by omega
  change 6 ≤ ceilSqrtAux ((b + 25) + 1) (b + 26) 1
  unfold ceilSqrtAux; rw [if_neg h1]
  change 6 ≤ ceilSqrtAux ((b + 24) + 1) (b + 26) 2
  unfold ceilSqrtAux; rw [if_neg h2]
  change 6 ≤ ceilSqrtAux ((b + 23) + 1) (b + 26) 3
  unfold ceilSqrtAux; rw [if_neg h3]
  change 6 ≤ ceilSqrtAux ((b + 22) + 1) (b + 26) 4
  unfold ceilSqrtAux; rw [if_neg h4]
  change 6 ≤ ceilSqrtAux ((b + 21) + 1) (b + 26) 5
  unfold ceilSqrtAux; rw [if_neg h5]
  exact ceilSqrtAux_ge (b + 21) (b + 26) 6

theorem addrCost_ge_tierLB (a : Nat) : addrTierLB a ≤ addrCost a := by
  match a with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide | 4 => decide
  | 5 => decide | 6 => decide | 7 => decide | 8 => decide | 9 => decide
  | 10 => decide | 11 => decide | 12 => decide | 13 => decide | 14 => decide
  | 15 => decide | 16 => decide | 17 => decide | 18 => decide | 19 => decide
  | 20 => decide | 21 => decide | 22 => decide | 23 => decide | 24 => decide
  | 25 => decide
  | b + 26 => exact Nat.le_trans (addrTierLB_le_six (b + 26)) (addrCost_ge_six_of_ge_26 b)

def countGt (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => gtNat k a + countGt k as

theorem countGt_append (k : Nat) (xs ys : List Nat) :
    countGt k (xs ++ ys) = countGt k xs + countGt k ys := by
  induction xs with
  | nil =>
    simp only [List.nil_append, countGt]
    omega
  | cons x xs' ih =>
    change gtNat k x + countGt k (xs' ++ ys) = (gtNat k x + countGt k xs') + countGt k ys
    rw [ih]
    omega

theorem foldl_addrCost_ge_tiers (as : List Nat) (init : Nat) :
    init + (countGt 0 as + countGt 1 as + countGt 4 as + countGt 9 as + countGt 16 as + countGt 25 as) ≤
      as.foldl (fun acc a => acc + addrCost a) init := by
  induction as generalizing init with
  | nil =>
    change init + 0 ≤ init
    omega
  | cons a rest ih =>
    have hcost : addrTierLB a ≤ addrCost a := addrCost_ge_tierLB a
    unfold addrTierLB at hcost
    have hstep := ih (init + addrCost a)
    change init + ((gtNat 0 a + countGt 0 rest) + (gtNat 1 a + countGt 1 rest) +
      (gtNat 4 a + countGt 4 rest) + (gtNat 9 a + countGt 9 rest) +
      (gtNat 16 a + countGt 16 rest) + (gtNat 25 a + countGt 25 rest)) ≤
      rest.foldl (fun acc x => acc + addrCost x) (init + addrCost a)
    omega

def NoDupList {α : Type _} : List α → Prop
  | [] => True
  | x :: xs => (∀ y, InList y xs → y ≠ x) ∧ NoDupList xs

def NoDupN : List Nat → Prop := NoDupList

theorem contains_self_head (x : Nat) (rest : List Nat) :
    (x :: rest).contains x = true := by
  unfold List.contains List.elem
  rw [nat_beq_refl x]

theorem list_all_inList {α : Type _} {p : α → Bool} {xs : List α}
    (hall : xs.all p = true) : ∀ x, InList x xs → p x = true := by
  induction xs with
  | nil => intro _ h; cases h
  | cons a rs ihr =>
    have ha : p a = true := bool_and_left hall
    have hrs : rs.all p = true := bool_and_right hall
    intro x hx
    cases hx with
    | inl heq => rw [heq]; exact ha
    | inr hm => exact ihr hrs x hm

theorem contains_cons_of_true {x a : Nat} {rest : List Nat}
    (hrc : rest.contains x = true) :
    (a :: rest).contains x = true := by
  unfold List.contains List.elem
  unfold List.contains at hrc
  rw [hrc]
  cases (x == a) <;> rfl

theorem ne_of_contains_false {x y : Nat} {xs : List Nat}
    (h : xs.contains x = false) (hy : InList y xs) : y ≠ x := by
  induction xs with
  | nil => cases hy
  | cons a rest ih =>
    cases hy with
    | inl heq =>
      intro hyx
      have hax : a = x := Eq.trans heq.symm hyx
      rw [hax] at h
      have h1 : (x :: rest).contains x = true := contains_self_head x rest
      rw [h] at h1
      cases h1
    | inr hmem =>
      cases hrc : rest.contains x with
      | false => exact ih hrc hmem
      | true =>
        have h1 : (a :: rest).contains x = true := contains_cons_of_true hrc
        rw [h] at h1
        cases h1

theorem allDistinct_to_NoDupN {xs : List Nat} (h : allDistinct xs = true) : NoDupN xs := by
  induction xs with
  | nil => trivial
  | cons x rest ih =>
    have h1 : (!(rest.contains x)) = true := bool_and_left h
    have h2 : allDistinct rest = true := bool_and_right h
    have hc : rest.contains x = false := bool_not_eq_true h1
    exact ⟨fun y hy => ne_of_contains_false hc hy, ih h2⟩

theorem list_all_ge_one {xs : List Nat} (h : xs.all (· ≥ 1) = true) :
    ∀ x, InList x xs → 1 ≤ x := by
  induction xs with
  | nil =>
    intro _ hx; cases hx
  | cons a rest ih =>
    have ha : decide (a ≥ 1) = true := bool_and_left h
    have hrest : rest.all (· ≥ 1) = true := bool_and_right h
    intro x hx
    cases hx with
    | inl heq =>
      rw [heq]
      exact pos_of_ge_one_true ha
    | inr hmem => exact ih hrest x hmem

def countEqN (v : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => (if a = v then 1 else 0) + countEqN v as

theorem countEqN_zero_of_forall_ne {v : Nat} {as : List Nat}
    (h : ∀ y, InList y as → y ≠ v) : countEqN v as = 0 := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
    unfold countEqN
    have hne : a ≠ v := h a (Or.inl rfl)
    rw [if_neg hne]
    have htail : countEqN v rest = 0 := ih (fun y hy => h y (Or.inr hy))
    omega

theorem countEqN_le_one {v : Nat} {as : List Nat} (hnd : NoDupN as) :
    countEqN v as ≤ 1 := by
  induction as with
  | nil =>
    simp only [countEqN]
    omega
  | cons a rest ih =>
    obtain ⟨hne_all, hnd_rest⟩ := hnd
    unfold countEqN
    by_cases hav : a = v
    · rw [if_pos hav]
      rw [hav] at hne_all
      have hz := countEqN_zero_of_forall_ne hne_all
      omega
    · rw [if_neg hav]
      have h1 := ih hnd_rest
      omega

def countRange (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => (if 1 ≤ a ∧ a ≤ k then 1 else 0) + countRange k as

theorem countRange_zero (as : List Nat) : countRange 0 as = 0 := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
    unfold countRange
    have h : ¬ (1 ≤ a ∧ a ≤ 0) := by omega
    rw [if_neg h, ih]

theorem countRange_succ (k : Nat) (as : List Nat) :
    countRange (k + 1) as = countRange k as + countEqN (k + 1) as := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
    unfold countRange countEqN
    rw [ih]
    by_cases h1 : 1 ≤ a ∧ a ≤ k + 1
    · rw [if_pos h1]
      by_cases h2 : 1 ≤ a ∧ a ≤ k
      · rw [if_pos h2, if_neg (by omega : ¬ (a = k + 1))]; omega
      · rw [if_neg h2, if_pos (by omega : a = k + 1)]; omega
    · rw [if_neg h1, if_neg (by omega : ¬ (1 ≤ a ∧ a ≤ k)), if_neg (by omega : ¬ (a = k + 1))]
      omega

theorem countRange_le {as : List Nat} (hnd : NoDupN as) (k : Nat) :
    countRange k as ≤ k := by
  induction k with
  | zero =>
    rw [countRange_zero]
    exact Nat.zero_le 0
  | succ k' ih =>
    rw [countRange_succ]
    have h1 := countEqN_le_one (v := k' + 1) hnd
    omega

theorem length_eq_countRange_add_countGt {as : List Nat}
    (hpos : ∀ a, InList a as → 1 ≤ a) (k : Nat) :
    as.length = countRange k as + countGt k as := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
    have ha : 1 ≤ a := hpos a (Or.inl rfl)
    have hrest := ih (fun y hy => hpos y (Or.inr hy))
    unfold countRange countGt gtNat
    simp only [List.length_cons]
    by_cases hle : a ≤ k
    · rw [if_pos ⟨ha, hle⟩, if_neg (by omega : ¬ (k < a))]; omega
    · rw [if_neg (fun h : 1 ≤ a ∧ a ≤ k => hle h.2), if_pos (by omega : k < a)]; omega

theorem countGt_ge_sub {as : List Nat} (hnd : NoDupN as)
    (hpos : ∀ a, InList a as → 1 ≤ a) (k : Nat) :
    as.length - k ≤ countGt k as := by
  have hlen := length_eq_countRange_add_countGt hpos k
  have hcr := countRange_le hnd k
  omega

def removeOne {α : Type _} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | y :: ys => if y = x then ys else y :: removeOne x ys

theorem countGt_removeOne (k x : Nat) {ys : List Nat} (hx : InList x ys) :
    gtNat k x + countGt k (removeOne x ys) = countGt k ys := by
  induction ys with
  | nil => cases hx
  | cons y rest ih =>
    unfold removeOne
    by_cases hyx : y = x
    · rw [if_pos hyx, hyx]
      rfl
    · rw [if_neg hyx]
      cases hx with
      | inl heq => exact False.elim (hyx heq.symm)
      | inr hmem =>
        have hrec := ih hmem
        change gtNat k x + (gtNat k y + countGt k (removeOne x rest)) = gtNat k y + countGt k rest
        omega

theorem inList_removeOne_of_ne {α : Type _} [DecidableEq α] {x y : α} {ys : List α}
    (hy : InList y ys) (hne : y ≠ x) :
    InList y (removeOne x ys) := by
  induction ys with
  | nil => cases hy
  | cons z rest ih =>
    unfold removeOne
    by_cases hzx : z = x
    · rw [if_pos hzx]
      cases hy with
      | inl heq => exact False.elim (hne (Eq.trans heq hzx))
      | inr hmem => exact hmem
    · rw [if_neg hzx]
      cases hy with
      | inl heq => exact Or.inl heq
      | inr hmem => exact Or.inr (ih hmem)

theorem removeOne_length_add_one {α : Type _} [DecidableEq α] {x : α} {ys : List α}
    (hx : InList x ys) :
    (removeOne x ys).length + 1 = ys.length := by
  induction ys with
  | nil => cases hx
  | cons z rest ih =>
    unfold removeOne
    by_cases hzx : z = x
    · rw [if_pos hzx]
      rfl
    · rw [if_neg hzx]
      cases hx with
      | inl heq => exact False.elim (hzx heq.symm)
      | inr hmem =>
        change (removeOne x rest).length + 1 + 1 = rest.length + 1
        rw [ih hmem]

theorem length_le_of_subset_nodup {α : Type _} [DecidableEq α] {xs ys : List α}
    (hnd : NoDupList xs) (hsub : ∀ a, InList a xs → InList a ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x rest ih =>
    obtain ⟨hne_all, hnd_rest⟩ := hnd
    have hx : InList x ys := hsub x (Or.inl rfl)
    have hsub_rest : ∀ a, InList a rest → InList a (removeOne x ys) := by
      intro a ha
      exact inList_removeOne_of_ne (hsub a (Or.inr ha)) (hne_all a ha)
    have hrec := ih hnd_rest hsub_rest
    have hlen := removeOne_length_add_one hx
    simp only [List.length_cons]
    omega

theorem countGt_le_of_subset_nodup {ins reads : List Nat} (k : Nat)
    (hnd : NoDupN ins) (hsub : ∀ a, InList a ins → InList a reads) :
    countGt k ins ≤ countGt k reads := by
  induction ins generalizing reads with
  | nil => exact Nat.zero_le _
  | cons x rest ih =>
    obtain ⟨hne_all, hnd_rest⟩ := hnd
    have hx : InList x reads := hsub x (Or.inl rfl)
    have hsub_rest : ∀ a, InList a rest → InList a (removeOne x reads) := by
      intro a ha
      exact inList_removeOne_of_ne (hsub a (Or.inr ha)) (hne_all a ha)
    have hrec := ih hnd_rest hsub_rest
    have hrem := countGt_removeOne k x hx
    change gtNat k x + countGt k rest ≤ countGt k reads
    omega

/-! ## 4. Finite Bit-Vector Injection Lemma (`inj_bvec_le`) -/

def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

theorem pow2_pos (n : Nat) : 1 ≤ pow2 n := by
  induction n with
  | zero => decide
  | succ _ ih =>
    unfold pow2
    omega

theorem pow2_le_imp_le {n m : Nat} (h : pow2 n ≤ pow2 m) : n ≤ m := by
  induction n generalizing m with
  | zero => exact Nat.zero_le m
  | succ n' ih =>
    cases m with
    | zero =>
      have hp := pow2_pos n'
      unfold pow2 at h
      omega
    | succ m' =>
      unfold pow2 at h
      have hm : pow2 n' ≤ pow2 m' := by omega
      have hle := ih hm
      omega

def fromBits : List Bool → Nat
  | [] => 0
  | false :: bs => 2 * fromBits bs
  | true :: bs => 1 + 2 * fromBits bs

def toBits : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, x => (if x % 2 = 1 then true else false) :: toBits n (x / 2)

theorem toBits_length (n x : Nat) : (toBits n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih =>
    change (toBits k (x / 2)).length + 1 = k + 1
    rw [ih]

theorem fromBits_lt_pow2 (bs : List Bool) : fromBits bs < pow2 bs.length := by
  induction bs with
  | nil => decide
  | cons b rest ih =>
    cases b <;> (simp only [fromBits, pow2, List.length_cons]; omega)

theorem fromBits_inj {bs1 bs2 : List Bool}
    (hlen : bs1.length = bs2.length) (heq : fromBits bs1 = fromBits bs2) :
    bs1 = bs2 := by
  induction bs1 generalizing bs2 with
  | nil =>
    cases bs2 with
    | nil => rfl
    | cons _ _ => cases hlen
  | cons b1 r1 ih =>
    cases bs2 with
    | nil => cases hlen
    | cons b2 r2 =>
      simp only [List.length_cons] at hlen
      have hlen' : r1.length = r2.length := by omega
      cases b1 <;> cases b2 <;> simp only [fromBits] at heq
      · have hr : fromBits r1 = fromBits r2 := by omega
        rw [ih hlen' hr]
      · exfalso; omega
      · exfalso; omega
      · have hr : fromBits r1 = fromBits r2 := by omega
        rw [ih hlen' hr]

theorem fromBits_toBits (n x : Nat) (hx : x < pow2 n) :
    fromBits (toBits n x) = x := by
  induction n generalizing x with
  | zero =>
    unfold pow2 at hx
    unfold toBits fromBits
    omega
  | succ k ih =>
    unfold pow2 at hx
    have hx2 : x / 2 < pow2 k := by omega
    unfold toBits
    by_cases hmod : x % 2 = 1
    · rw [if_pos hmod]
      simp only [fromBits]
      rw [ih (x / 2) hx2]
      omega
    · rw [if_neg hmod]
      simp only [fromBits]
      rw [ih (x / 2) hx2]
      omega

def range1 : Nat → List Nat
  | 0 => []
  | k + 1 => (k + 1) :: range1 k

theorem range1_length (k : Nat) : (range1 k).length = k := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    change (range1 k').length + 1 = k' + 1
    rw [ih]

theorem mem_range1_bounds {k x : Nat} (hx : InList x (range1 k)) : 1 ≤ x ∧ x ≤ k := by
  induction k with
  | zero => cases hx
  | succ k' ih =>
    cases hx with
    | inl heq => omega
    | inr hmem =>
      have hb := ih hmem
      omega

theorem range1_nodup (k : Nat) : NoDupN (range1 k) := by
  induction k with
  | zero => trivial
  | succ k' ih =>
    refine ⟨?_, ih⟩
    intro y hy
    have hb := mem_range1_bounds hy
    omega

theorem inList_map_iff {α β : Type _} (f : α → β) (xs : List α) (y : β) :
    InList y (xs.map f) ↔ ∃ x, InList x xs ∧ f x = y := by
  induction xs with
  | nil =>
    exact ⟨(fun h => by cases h), (fun ⟨_, hx, _⟩ => by cases hx)⟩
  | cons a rest ih =>
    constructor
    · intro h
      cases h with
      | inl heq => exact ⟨a, Or.inl rfl, heq.symm⟩
      | inr hm =>
        obtain ⟨x, hx, hfx⟩ := (ih).mp hm
        exact ⟨x, Or.inr hx, hfx⟩
    · intro ⟨x, hx, hfx⟩
      cases hx with
      | inl heq =>
        rw [heq] at hfx
        exact Or.inl hfx.symm
      | inr hm =>
        exact Or.inr ((ih).mpr ⟨x, hm, hfx⟩)

theorem nodup_map_of_injOn {α β : Type _} {xs : List α} (f : α → β)
    (hnd : NoDupList xs)
    (hinj : ∀ a b, InList a xs → InList b xs → f a = f b → a = b) :
    NoDupList (xs.map f) := by
  induction xs with
  | nil => trivial
  | cons x rest ih =>
    obtain ⟨hne_all, hnd_rest⟩ := hnd
    refine ⟨?_, ih hnd_rest (fun a b ha hb hfab => hinj a b (Or.inr ha) (Or.inr hb) hfab)⟩
    intro y hy hfy
    obtain ⟨z, hz, hfz⟩ := (inList_map_iff f rest y).mp hy
    have hzx : z = x := hinj z x (Or.inr hz) (Or.inl rfl) (Eq.trans hfz hfy)
    exact hne_all z hz hzx

theorem countRange_eq_length_of_bounds {xs : List Nat} {K : Nat}
    (hb : ∀ y, InList y xs → 1 ≤ y ∧ y ≤ K) :
    countRange K xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    unfold countRange
    have hx := hb x (Or.inl rfl)
    rw [if_pos hx, ih (fun y hy => hb y (Or.inr hy))]
    simp only [List.length_cons]
    omega

/-- Fundamental finite boolean injection theorem: if `f : BVec n → BVec m` has a left inverse `g`, then `n ≤ m`. -/
theorem inj_bvec_le (n m : Nat) (f g : List Bool → List Bool)
    (hf_len : ∀ v, v.length = n → (f v).length = m)
    (hgf : ∀ v, v.length = n → g (f v) = v) :
    n ≤ m := by
  let code : Nat → Nat := fun x => 1 + fromBits (f (toBits n (x - 1)))
  let mapped := (range1 (pow2 n)).map code
  have hnd : NoDupN mapped := by
    apply nodup_map_of_injOn code (range1_nodup (pow2 n))
    intro a b ha hb hcab
    have ha_b := mem_range1_bounds ha
    have hb_b := mem_range1_bounds hb
    have hfb : fromBits (f (toBits n (a - 1))) = fromBits (f (toBits n (b - 1))) := by
      dsimp only [code] at hcab
      omega
    have hlen_a : (f (toBits n (a - 1))).length = m := hf_len _ (toBits_length n (a - 1))
    have hlen_b : (f (toBits n (b - 1))).length = m := hf_len _ (toBits_length n (b - 1))
    have hfeq : f (toBits n (a - 1)) = f (toBits n (b - 1)) :=
      fromBits_inj (Eq.trans hlen_a hlen_b.symm) hfb
    have hteq : toBits n (a - 1) = toBits n (b - 1) := by
      have h1 := hgf (toBits n (a - 1)) (toBits_length n (a - 1))
      have h2 := hgf (toBits n (b - 1)) (toBits_length n (b - 1))
      rw [← h1, ← h2, hfeq]
    have ha_lt : a - 1 < pow2 n := by omega
    have hb_lt : b - 1 < pow2 n := by omega
    have hsub_eq : a - 1 = b - 1 := by
      rw [← fromBits_toBits n (a - 1) ha_lt, ← fromBits_toBits n (b - 1) hb_lt, hteq]
    omega
  have hb_mapped : ∀ y, InList y mapped → 1 ≤ y ∧ y ≤ pow2 m := by
    intro y hy
    obtain ⟨x, hx, hy_eq⟩ := (inList_map_iff code (range1 (pow2 n)) y).mp hy
    rw [← hy_eq]
    dsimp only [code]
    have hlen_f : (f (toBits n (x - 1))).length = m := hf_len _ (toBits_length n (x - 1))
    have hlt : fromBits (f (toBits n (x - 1))) < pow2 m := by
      rw [← hlen_f]
      exact fromBits_lt_pow2 _
    omega
  have hcr1 := countRange_eq_length_of_bounds hb_mapped
  have hcr2 := countRange_le hnd (pow2 m)
  have hmlen : mapped.length = pow2 n := by
    dsimp only [mapped]
    rw [map_len, range1_length]
  have hpow : pow2 n ≤ pow2 m := by omega
  exact pow2_le_imp_le hpow

end Matmul4x4.Proofs.Basic
