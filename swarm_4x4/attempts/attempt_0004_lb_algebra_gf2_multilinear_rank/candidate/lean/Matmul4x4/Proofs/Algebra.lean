import Matmul4x4.Locked.Spec
import Matmul4x4.Proofs.Basic

namespace Matmul4x4.Proofs.Algebra

open Matmul4x4.Spec
open Matmul4x4.Proofs.Basic

/-! ## 1. Memory (`memGet` / `memSet`) & Helper Lemmas -/

theorem eq_nil_of_isEmpty {α : Type _} {xs : List α} (h : xs.isEmpty = true) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons _ _ => cases h

theorem find_filter_ne_addr (mem : Mem) (dst a : Nat) (hda : (dst == a) = false) :
    List.find? (fun kv => kv.1 == a) (mem.filter (fun kv => kv.1 != dst)) =
      List.find? (fun kv => kv.1 == a) mem := by
  induction mem with
  | nil => rfl
  | cons kv rest ih =>
    cases hne : (kv.1 != dst) with
    | true =>
      have hfilt : ((kv :: rest).filter (fun x => x.1 != dst)) =
          kv :: rest.filter (fun x => x.1 != dst) := by
        unfold List.filter
        rw [hne]
      rw [hfilt]
      cases hka : (kv.1 == a) with
      | true =>
        unfold List.find?
        rw [hka]
      | false =>
        unfold List.find?
        rw [hka]
        exact ih
    | false =>
      have hfilt : ((kv :: rest).filter (fun x => x.1 != dst)) =
          rest.filter (fun x => x.1 != dst) := by
        unfold List.filter
        rw [hne]
      rw [hfilt]
      have hkd_true : (kv.1 == dst) = true := bool_not_eq_false hne
      have hkd : kv.1 = dst := nat_eq_of_beq hkd_true
      have hka : (kv.1 == a) = false := by rw [hkd]; exact hda
      have hrhs : List.find? (fun x => x.1 == a) (kv :: rest) =
          List.find? (fun x => x.1 == a) rest := by
        unfold List.find?
        rw [hka]
      rw [hrhs]
      exact ih

theorem memGet_memSet (mem : Mem) (dst : Nat) (v : Poly) (a : Nat) :
    memGet (memSet mem dst v) a = if dst == a then some v else memGet mem a := by
  unfold memSet memGet
  cases hda : (dst == a) with
  | true =>
    have hf : List.find? (fun kv => kv.1 == a) ((dst, v) :: mem.filter (fun kv => kv.1 != dst)) =
        some (dst, v) := by
      unfold List.find?
      change (match (dst == a) with | true => some (dst, v) | false => _) = some (dst, v)
      rw [hda]
    rw [hf]
    rfl
  | false =>
    have hf : List.find? (fun kv => kv.1 == a) ((dst, v) :: mem.filter (fun kv => kv.1 != dst)) =
        List.find? (fun kv => kv.1 == a) (mem.filter (fun kv => kv.1 != dst)) := by
      unfold List.find?
      change (match (dst == a) with | true => some (dst, v) | false => _) = _
      rw [hda]
    rw [hf, find_filter_ne_addr mem dst a hda]
    rfl

theorem memGet_memSet_cases {mem : Mem} {dst : Nat} {v : Poly} {a : Nat} {q : Poly}
    (h : memGet (memSet mem dst v) a = some q) :
    (a = dst ∧ q = v) ∨ (a ≠ dst ∧ memGet mem a = some q) := by
  rw [memGet_memSet] at h
  cases hda : (dst == a) with
  | true =>
    rw [ite_true_bool hda] at h
    injection h with hvq
    exact Or.inl ⟨(nat_eq_of_beq hda).symm, hvq.symm⟩
  | false =>
    rw [ite_false_bool hda] at h
    exact Or.inr ⟨fun had => nat_ne_of_beq_false hda had.symm, h⟩

/-! ## 2. Homogeneous Degree `{1, 2}` & Syntactic Variable Invariants -/

def ValidPoly (p : Poly) : Prop :=
  ∀ mc, InList mc p → mc.2 ≠ 0 ∧ (mc.1.length = 1 ∨ mc.1.length = 2)

def Deg1Poly (p : Poly) : Prop :=
  ∀ mc, InList mc p → mc.1.length = 1

theorem validPoly_nil : ValidPoly [] := by
  intro _ h; cases h

theorem validPoly_polyInsert {m : Monom} {c : Int} {p : Poly}
    (hp : ValidPoly p) (hm : c = 0 ∨ (m.length = 1 ∨ m.length = 2)) :
    ValidPoly (polyInsert m c p) := by
  induction p with
  | nil =>
    unfold polyInsert
    cases hc : (c == (0 : Int)) with
    | true =>
      rw [ite_true_bool hc]
      exact validPoly_nil
    | false =>
      rw [ite_false_bool hc]
      have hcnz : c ≠ 0 := int_ne_zero_of_beq_false hc
      have hml : m.length = 1 ∨ m.length = 2 := by
        cases hm with
        | inl h0 => exact False.elim (hcnz h0)
        | inr hl => exact hl
      intro mc hmc
      cases hmc with
      | inl heq => rw [heq]; exact ⟨hcnz, hml⟩
      | inr hf => cases hf
  | cons head rest ih =>
    obtain ⟨m', c'⟩ := head
    have hhead := hp (m', c') (Or.inl rfl)
    have hrest : ValidPoly rest := fun mc hmc => hp mc (Or.inr hmc)
    unfold polyInsert
    cases hmm : (m == m') with
    | true =>
      rw [ite_true_bool hmm]
      dsimp only []
      cases hcc : (c' + c == (0 : Int)) with
      | true =>
        rw [ite_true_bool hcc]
        exact hrest
      | false =>
        rw [ite_false_bool hcc]
        intro mc hmc
        cases hmc with
        | inl heq =>
          rw [heq]
          exact ⟨int_ne_zero_of_beq_false hcc, hhead.2⟩
        | inr hr => exact hrest mc hr
    | false =>
      rw [ite_false_bool hmm]
      cases hlt : monomLt m m' with
      | true =>
        rw [ite_true_bool hlt]
        cases hc : (c == (0 : Int)) with
        | true =>
          rw [ite_true_bool hc]
          exact hp
        | false =>
          rw [ite_false_bool hc]
          have hcnz : c ≠ 0 := int_ne_zero_of_beq_false hc
          have hml : m.length = 1 ∨ m.length = 2 := by
            cases hm with
            | inl h0 => exact False.elim (hcnz h0)
            | inr hl => exact hl
          intro mc hmc
          cases hmc with
          | inl heq => rw [heq]; exact ⟨hcnz, hml⟩
          | inr hr => exact hp mc hr
      | false =>
        rw [ite_false_bool hlt]
        intro mc hmc
        cases hmc with
        | inl heq => rw [heq]; exact hhead
        | inr hr => exact ih hrest mc hr

theorem validPoly_polyAddSign {p q : Poly} (sign : Int)
    (hp : ValidPoly p) (hq : ValidPoly q) :
    ValidPoly (polyAddSign p q sign) := by
  unfold polyAddSign
  induction q generalizing p with
  | nil => exact hp
  | cons head rest ih =>
    obtain ⟨m, c⟩ := head
    have hm := (hq (m, c) (Or.inl rfl)).2
    have hrest : ValidPoly rest := fun mc hmc => hq mc (Or.inr hmc)
    have hp' : ValidPoly (polyInsert m (sign * c) p) :=
      validPoly_polyInsert hp (Or.inr hm)
    exact ih hp' hrest

theorem insertSorted_length (x : Nat) (m : Monom) :
    (insertSorted x m).length = m.length + 1 := by
  induction m with
  | nil => rfl
  | cons y ys ih =>
    unfold insertSorted
    by_cases h : x ≤ y
    · rw [if_pos h]; rfl
    · rw [if_neg h]
      change (insertSorted x ys).length + 1 = ys.length + 1 + 1
      rw [ih]

theorem monomMul_length (m1 m2 : Monom) :
    (monomMul m1 m2).length = m1.length + m2.length := by
  induction m1 with
  | nil =>
    simp only [monomMul, List.length_nil]
    omega
  | cons x xs ih =>
    simp only [monomMul, insertSorted_length, List.length_cons]
    rw [ih]
    omega

theorem foldl_maxDeg_valid (p : Poly) (d : Nat)
    (hd : d = 0 ∨ d = 1 ∨ d = 2) (hp : ValidPoly p) :
    let r := p.foldl (fun acc (m, _) => Nat.max acc m.length) d
    ((p ≠ [] ∨ d = 1 ∨ d = 2) → (r = 1 ∨ r = 2)) ∧
    (d = 2 → r = 2) ∧
    (∀ mc, InList mc p → mc.1.length = 2 → r = 2) := by
  induction p generalizing d with
  | nil =>
    refine ⟨?_, ?_, ?_⟩
    · intro h
      cases h with
      | inl hne => exact False.elim (hne rfl)
      | inr hd12 => exact hd12
    · intro hd2; exact hd2
    · intro _ hmc; cases hmc
  | cons head rest ih =>
    obtain ⟨m, c⟩ := head
    have hml := (hp (m, c) (Or.inl rfl)).2
    have hrest : ValidPoly rest := fun mc hmc => hp mc (Or.inr hmc)
    let d' := Nat.max d m.length
    have hd'_props : (d' = 1 ∨ d' = 2) ∧ (d = 2 → d' = 2) ∧ (m.length = 2 → d' = 2) := by
      dsimp only [d']
      cases hd with
      | inl hd0 =>
        rw [hd0]
        cases hml with
        | inl hm1 => rw [hm1]; exact ⟨Or.inl rfl, (fun h => by cases h), (fun h => by cases h)⟩
        | inr hm2 => rw [hm2]; exact ⟨Or.inr rfl, (fun h => by cases h), (fun _ => rfl)⟩
      | inr hd12 =>
        cases hd12 with
        | inl hd1 =>
          rw [hd1]
          cases hml with
          | inl hm1 => rw [hm1]; exact ⟨Or.inl rfl, (fun h => by cases h), (fun h => by cases h)⟩
          | inr hm2 => rw [hm2]; exact ⟨Or.inr rfl, (fun h => by cases h), (fun _ => rfl)⟩
        | inr hd2 =>
          rw [hd2]
          cases hml with
          | inl hm1 => rw [hm1]; exact ⟨Or.inr rfl, (fun _ => rfl), (fun h => by cases h)⟩
          | inr hm2 => rw [hm2]; exact ⟨Or.inr rfl, (fun _ => rfl), (fun _ => rfl)⟩
    have hd'_valid : d' = 0 ∨ d' = 1 ∨ d' = 2 := Or.inr hd'_props.1
    obtain ⟨ih1, ih2, ih3⟩ := ih d' hd'_valid hrest
    refine ⟨?_, ?_, ?_⟩
    · intro _
      exact ih1 (Or.inr hd'_props.1)
    · intro hd2
      exact ih2 (hd'_props.2.1 hd2)
    · intro mc hmc hlen2
      cases hmc with
      | inl heq =>
        rw [heq] at hlen2
        exact ih2 (hd'_props.2.2 hlen2)
      | inr hr => exact ih3 mc hr hlen2

theorem deg1_of_mul_bound {v1 v2 : Poly}
    (hv1 : ValidPoly v1) (hv2 : ValidPoly v2)
    (hne1 : v1 ≠ []) (hne2 : v2 ≠ [])
    (hdeg : ¬ (maxDeg v1 + maxDeg v2 > 2)) :
    Deg1Poly v1 ∧ Deg1Poly v2 := by
  unfold maxDeg at hdeg
  obtain ⟨h1_12, _, h1_2⟩ := foldl_maxDeg_valid v1 0 (Or.inl rfl) hv1
  obtain ⟨h2_12, _, h2_2⟩ := foldl_maxDeg_valid v2 0 (Or.inl rfl) hv2
  have hr1 := h1_12 (Or.inl hne1)
  have hr2 := h2_12 (Or.inl hne2)
  refine ⟨?_, ?_⟩
  · intro mc hmc
    cases (hv1 mc hmc).2 with
    | inl h1 => exact h1
    | inr h2 =>
      have eq2 := h1_2 mc hmc h2
      rw [eq2] at hdeg
      cases hr2 with
      | inl h => rw [h] at hdeg; omega
      | inr h => rw [h] at hdeg; omega
  · intro mc hmc
    cases (hv2 mc hmc).2 with
    | inl h1 => exact h1
    | inr h2 =>
      have eq2 := h2_2 mc hmc h2
      rw [eq2] at hdeg
      cases hr1 with
      | inl h => rw [h] at hdeg; omega
      | inr h => rw [h] at hdeg; omega

theorem validPoly_polyMulChecked {v1 v2 prod : Poly}
    (hv1 : ValidPoly v1) (hv2 : ValidPoly v2)
    (hmul : polyMulChecked v1 v2 = some prod) :
    ValidPoly prod := by
  unfold polyMulChecked at hmul
  cases hempty : (v1.isEmpty || v2.isEmpty) with
  | true =>
    rw [ite_true_bool hempty] at hmul
    injection hmul with hp
    rw [← hp]
    exact validPoly_nil
  | false =>
    rw [ite_false_bool hempty] at hmul
    have hne1 : v1 ≠ [] := by
      intro h; rw [h] at hempty; cases hempty
    have hne2 : v2 ≠ [] := by
      intro h; rw [h] at hempty
      cases v1.isEmpty <;> cases hempty
    by_cases hdeg : maxDeg v1 + maxDeg v2 > 2
    · rw [if_pos hdeg] at hmul; cases hmul
    · rw [if_neg hdeg] at hmul
      injection hmul with hp
      rw [← hp]
      obtain ⟨hd1, hd2⟩ := deg1_of_mul_bound hv1 hv2 hne1 hne2 hdeg
      have inner : ∀ (m1 : Monom) (c1 : Int) (q : Poly) (acc : Poly),
          m1.length = 1 → Deg1Poly q → ValidPoly acc →
          ValidPoly (q.foldl (fun acc2 (m2, c2) => polyInsert (monomMul m1 m2) (c1 * c2) acc2) acc) := by
        intro m1 c1 q
        induction q with
        | nil => intro acc _ _ hacc; exact hacc
        | cons hq rq ihq =>
          obtain ⟨m2, c2⟩ := hq
          intro acc hm1 hdq hacc
          have hm2 : m2.length = 1 := hdq (m2, c2) (Or.inl rfl)
          have hmul_len : (monomMul m1 m2).length = 2 := by rw [monomMul_length, hm1, hm2]
          have hacc' := validPoly_polyInsert hacc (Or.inr (Or.inr hmul_len))
          exact ihq _ hm1 (fun mc hmc => hdq mc (Or.inr hmc)) hacc'
      have outer : ∀ (p : Poly) (acc : Poly),
          Deg1Poly p → ValidPoly acc →
          ValidPoly (p.foldl (fun acc1 (m1, c1) =>
            v2.foldl (fun acc2 (m2, c2) => polyInsert (monomMul m1 m2) (c1 * c2) acc2) acc1) acc) := by
        intro p
        induction p with
        | nil => intro acc _ hacc; exact hacc
        | cons hp1 rp1 ihp =>
          obtain ⟨m1, c1⟩ := hp1
          intro acc hdp hacc
          have hm1 : m1.length = 1 := hdp (m1, c1) (Or.inl rfl)
          have hacc' := inner m1 c1 v2 acc hm1 hd2 hacc
          exact ihp _ (fun mc hmc => hdp mc (Or.inr hmc)) hacc'
      exact outer v1 [] hd1 validPoly_nil

/-! ### Variable Occurrence (`hasVar`) for Essential Input First-Reads -/

def monomHasVar (u : Nat) : Monom → Bool
  | [] => false
  | x :: xs => (x == u) || monomHasVar u xs

def hasVar (u : Nat) : Poly → Bool
  | [] => false
  | (m, _) :: rest => monomHasVar u m || hasVar u rest

theorem hasVar_polyInsert_false {u : Nat} {m : Monom} {c : Int} {p : Poly}
    (hm : monomHasVar u m = false) (hp : hasVar u p = false) :
    hasVar u (polyInsert m c p) = false := by
  induction p with
  | nil =>
    unfold polyInsert
    cases hc : (c == (0 : Int)) with
    | true => rw [ite_true_bool hc]; rfl
    | false =>
      rw [ite_false_bool hc]
      unfold hasVar
      rw [hm]; rfl
  | cons head rest ih =>
    obtain ⟨m', c'⟩ := head
    have hm' : monomHasVar u m' = false := bool_or_false_left hp
    have hrest : hasVar u rest = false := bool_or_false_right hp
    unfold polyInsert
    cases hmm : (m == m') with
    | true =>
      rw [ite_true_bool hmm]
      dsimp only []
      cases hcc : (c' + c == (0 : Int)) with
      | true => rw [ite_true_bool hcc]; exact hrest
      | false =>
        rw [ite_false_bool hcc]
        unfold hasVar
        rw [hm', hrest]; rfl
    | false =>
      rw [ite_false_bool hmm]
      cases hlt : monomLt m m' with
      | true =>
        rw [ite_true_bool hlt]
        cases hc : (c == (0 : Int)) with
        | true => rw [ite_true_bool hc]; exact hp
        | false =>
          rw [ite_false_bool hc]
          unfold hasVar
          rw [hm, hm', hrest]; rfl
      | false =>
        rw [ite_false_bool hlt]
        unfold hasVar
        rw [hm', ih hrest]; rfl

theorem hasVar_polyAddSign_false {u : Nat} {p q : Poly} (sign : Int)
    (hp : hasVar u p = false) (hq : hasVar u q = false) :
    hasVar u (polyAddSign p q sign) = false := by
  unfold polyAddSign
  induction q generalizing p with
  | nil => exact hp
  | cons head rest ih =>
    obtain ⟨m, c⟩ := head
    have hm : monomHasVar u m = false := bool_or_false_left hq
    have hrest : hasVar u rest = false := bool_or_false_right hq
    exact ih (hasVar_polyInsert_false hm hp) hrest

theorem monomHasVar_insertSorted_false {u x : Nat} {m : Monom}
    (hx : (x == u) = false) (hm : monomHasVar u m = false) :
    monomHasVar u (insertSorted x m) = false := by
  induction m with
  | nil =>
    unfold insertSorted monomHasVar
    rw [hx]; rfl
  | cons y ys ih =>
    have hy : (y == u) = false := bool_or_false_left hm
    have hys : monomHasVar u ys = false := bool_or_false_right hm
    unfold insertSorted
    by_cases hle : x ≤ y
    · rw [if_pos hle]
      unfold monomHasVar
      rw [hx, hy, hys]; rfl
    · rw [if_neg hle]
      unfold monomHasVar
      rw [hy, ih hys]; rfl

theorem monomHasVar_monomMul_false {u : Nat} {m1 m2 : Monom}
    (hm1 : monomHasVar u m1 = false) (hm2 : monomHasVar u m2 = false) :
    monomHasVar u (monomMul m1 m2) = false := by
  induction m1 with
  | nil => exact hm2
  | cons x xs ih =>
    have hx : (x == u) = false := bool_or_false_left hm1
    have hxs : monomHasVar u xs = false := bool_or_false_right hm1
    unfold monomMul
    exact monomHasVar_insertSorted_false hx (ih hxs)

theorem hasVar_polyMulChecked_false {u : Nat} {v1 v2 prod : Poly}
    (hv1 : hasVar u v1 = false) (hv2 : hasVar u v2 = false)
    (hmul : polyMulChecked v1 v2 = some prod) :
    hasVar u prod = false := by
  unfold polyMulChecked at hmul
  cases hempty : (v1.isEmpty || v2.isEmpty) with
  | true =>
    rw [ite_true_bool hempty] at hmul
    injection hmul with hp
    rw [← hp]; rfl
  | false =>
    rw [ite_false_bool hempty] at hmul
    by_cases hdeg : maxDeg v1 + maxDeg v2 > 2
    · rw [if_pos hdeg] at hmul; cases hmul
    · rw [if_neg hdeg] at hmul
      injection hmul with hp
      rw [← hp]
      have inner : ∀ (m1 : Monom) (c1 : Int) (q : Poly) (acc : Poly),
          monomHasVar u m1 = false → hasVar u q = false → hasVar u acc = false →
          hasVar u (q.foldl (fun acc2 (m2, c2) => polyInsert (monomMul m1 m2) (c1 * c2) acc2) acc) = false := by
        intro m1 c1 q
        induction q with
        | nil => intro acc _ _ hacc; exact hacc
        | cons hq rq ihq =>
          obtain ⟨m2, c2⟩ := hq
          intro acc hm1 hqu hacc
          have hm2 : monomHasVar u m2 = false := bool_or_false_left hqu
          have hrq : hasVar u rq = false := bool_or_false_right hqu
          have hacc' := hasVar_polyInsert_false (monomHasVar_monomMul_false hm1 hm2) hacc
          exact ihq _ hm1 hrq hacc'
      have outer : ∀ (p : Poly) (acc : Poly),
          hasVar u p = false → hasVar u acc = false →
          hasVar u (p.foldl (fun acc1 (m1, c1) =>
            v2.foldl (fun acc2 (m2, c2) => polyInsert (monomMul m1 m2) (c1 * c2) acc2) acc1) acc) = false := by
        intro p
        induction p with
        | nil => intro acc _ hacc; exact hacc
        | cons hp1 rp1 ihp =>
          obtain ⟨m1, c1⟩ := hp1
          intro acc hpu hacc
          have hm1 : monomHasVar u m1 = false := bool_or_false_left hpu
          have hrp1 : hasVar u rp1 = false := bool_or_false_right hpu
          exact ihp _ hrp1 (inner m1 c1 v2 acc hm1 hv2 hacc)
      exact outer v1 [] hv1 rfl

/-! ## 3. GF(2) Linear (`linEval`) & Alternating Bilinear (`omegaPoly`) Homomorphisms -/

def polyHom (f : Monom → Bool) : Poly → Bool
  | [] => false
  | (m, c) :: rest => bxor (if intOdd c then f m else false) (polyHom f rest)

theorem polyHom_polyInsert (f : Monom → Bool) (m0 : Monom) (c0 : Int) (p : Poly) :
    polyHom f (polyInsert m0 c0 p) =
      bxor (if intOdd c0 then f m0 else false) (polyHom f p) := by
  induction p with
  | nil =>
    unfold polyInsert
    cases hc0 : (c0 == (0 : Int)) with
    | true =>
      rw [ite_true_bool hc0]
      have h0 : c0 = 0 := int_eq_zero_of_beq hc0
      rw [h0]
      rfl
    | false =>
      rw [ite_false_bool hc0]
      rfl
  | cons head rest ih =>
    obtain ⟨m', c'⟩ := head
    unfold polyInsert
    cases hmm : (m0 == m') with
    | true =>
      rw [ite_true_bool hmm]
      have hmeq : m0 = m' := monom_eq_of_beq hmm
      rw [← hmeq]
      dsimp only []
      cases hcc : (c' + c0 == (0 : Int)) with
      | true =>
        rw [ite_true_bool hcc]
        have hsum0 : c' + c0 = 0 := int_eq_zero_of_beq hcc
        have hodd0 : intOdd (c' + c0) = false := by rw [hsum0]; rfl
        rw [intOdd_add] at hodd0
        have hoddeq : intOdd c' = intOdd c0 := (bxor_eq_false_iff _ _).mp hodd0
        unfold polyHom
        rw [hoddeq]
        cases intOdd c0 <;> cases f m0 <;> cases polyHom f rest <;> rfl
      | false =>
        rw [ite_false_bool hcc]
        unfold polyHom
        rw [intOdd_add]
        cases intOdd c' <;> cases intOdd c0 <;> cases f m0 <;> cases polyHom f rest <;> rfl
    | false =>
      rw [ite_false_bool hmm]
      cases hlt : monomLt m0 m' with
      | true =>
        rw [ite_true_bool hlt]
        cases hc0 : (c0 == (0 : Int)) with
        | true =>
          rw [ite_true_bool hc0]
          have h0 : c0 = 0 := int_eq_zero_of_beq hc0
          rw [h0]
          rfl
        | false =>
          rw [ite_false_bool hc0]
          rfl
      | false =>
        rw [ite_false_bool hlt]
        unfold polyHom
        rw [ih, bxor_left_comm]

theorem polyHom_polyAddSign (f : Monom → Bool) (p q : Poly) (sign : Int)
    (hsign : intOdd sign = true) :
    polyHom f (polyAddSign p q sign) = bxor (polyHom f p) (polyHom f q) := by
  unfold polyAddSign
  induction q generalizing p with
  | nil =>
    change polyHom f p = bxor (polyHom f p) false
    exact (bxor_false_right _).symm
  | cons head rest ih =>
    obtain ⟨m, c⟩ := head
    change polyHom f (rest.foldl (fun acc mc => polyInsert mc.1 (sign * mc.2) acc)
      (polyInsert m (sign * c) p)) =
      bxor (polyHom f p) (bxor (if intOdd c then f m else false) (polyHom f rest))
    rw [ih (polyInsert m (sign * c) p), polyHom_polyInsert, intOdd_mul, hsign]
    have hsc : (true && intOdd c) = intOdd c := rfl
    rw [hsc, bxor_comm (if intOdd c then f m else false) (polyHom f p), bxor_assoc]

def linTerm (z : Nat → Bool) : Monom → Bool
  | [x] => z x
  | _ => false

def linEval (z : Nat → Bool) (p : Poly) : Bool :=
  polyHom (linTerm z) p

def omegaTerm (z z' : Nat → Bool) : Monom → Bool
  | [u, v] => if u < v then bxor (z u && z' v) (z v && z' u) else false
  | _ => false

def omegaPoly (z z' : Nat → Bool) (p : Poly) : Bool :=
  polyHom (omegaTerm z z') p

theorem linEval_polyAdd (z : Nat → Bool) (p q : Poly) :
    linEval z (polyAdd p q) = bxor (linEval z p) (linEval z q) :=
  polyHom_polyAddSign (linTerm z) p q 1 rfl

theorem linEval_polySub (z : Nat → Bool) (p q : Poly) :
    linEval z (polySub p q) = bxor (linEval z p) (linEval z q) :=
  polyHom_polyAddSign (linTerm z) p q (-1) rfl

theorem omegaPoly_polyAdd (z z' : Nat → Bool) (p q : Poly) :
    omegaPoly z z' (polyAdd p q) = bxor (omegaPoly z z' p) (omegaPoly z z' q) :=
  polyHom_polyAddSign (omegaTerm z z') p q 1 rfl

theorem omegaPoly_polySub (z z' : Nat → Bool) (p q : Poly) :
    omegaPoly z z' (polySub p q) = bxor (omegaPoly z z' p) (omegaPoly z z' q) :=
  polyHom_polyAddSign (omegaTerm z z') p q (-1) rfl

theorem linEval_bxor_z (z1 z2 : Nat → Bool) (p : Poly) :
    linEval (fun u => bxor (z1 u) (z2 u)) p = bxor (linEval z1 p) (linEval z2 p) := by
  unfold linEval
  induction p with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨m, c⟩ := head
    unfold polyHom
    rw [ih]
    have ht : (if intOdd c then linTerm (fun u => bxor (z1 u) (z2 u)) m else false) =
        bxor (if intOdd c then linTerm z1 m else false) (if intOdd c then linTerm z2 m else false) := by
      cases m with
      | nil => cases intOdd c <;> rfl
      | cons x xs =>
        cases xs with
        | nil =>
          unfold linTerm
          cases intOdd c <;> cases z1 x <;> cases z2 x <;> rfl
        | cons _ _ => cases intOdd c <;> rfl
    rw [ht]
    generalize (if intOdd c then linTerm z1 m else false) = t1
    generalize (if intOdd c then linTerm z2 m else false) = t2
    generalize polyHom (linTerm z1) rest = r1
    generalize polyHom (linTerm z2) rest = r2
    cases t1 <;> cases t2 <;> cases r1 <;> cases r2 <;> rfl

theorem linEval_zero_z (p : Poly) : linEval (fun _ => false) p = false := by
  unfold linEval
  induction p with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨m, c⟩ := head
    unfold polyHom
    rw [ih, bxor_false_right]
    cases m with
    | nil => cases intOdd c <;> rfl
    | cons _ xs =>
      cases xs with
      | nil => cases intOdd c <;> rfl
      | cons _ _ => cases intOdd c <;> rfl

theorem omegaTerm_monomMul_single (z z' : Nat → Bool) (x y : Nat) :
    omegaTerm z z' (monomMul [x] [y]) = bxor (z x && z' y) (z y && z' x) := by
  change omegaTerm z z' (if x ≤ y then [x, y] else [y, x]) = bxor (z x && z' y) (z y && z' x)
  by_cases hle : x ≤ y
  · rw [if_pos hle]
    unfold omegaTerm
    by_cases hlt : x < y
    · rw [if_pos hlt]
    · rw [if_neg hlt]
      have hxy : x = y := by omega
      rw [hxy, bxor_self]
  · rw [if_neg hle]
    have hlt : y < x := by omega
    unfold omegaTerm
    rw [if_pos hlt, bxor_comm]

theorem deg1_monom_singleton {m : Monom} (h : m.length = 1) : ∃ x, m = [x] := by
  cases m with
  | nil => cases h
  | cons x xs =>
    cases xs with
    | nil => exact ⟨x, rfl⟩
    | cons _ _ => cases h

theorem polyMulChecked_hom {v1 v2 prod : Poly}
    (hv1 : ValidPoly v1) (hv2 : ValidPoly v2)
    (hmul : polyMulChecked v1 v2 = some prod) :
    (∀ z, linEval z prod = false) ∧
    (∀ z z', omegaPoly z z' prod = bxor (linEval z v1 && linEval z' v2) (linEval z' v1 && linEval z v2)) := by
  unfold polyMulChecked at hmul
  cases hempty : (v1.isEmpty || v2.isEmpty) with
  | true =>
    rw [ite_true_bool hempty] at hmul
    injection hmul with hp
    rw [← hp]
    refine ⟨fun _ => rfl, fun z z' => ?_⟩
    cases he1 : v1.isEmpty with
    | true =>
      rw [eq_nil_of_isEmpty he1]
      rfl
    | false =>
      rw [he1] at hempty
      have he2 : v2.isEmpty = true := hempty
      rw [eq_nil_of_isEmpty he2]
      have hz1 : (linEval z v1 && false) = false := by cases linEval z v1 <;> rfl
      have hz2 : (linEval z' v1 && false) = false := by cases linEval z' v1 <;> rfl
      change false = bxor (linEval z v1 && false) (linEval z' v1 && false)
      rw [hz1, hz2]; rfl
  | false =>
    rw [ite_false_bool hempty] at hmul
    have hne1 : v1 ≠ [] := by
      intro h; rw [h] at hempty; cases hempty
    have hne2 : v2 ≠ [] := by
      intro h; rw [h] at hempty; cases v1.isEmpty <;> cases hempty
    by_cases hdeg : maxDeg v1 + maxDeg v2 > 2
    · rw [if_pos hdeg] at hmul; cases hmul
    · rw [if_neg hdeg] at hmul
      injection hmul with hp
      rw [← hp]
      obtain ⟨hd1, hd2⟩ := deg1_of_mul_bound hv1 hv2 hne1 hne2 hdeg
      refine ⟨?_, ?_⟩
      · intro z
        have innerL : ∀ (m1 : Monom) (c1 : Int) (q : Poly) (acc : Poly),
            m1.length = 1 → Deg1Poly q →
            linEval z (q.foldl (fun acc2 (m2, c2) => polyInsert (monomMul m1 m2) (c1 * c2) acc2) acc) =
              linEval z acc := by
          intro m1 c1 q
          induction q with
          | nil => intro acc _ _; rfl
          | cons hq rq ihq =>
            obtain ⟨m2, c2⟩ := hq
            intro acc hm1 hdq
            obtain ⟨x, hx⟩ := deg1_monom_singleton hm1
            obtain ⟨y, hy⟩ := deg1_monom_singleton (hdq (m2, c2) (Or.inl rfl))
            have hlt0 : linTerm z (monomMul m1 m2) = false := by
              rw [hx, hy]
              change linTerm z (if x ≤ y then [x, y] else [y, x]) = false
              by_cases hxy : x ≤ y
              · rw [if_pos hxy]; rfl
              · rw [if_neg hxy]; rfl
            change linEval z (rq.foldl _ (polyInsert (monomMul m1 m2) (c1 * c2) acc)) = linEval z acc
            rw [ihq _ hm1 (fun mc hmc => hdq mc (Or.inr hmc))]
            unfold linEval
            rw [polyHom_polyInsert, hlt0]
            have hif0 : (if intOdd (c1 * c2) then false else false) = false := by
              cases intOdd (c1 * c2) <;> rfl
            rw [hif0, bxor_false_left]
        have outerL : ∀ (p : Poly) (acc : Poly),
            Deg1Poly p →
            linEval z (p.foldl (fun acc1 (m1, c1) =>
              v2.foldl (fun acc2 (m2, c2) => polyInsert (monomMul m1 m2) (c1 * c2) acc2) acc1) acc) =
              linEval z acc := by
          intro p
          induction p with
          | nil => intro acc _; rfl
          | cons hp1 rp1 ihp =>
            obtain ⟨m1, c1⟩ := hp1
            intro acc hdp
            change linEval z (rp1.foldl _ (v2.foldl _ acc)) = linEval z acc
            rw [ihp _ (fun mc hmc => hdp mc (Or.inr hmc)),
              innerL m1 c1 v2 acc (hdp (m1, c1) (Or.inl rfl)) hd2]
        exact outerL v1 [] hd1
      · intro z z'
        have innerQ : ∀ (m1 : Monom) (c1 : Int) (q : Poly) (acc : Poly),
            m1.length = 1 → Deg1Poly q →
            omegaPoly z z' (q.foldl (fun acc2 (m2, c2) => polyInsert (monomMul m1 m2) (c1 * c2) acc2) acc) =
              bxor (omegaPoly z z' acc)
                (bxor ((if intOdd c1 then linTerm z m1 else false) && linEval z' q)
                      ((if intOdd c1 then linTerm z' m1 else false) && linEval z q)) := by
          intro m1 c1 q
          induction q with
          | nil =>
            intro acc _ _
            have h1 : ((if intOdd c1 then linTerm z m1 else false) && false) = false := by
              cases (if intOdd c1 then linTerm z m1 else false) <;> rfl
            have h2 : ((if intOdd c1 then linTerm z' m1 else false) && false) = false := by
              cases (if intOdd c1 then linTerm z' m1 else false) <;> rfl
            change omegaPoly z z' acc = bxor (omegaPoly z z' acc)
              (bxor ((if intOdd c1 then linTerm z m1 else false) && false)
                    ((if intOdd c1 then linTerm z' m1 else false) && false))
            rw [h1, h2, bxor_false_left, bxor_false_right]
          | cons hq rq ihq =>
            obtain ⟨m2, c2⟩ := hq
            intro acc hm1 hdq
            obtain ⟨x, hx⟩ := deg1_monom_singleton hm1
            obtain ⟨y, hy⟩ := deg1_monom_singleton (hdq (m2, c2) (Or.inl rfl))
            change omegaPoly z z' (rq.foldl _ (polyInsert (monomMul m1 m2) (c1 * c2) acc)) = _
            rw [ihq _ hm1 (fun mc hmc => hdq mc (Or.inr hmc))]
            unfold omegaPoly at *
            rw [polyHom_polyInsert, intOdd_mul]
            have hsingle : (if (intOdd c1 && intOdd c2) then omegaTerm z z' (monomMul m1 m2) else false) =
                bxor ((if intOdd c1 then linTerm z m1 else false) && (if intOdd c2 then linTerm z' m2 else false))
                     ((if intOdd c1 then linTerm z' m1 else false) && (if intOdd c2 then linTerm z m2 else false)) := by
              rw [hx, hy, omegaTerm_monomMul_single]
              unfold linTerm
              cases intOdd c1 <;> cases intOdd c2 <;> cases z x <;> cases z' y <;> cases z y <;> cases z' x <;> rfl
            rw [hsingle]
            unfold linEval polyHom
            rw [and_bxor_distrib_left, and_bxor_distrib_left]
            generalize (if intOdd c1 then linTerm z m1 else false) && (if intOdd c2 then linTerm z' m2 else false) = t1
            generalize (if intOdd c1 then linTerm z' m1 else false) && (if intOdd c2 then linTerm z m2 else false) = t2
            generalize polyHom (omegaTerm z z') acc = a0
            generalize (if intOdd c1 then linTerm z m1 else false) && polyHom (linTerm z') rq = r1
            generalize (if intOdd c1 then linTerm z' m1 else false) && polyHom (linTerm z) rq = r2
            cases t1 <;> cases t2 <;> cases a0 <;> cases r1 <;> cases r2 <;> rfl
        have outerQ : ∀ (p : Poly) (acc : Poly),
            Deg1Poly p →
            omegaPoly z z' (p.foldl (fun acc1 (m1, c1) =>
              v2.foldl (fun acc2 (m2, c2) => polyInsert (monomMul m1 m2) (c1 * c2) acc2) acc1) acc) =
              bxor (omegaPoly z z' acc)
                (bxor (linEval z p && linEval z' v2) (linEval z' p && linEval z v2)) := by
          intro p
          induction p with
          | nil =>
            intro acc _
            change omegaPoly z z' acc = bxor (omegaPoly z z' acc) (bxor false false)
            rw [bxor_false_left, bxor_false_right]
          | cons hp1 rp1 ihp =>
            obtain ⟨m1, c1⟩ := hp1
            intro acc hdp
            change omegaPoly z z' (rp1.foldl _ (v2.foldl _ acc)) = _
            rw [ihp _ (fun mc hmc => hdp mc (Or.inr hmc)),
              innerQ m1 c1 v2 acc (hdp (m1, c1) (Or.inl rfl)) hd2]
            unfold linEval polyHom
            rw [and_bxor_distrib_right, and_bxor_distrib_right]
            generalize omegaPoly z z' acc = a0
            generalize (if intOdd c1 then linTerm z m1 else false) && polyHom (linTerm z') v2 = t1
            generalize (if intOdd c1 then linTerm z' m1 else false) && polyHom (linTerm z) v2 = t2
            generalize polyHom (linTerm z) rp1 && polyHom (linTerm z') v2 = r1
            generalize polyHom (linTerm z') rp1 && polyHom (linTerm z) v2 = r2
            cases a0 <;> cases t1 <;> cases t2 <;> cases r1 <;> cases r2 <;> rfl
        have hres := outerQ v1 [] hd1
        change omegaPoly z z' (v1.foldl _ []) = _
        rw [hres]
        exact bxor_false_left _

/-! ## 4. Concrete `symbolicInputs 4`, `expectedMatmulOutputs 4` & Exit Cost `≥ 50` -/

def symVars32 : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
   16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]

theorem symbolicInputs_4_eq : symbolicInputs 4 = symVars32.map (fun u => [([u], 1)]) := rfl

theorem symVars32_distinct : allDistinct symVars32 = true := rfl

theorem symVars32_length : symVars32.length = 32 := rfl

def cPoly (i j : Nat) : Poly :=
  [([4 * i, 16 + j], 1), ([4 * i + 1, 20 + j], 1), ([4 * i + 2, 24 + j], 1), ([4 * i + 3, 28 + j], 1)]

def expectedList4 : List Poly :=
  [cPoly 0 0, cPoly 0 1, cPoly 0 2, cPoly 0 3,
   cPoly 1 0, cPoly 1 1, cPoly 1 2, cPoly 1 3,
   cPoly 2 0, cPoly 2 1, cPoly 2 2, cPoly 2 3,
   cPoly 3 0, cPoly 3 1, cPoly 3 2, cPoly 3 3]

theorem expectedMatmulOutputs_4_eq : expectedMatmulOutputs 4 = expectedList4 := rfl

def allCoeffOne (p : Poly) : Bool :=
  p.all (fun mc => mc.2 == (1 : Int))

theorem poly_eq_of_beq_coeffOne {p e : Poly}
    (he : allCoeffOne e = true) (hbeq : (p == e) = true) : p = e := by
  induction p generalizing e with
  | nil =>
    cases e with
    | nil => rfl
    | cons _ _ => cases hbeq
  | cons hp rp ih =>
    cases e with
    | nil => cases hbeq
    | cons he1 re =>
      obtain ⟨mp, cp⟩ := hp
      obtain ⟨me, ce⟩ := he1
      have hce1 : (ce == (1 : Int)) = true := bool_and_left he
      have hre1 : allCoeffOne re = true := bool_and_right he
      have hhead : ((mp, cp) == (me, ce)) = true := bool_and_left hbeq
      have htail : (rp == re) = true := bool_and_right hbeq
      have hm_eq : mp = me := monom_eq_of_beq (bool_and_left hhead)
      have hce_val : ce = 1 := int_eq_one_of_beq hce1
      have hcp_beq : (cp == ce) = true := bool_and_right hhead
      rw [hce_val] at hcp_beq
      have hcp_val : cp = 1 := int_eq_one_of_beq hcp_beq
      rw [hm_eq, hcp_val, hce_val, ih hre1 htail]

theorem listPoly_eq_of_beq_coeffOne {ps es : List Poly}
    (hes : es.all allCoeffOne = true) (hbeq : (ps == es) = true) : ps = es := by
  induction ps generalizing es with
  | nil =>
    cases es with
    | nil => rfl
    | cons _ _ => cases hbeq
  | cons p rp ih =>
    cases es with
    | nil => cases hbeq
    | cons e re =>
      have he1 : allCoeffOne e = true := bool_and_left hes
      have hre1 : re.all allCoeffOne = true := bool_and_right hes
      have hp_eq : p = e := poly_eq_of_beq_coeffOne he1 (bool_and_left hbeq)
      have hr_eq : rp = re := ih hre1 (bool_and_right hbeq)
      rw [hp_eq, hr_eq]

theorem expectedList4_allCoeffOne : expectedList4.all allCoeffOne = true := rfl

def polyHeadCode : Poly → Nat
  | ([u, v], _) :: _ => u * 32 + v
  | _ => 0

theorem expectedList4_codes_distinct :
    allDistinct (expectedList4.map polyHeadCode) = true := rfl

theorem nodup_of_nodup_map_nat {xs : List Nat} (f : Nat → Nat)
    (hnd : NoDupN (xs.map f)) : NoDupN xs := by
  induction xs with
  | nil => trivial
  | cons x rest ih =>
    obtain ⟨hne_map, hnd_rest⟩ := hnd
    refine ⟨?_, ih hnd_rest⟩
    intro y hy hyx
    have hfy : InList (f y) (rest.map f) := (inList_map_iff f rest (f y)).mpr ⟨y, hy, rfl⟩
    exact hne_map (f y) hfy (congrArg f hyx)

theorem collectOutputs_extract {mem : Mem} {cost : Nat} {outs : List Nat}
    {actual : List Poly} {finalCost : Nat}
    (hcol : collectOutputs mem cost outs = some (actual, finalCost)) :
    outs.length = actual.length ∧
    (∀ a, InList a outs → 1 ≤ a) ∧
    outs.map (fun a => match memGet mem a with | some q => polyHeadCode q | none => 0) =
      actual.map polyHeadCode ∧
    (∀ q, InList q actual → ∃ a, memGet mem a = some q) := by
  induction outs generalizing cost actual finalCost with
  | nil =>
    unfold collectOutputs at hcol
    injection hcol with hpair
    injection hpair with hact _
    rw [← hact]
    exact ⟨rfl, (fun _ h => by cases h), rfl, (fun _ h => by cases h)⟩
  | cons a rest ih =>
    unfold collectOutputs at hcol
    cases ha1 : decide (a < 1) with
    | true =>
      rw [ite_true_bool ha1] at hcol; cases hcol
    | false =>
      rw [ite_false_bool ha1] at hcol
      have hpos_a : 1 ≤ a := pos_of_lt_one_false ha1
      cases hget : memGet mem a with
      | none => rw [hget] at hcol; cases hcol
      | some v =>
        rw [hget] at hcol
        cases hrec : collectOutputs mem (cost + addrCost a) rest with
        | none => rw [hrec] at hcol; cases hcol
        | some pair =>
          obtain ⟨vs, fc⟩ := pair
          rw [hrec] at hcol
          injection hcol with hpair
          injection hpair with hact _
          rw [← hact]
          obtain ⟨hlen, hpos_r, hmap_r, hmem_r⟩ := ih hrec
          refine ⟨?_, ?_, ?_, ?_⟩
          · change rest.length + 1 = vs.length + 1
            rw [hlen]
          · intro x hx
            cases hx with
            | inl heq => rw [heq]; exact hpos_a
            | inr hr => exact hpos_r x hr
          · change (match memGet mem a with | some q => polyHeadCode q | none => 0) ::
              rest.map _ = polyHeadCode v :: vs.map polyHeadCode
            rw [hget, hmap_r]
          · intro q hq
            cases hq with
            | inl heq => rw [heq]; exact ⟨a, hget⟩
            | inr hr => exact hmem_r q hr

theorem exitCost_ge_50 {mem : Mem} {cost : Nat} {outs : List Nat} {finalCost : Nat}
    (hcol : collectOutputs mem cost outs = some (expectedList4, finalCost)) :
    50 ≤ outs.foldl (fun acc a => acc + addrCost a) 0 ∧
    (∀ q, InList q expectedList4 → ∃ a, memGet mem a = some q) := by
  obtain ⟨hlen, hpos, hmap, hmem⟩ := collectOutputs_extract hcol
  have hlen16 : outs.length = 16 := Eq.trans hlen rfl
  have hnd_codes : NoDupN (expectedList4.map polyHeadCode) :=
    allDistinct_to_NoDupN expectedList4_codes_distinct
  rw [← hmap] at hnd_codes
  have hnd_outs : NoDupN outs := nodup_of_nodup_map_nat _ hnd_codes
  have hf := foldl_addrCost_ge_tiers outs 0
  have hc0 := countGt_ge_sub hnd_outs hpos 0
  have hc1 := countGt_ge_sub hnd_outs hpos 1
  have hc4 := countGt_ge_sub hnd_outs hpos 4
  have hc9 := countGt_ge_sub hnd_outs hpos 9
  rw [hlen16] at hc0 hc1 hc4 hc9
  refine ⟨(by omega), hmem⟩

/-! ## 5. Trace Decomposition (`I_quad` vs `I_other`), Span & Input First-Reads -/

def QuadEq (p q : Poly) : Prop :=
  ∀ z z' : Nat → Bool, omegaPoly z z' p = omegaPoly z z' q

def QuadZero (p : Poly) : Prop :=
  ∀ z z' : Nat → Bool, omegaPoly z z' p = false

def InPool (mulProds older : List Poly) (x : Poly) : Prop :=
  QuadZero x ∨ (∃ m, InList m mulProds ∧ QuadEq x m) ∨ (∃ w, InList w older ∧ QuadEq x w)

theorem inPool_quadEq {mulProds older : List Poly} {x y : Poly}
    (hxy : QuadEq x y) (hy : InPool mulProds older y) :
    InPool mulProds older x := by
  cases hy with
  | inl hz => exact Or.inl (fun z z' => Eq.trans (hxy z z') (hz z z'))
  | inr hmw =>
    cases hmw with
    | inl hm =>
      obtain ⟨m, hm_in, hmy⟩ := hm
      exact Or.inr (Or.inl ⟨m, hm_in, fun z z' => Eq.trans (hxy z z') (hmy z z')⟩)
    | inr hw =>
      obtain ⟨w, hw_in, hwy⟩ := hw
      exact Or.inr (Or.inr ⟨w, hw_in, fun z z' => Eq.trans (hxy z z') (hwy z z')⟩)

theorem inPool_cons_mul {p : Poly} {mulProds older : List Poly} {x : Poly}
    (hx : InPool mulProds older x) : InPool (p :: mulProds) older x := by
  cases hx with
  | inl hz => exact Or.inl hz
  | inr hmw =>
    cases hmw with
    | inl hm =>
      obtain ⟨m, hm_in, hmx⟩ := hm
      exact Or.inr (Or.inl ⟨m, Or.inr hm_in, hmx⟩)
    | inr hw => exact Or.inr (Or.inr hw)

theorem inPool_cons_older {r : Poly} {mulProds older : List Poly} {x : Poly}
    (hx : InPool mulProds older x) : InPool mulProds (r :: older) x := by
  cases hx with
  | inl hz => exact Or.inl hz
  | inr hmw =>
    cases hmw with
    | inl hm => exact Or.inr (Or.inl hm)
    | inr hw =>
      obtain ⟨w, hw_in, hwx⟩ := hw
      exact Or.inr (Or.inr ⟨w, Or.inr hw_in, hwx⟩)

def GoodStack (mulProds : List Poly) : List Poly → Prop
  | [] => True
  | r :: older =>
    GoodStack mulProds older ∧
    ∃ u v, InPool mulProds older u ∧ InPool mulProds older v ∧
      ∀ z z', omegaPoly z z' r = bxor (omegaPoly z z' u) (omegaPoly z z' v)

theorem goodStack_cons_mul {p : Poly} {mulProds stack : List Poly}
    (hg : GoodStack mulProds stack) : GoodStack (p :: mulProds) stack := by
  induction stack with
  | nil => trivial
  | cons r older ih =>
    obtain ⟨hgo, u, v, hu, hv, hom⟩ := hg
    exact ⟨ih hgo, u, v, inPool_cons_mul hu, inPool_cons_mul hv, hom⟩

inductive OtherStep where
  | nonMul (reads : List Nat)
  | prodMul (s1 s2 : Nat) (v1 v2 prod : Poly)

def stepReads : OtherStep → List Nat
  | .nonMul rs => rs
  | .prodMul s1 s2 _ _ _ => [s1, s2]

def allOtherReads : List OtherStep → List Nat
  | [] => []
  | st :: rest => stepReads st ++ allOtherReads rest

def stepValid : OtherStep → Prop
  | .nonMul rs => ∀ r, InList r rs → 1 ≤ r
  | .prodMul s1 s2 v1 v2 prod =>
    1 ≤ s1 ∧ 1 ≤ s2 ∧ s1 ≠ s2 ∧
    ValidPoly v1 ∧ ValidPoly v2 ∧
    (∀ z z', omegaPoly z z' prod = bxor (linEval z v1 && linEval z' v2) (linEval z' v1 && linEval z v2))

def mulProdsAll (acc : List Poly) : List OtherStep → List Poly
  | [] => acc
  | .nonMul _ :: rest => mulProdsAll acc rest
  | .prodMul _ _ _ _ prod :: rest => mulProdsAll (prod :: acc) rest

def isInputPoly (u : Nat) : Poly → Bool
  | [([w], c)] => (w == u) && (c == (1 : Int))
  | _ => false

theorem isInputPoly_self (u : Nat) : isInputPoly u [([u], 1)] = true := by
  unfold isInputPoly
  rw [nat_beq_refl u]
  rfl

theorem eq_inputPoly_of_true {u : Nat} {q : Poly} (h : isInputPoly u q = true) :
    q = [([u], 1)] := by
  cases q with
  | nil => cases h
  | cons head rest =>
    cases rest with
    | cons _ _ => cases h
    | nil =>
      obtain ⟨m, c⟩ := head
      cases m with
      | nil => cases h
      | cons w ws =>
        cases ws with
        | cons _ _ => cases h
        | nil =>
          unfold isInputPoly at h
          have hw : w = u := nat_eq_of_beq (bool_and_left h)
          have hc : c = 1 := int_eq_one_of_beq (bool_and_right h)
          rw [hw, hc]

def stepMatchesInput (u a_u : Nat) : OtherStep → Bool
  | .nonMul rs => rs.contains a_u
  | .prodMul s1 s2 v1 v2 _ =>
    ((s1 == a_u) && isInputPoly u v1) || ((s2 == a_u) && isInputPoly u v2)

theorem addrcost_pair_ge_three {s1 s2 : Nat} (h1 : 1 ≤ s1) (h2 : 1 ≤ s2) (hne : s1 ≠ s2) :
    3 ≤ addrCost s1 + addrCost s2 := by
  have ht1 := addrCost_ge_tierLB s1
  have ht2 := addrCost_ge_tierLB s2
  unfold addrTierLB gtNat at ht1 ht2
  rw [if_pos (by omega : 0 < s1)] at ht1
  rw [if_pos (by omega : 0 < s2)] at ht2
  by_cases hs1 : 1 < s1
  · rw [if_pos hs1] at ht1
    omega
  · have hs2 : 1 < s2 := by omega
    rw [if_pos hs2] at ht2
    omega

/-- Single-pass trace decomposition of `runOps` into `I_quad` (`quadStack`) and `I_other` (`otherSteps`). -/
theorem runOps_decompose (ops : List Inst) (mem : Mem) (cost : Nat)
    (finalMem : Mem) (finalOpsCost : Nat)
    (mulProds0 quadStack0 : List Poly)
    (hmem_valid : ∀ a q, memGet mem a = some q → ValidPoly q)
    (hmem_pool : ∀ a q, memGet mem a = some q → InPool mulProds0 quadStack0 q)
    (hstack0 : GoodStack mulProds0 quadStack0)
    (hrun : runOps mem cost ops = some (finalMem, finalOpsCost)) :
    ∃ (quadAdded : Nat) (quadStackF : List Poly) (otherSteps : List OtherStep),
      quadStackF.length = quadStack0.length + quadAdded ∧
      3 * quadAdded + (allOtherReads otherSteps).foldl (fun acc a => acc + addrCost a) 0 ≤
        ops.foldl (fun acc i => acc + instReadCost i) 0 ∧
      (∀ st, InList st otherSteps → stepValid st) ∧
      GoodStack (mulProdsAll mulProds0 otherSteps) quadStackF ∧
      (∀ a q, memGet finalMem a = some q →
        ValidPoly q ∧ InPool (mulProdsAll mulProds0 otherSteps) quadStackF q) ∧
      (∀ u a_u,
        (∀ a q, memGet mem a = some q → hasVar u q = true → (a = a_u ∧ q = [([u], 1)])) →
        (∃ st, InList st otherSteps ∧ stepMatchesInput u a_u st = true) ∨
        (∀ a q, memGet finalMem a = some q → hasVar u q = true → (a = a_u ∧ q = [([u], 1)]))) := by
  induction ops generalizing mem cost mulProds0 quadStack0 with
  | nil =>
    unfold runOps at hrun
    injection hrun with hpair
    injection hpair with hm _
    rw [← hm]
    refine ⟨0, quadStack0, [], (by omega), (by decide), (fun _ h => by cases h), hstack0, ?_, ?_⟩
    · intro a q hq
      exact ⟨hmem_valid a q hq, hmem_pool a q hq⟩
    · intro u a_u hinv
      exact Or.inr hinv
  | cons inst rest ih =>
    unfold runOps at hrun
    cases hstep : stepInst mem cost inst with
    | none => rw [hstep] at hrun; cases hrun
    | some pair =>
      obtain ⟨mem', cost'⟩ := pair
      rw [hstep] at hrun
      have fold_cons : ∀ (is : List Inst) (init : Nat),
          is.foldl (fun acc i => acc + instReadCost i) init =
            init + is.foldl (fun acc i => acc + instReadCost i) 0 := by
        intro is
        induction is with
        | nil => intro init; dsimp only [List.foldl]; omega
        | cons i0 rs ihf =>
          intro init
          change rs.foldl _ (init + instReadCost i0) = init + rs.foldl _ (0 + instReadCost i0)
          rw [ihf (init + instReadCost i0), ihf (0 + instReadCost i0)]
          omega
      have fold_reads_app : ∀ (r1 r2 : List Nat),
          (r1 ++ r2).foldl (fun acc a => acc + addrCost a) 0 =
            r1.foldl (fun acc a => acc + addrCost a) 0 + r2.foldl (fun acc a => acc + addrCost a) 0 := by
        intro r1 r2
        have hgen : ∀ (xs : List Nat) (init : Nat),
            xs.foldl (fun acc a => acc + addrCost a) init =
              init + xs.foldl (fun acc a => acc + addrCost a) 0 := by
          intro xs
          induction xs with
          | nil => intro init; dsimp only [List.foldl]; omega
          | cons x0 rs ihx =>
            intro init
            change rs.foldl _ (init + addrCost x0) = init + rs.foldl _ (0 + addrCost x0)
            rw [ihx (init + addrCost x0), ihx (0 + addrCost x0)]
            omega
        induction r1 with
        | nil => dsimp only [List.nil_append, List.foldl]; omega
        | cons a0 r1' ihr =>
          change (r1' ++ r2).foldl _ (0 + addrCost a0) =
            r1'.foldl _ (0 + addrCost a0) + r2.foldl _ 0
          rw [hgen (r1' ++ r2), hgen r1', ihr]
          omega
      cases inst with
      | copy dst src =>
        unfold stepInst at hstep
        cases hds : (decide (dst < 1) || decide (src < 1)) with
        | true => rw [ite_true_bool hds] at hstep; cases hstep
        | false =>
          rw [ite_false_bool hds] at hstep
          cases hsrc : memGet mem src with
          | none => rw [hsrc] at hstep; cases hstep
          | some v =>
            rw [hsrc] at hstep
            injection hstep with hmp
            injection hmp with hmem' _
            rw [← hmem'] at hrun
            have hv_val : ValidPoly v := hmem_valid src v hsrc
            have hv_pool : InPool mulProds0 quadStack0 v := hmem_pool src v hsrc
            have hmem'_val : ∀ a q, memGet (memSet mem dst v) a = some q → ValidPoly q := by
              intro a q hq
              cases memGet_memSet_cases hq with
              | inl h => rw [h.2]; exact hv_val
              | inr h => exact hmem_valid a q h.2
            have hmem'_pool : ∀ a q, memGet (memSet mem dst v) a = some q → InPool mulProds0 quadStack0 q := by
              intro a q hq
              cases memGet_memSet_cases hq with
              | inl h => rw [h.2]; exact hv_pool
              | inr h => exact hmem_pool a q h.2
            obtain ⟨qa, qsf, osts, hlen, hcost, hval_st, hgs, hfmem, hinv_rec⟩ :=
              ih (memSet mem dst v) cost' mulProds0 quadStack0 hmem'_val hmem'_pool hstack0 hrun
            refine ⟨qa, qsf, .nonMul [src] :: osts, hlen, ?_, ?_, hgs, hfmem, ?_⟩
            · dsimp only [allOtherReads, stepReads, List.foldl, instReadCost]
              rw [fold_reads_app, fold_cons]
              dsimp only [List.foldl]
              omega
            · intro st hst
              cases hst with
              | inl heq =>
                rw [heq]
                intro r hr
                cases hr with
                | inl hreq => rw [hreq]; exact pos_of_lt_one_false (bool_or_false_right hds)
                | inr hf => cases hf
              | inr hr => exact hval_st st hr
            · intro u a_u hinv0
              cases hvu : hasVar u v with
              | true =>
                obtain ⟨hsrc_eq, _⟩ := hinv0 src v hsrc hvu
                left
                refine ⟨.nonMul [src], Or.inl rfl, ?_⟩
                unfold stepMatchesInput
                rw [hsrc_eq]
                simp
              | false =>
                have hinv' : ∀ a q, memGet (memSet mem dst v) a = some q → hasVar u q = true →
                    (a = a_u ∧ q = [([u], 1)]) := by
                  intro a q hq hqu
                  cases memGet_memSet_cases hq with
                  | inl h => rw [h.2] at hqu; rw [hvu] at hqu; cases hqu
                  | inr h => exact hinv0 a q h.2 hqu
                cases hinv_rec u a_u hinv' with
                | inl hex =>
                  obtain ⟨st, hst, hm⟩ := hex
                  exact Or.inl ⟨st, Or.inr hst, hm⟩
                | inr hall => exact Or.inr hall
      | add dst s1 s2 =>
        unfold stepInst at hstep
        cases hds : (decide (dst < 1) || decide (s1 < 1) || decide (s2 < 1)) with
        | true => rw [ite_true_bool hds] at hstep; cases hstep
        | false =>
          rw [ite_false_bool hds] at hstep
          have hds12 := bool_or_false_left hds
          have hs1_pos : 1 ≤ s1 := pos_of_lt_one_false (bool_or_false_right hds12)
          have hs2_pos : 1 ≤ s2 := pos_of_lt_one_false (bool_or_false_right hds)
          cases hg1 : memGet mem s1 with
          | none => rw [hg1] at hstep; cases hstep
          | some v1 =>
            rw [hg1] at hstep
            cases hg2 : memGet mem s2 with
            | none => rw [hg2] at hstep; cases hstep
            | some v2 =>
              rw [hg2] at hstep
              injection hstep with hmp
              injection hmp with hmem' _
              rw [← hmem'] at hrun
              let res := polyAdd v1 v2
              have hv1_val := hmem_valid s1 v1 hg1
              have hv2_val := hmem_valid s2 v2 hg2
              have hres_val : ValidPoly res := validPoly_polyAddSign 1 hv1_val hv2_val
              have hmem'_val : ∀ a q, memGet (memSet mem dst res) a = some q → ValidPoly q := by
                intro a q hq
                cases memGet_memSet_cases hq with
                | inl h => rw [h.2]; exact hres_val
                | inr h => exact hmem_valid a q h.2
              by_cases hquad : (s1 ≠ s2 ∧ ¬ QuadZero v1 ∧ ¬ QuadZero v2)
              · obtain ⟨hsne, hnq1, hnq2⟩ := hquad
                have hgs1 : GoodStack mulProds0 (res :: quadStack0) :=
                  ⟨hstack0, v1, v2, hmem_pool s1 v1 hg1, hmem_pool s2 v2 hg2,
                    fun z z' => omegaPoly_polyAdd z z' v1 v2⟩
                have hmem'_pool : ∀ a q, memGet (memSet mem dst res) a = some q →
                    InPool mulProds0 (res :: quadStack0) q := by
                  intro a q hq
                  cases memGet_memSet_cases hq with
                  | inl h =>
                    rw [h.2]
                    exact Or.inr (Or.inr ⟨res, Or.inl rfl, fun _ _ => rfl⟩)
                  | inr h => exact inPool_cons_older (hmem_pool a q h.2)
                obtain ⟨qa, qsf, osts, hlen, hcost, hval_st, hgs, hfmem, hinv_rec⟩ :=
                  ih (memSet mem dst res) cost' mulProds0 (res :: quadStack0) hmem'_val hmem'_pool hgs1 hrun
                have hpair3 := addrcost_pair_ge_three hs1_pos hs2_pos hsne
                refine ⟨qa + 1, qsf, osts, ?_, ?_, hval_st, hgs, hfmem, ?_⟩
                · simp only [List.length_cons] at hlen
                  omega
                · dsimp only [List.foldl, instReadCost]
                  rw [fold_cons]
                  omega
                · intro u a_u hinv0
                  have hv1_u : hasVar u v1 = false := by
                    cases h1 : hasVar u v1 with
                    | false => rfl
                    | true =>
                      obtain ⟨_, hv1_eq⟩ := hinv0 s1 v1 hg1 h1
                      exact False.elim (hnq1 (by rw [hv1_eq]; intro _ _; rfl))
                  have hv2_u : hasVar u v2 = false := by
                    cases h2 : hasVar u v2 with
                    | false => rfl
                    | true =>
                      obtain ⟨_, hv2_eq⟩ := hinv0 s2 v2 hg2 h2
                      exact False.elim (hnq2 (by rw [hv2_eq]; intro _ _; rfl))
                  have hres_u : hasVar u res = false := hasVar_polyAddSign_false 1 hv1_u hv2_u
                  have hinv' : ∀ a q, memGet (memSet mem dst res) a = some q → hasVar u q = true →
                      (a = a_u ∧ q = [([u], 1)]) := by
                    intro a q hq hqu
                    cases memGet_memSet_cases hq with
                    | inl h => rw [h.2] at hqu; rw [hres_u] at hqu; cases hqu
                    | inr h => exact hinv0 a q h.2 hqu
                  exact hinv_rec u a_u hinv'
              · have hres_pool : InPool mulProds0 quadStack0 res := by
                  by_cases hs12 : s1 = s2
                  · rw [hs12] at hg1
                    have hv12 : v1 = v2 := by rw [hg1] at hg2; injection hg2
                    refine Or.inl (fun z z' => ?_)
                    dsimp only [res]
                    rw [hv12, omegaPoly_polyAdd, bxor_self]
                  · by_cases hqz1 : QuadZero v1
                    · refine inPool_quadEq (fun z z' => ?_) (hmem_pool s2 v2 hg2)
                      dsimp only [res]
                      rw [omegaPoly_polyAdd, hqz1 z z', bxor_false_left]
                    · have hqz2 : QuadZero v2 := by
                        by_cases hqz2' : QuadZero v2
                        · exact hqz2'
                        · exact False.elim (hquad ⟨hs12, hqz1, hqz2'⟩)
                      refine inPool_quadEq (fun z z' => ?_) (hmem_pool s1 v1 hg1)
                      dsimp only [res]
                      rw [omegaPoly_polyAdd, hqz2 z z', bxor_false_right]
                have hmem'_pool : ∀ a q, memGet (memSet mem dst res) a = some q →
                    InPool mulProds0 quadStack0 q := by
                  intro a q hq
                  cases memGet_memSet_cases hq with
                  | inl h => rw [h.2]; exact hres_pool
                  | inr h => exact hmem_pool a q h.2
                obtain ⟨qa, qsf, osts, hlen, hcost, hval_st, hgs, hfmem, hinv_rec⟩ :=
                  ih (memSet mem dst res) cost' mulProds0 quadStack0 hmem'_val hmem'_pool hstack0 hrun
                refine ⟨qa, qsf, .nonMul [s1, s2] :: osts, hlen, ?_, ?_, hgs, hfmem, ?_⟩
                · dsimp only [allOtherReads, stepReads, List.foldl, instReadCost]
                  rw [fold_reads_app, fold_cons]
                  dsimp only [List.foldl]
                  omega
                · intro st hst
                  cases hst with
                  | inl heq =>
                    rw [heq]
                    intro r hr
                    cases hr with
                    | inl h1 => rw [h1]; exact hs1_pos
                    | inr hr2 =>
                      cases hr2 with
                      | inl h2 => rw [h2]; exact hs2_pos
                      | inr hf => cases hf
                  | inr hr => exact hval_st st hr
                · intro u a_u hinv0
                  cases h1 : hasVar u v1 with
                  | true =>
                    obtain ⟨hs1_eq, _⟩ := hinv0 s1 v1 hg1 h1
                    left
                    refine ⟨.nonMul [s1, s2], Or.inl rfl, ?_⟩
                    unfold stepMatchesInput
                    rw [hs1_eq]; simp
                  | false =>
                    cases h2 : hasVar u v2 with
                    | true =>
                      obtain ⟨hs2_eq, _⟩ := hinv0 s2 v2 hg2 h2
                      left
                      refine ⟨.nonMul [s1, s2], Or.inl rfl, ?_⟩
                      unfold stepMatchesInput
                      rw [hs2_eq]; simp
                    | false =>
                      have hres_u : hasVar u res = false := hasVar_polyAddSign_false 1 h1 h2
                      have hinv' : ∀ a q, memGet (memSet mem dst res) a = some q → hasVar u q = true →
                          (a = a_u ∧ q = [([u], 1)]) := by
                        intro a q hq hqu
                        cases memGet_memSet_cases hq with
                        | inl h => rw [h.2] at hqu; rw [hres_u] at hqu; cases hqu
                        | inr h => exact hinv0 a q h.2 hqu
                      cases hinv_rec u a_u hinv' with
                      | inl hex =>
                        obtain ⟨st, hst, hm⟩ := hex
                        exact Or.inl ⟨st, Or.inr hst, hm⟩
                      | inr hall => exact Or.inr hall
      | sub dst s1 s2 =>
        unfold stepInst at hstep
        cases hds : (decide (dst < 1) || decide (s1 < 1) || decide (s2 < 1)) with
        | true => rw [ite_true_bool hds] at hstep; cases hstep
        | false =>
          rw [ite_false_bool hds] at hstep
          have hds12 := bool_or_false_left hds
          have hs1_pos : 1 ≤ s1 := pos_of_lt_one_false (bool_or_false_right hds12)
          have hs2_pos : 1 ≤ s2 := pos_of_lt_one_false (bool_or_false_right hds)
          cases hg1 : memGet mem s1 with
          | none => rw [hg1] at hstep; cases hstep
          | some v1 =>
            rw [hg1] at hstep
            cases hg2 : memGet mem s2 with
            | none => rw [hg2] at hstep; cases hstep
            | some v2 =>
              rw [hg2] at hstep
              injection hstep with hmp
              injection hmp with hmem' _
              rw [← hmem'] at hrun
              let res := polySub v1 v2
              have hv1_val := hmem_valid s1 v1 hg1
              have hv2_val := hmem_valid s2 v2 hg2
              have hres_val : ValidPoly res := validPoly_polyAddSign (-1) hv1_val hv2_val
              have hmem'_val : ∀ a q, memGet (memSet mem dst res) a = some q → ValidPoly q := by
                intro a q hq
                cases memGet_memSet_cases hq with
                | inl h => rw [h.2]; exact hres_val
                | inr h => exact hmem_valid a q h.2
              by_cases hquad : (s1 ≠ s2 ∧ ¬ QuadZero v1 ∧ ¬ QuadZero v2)
              · obtain ⟨hsne, hnq1, hnq2⟩ := hquad
                have hgs1 : GoodStack mulProds0 (res :: quadStack0) :=
                  ⟨hstack0, v1, v2, hmem_pool s1 v1 hg1, hmem_pool s2 v2 hg2,
                    fun z z' => omegaPoly_polySub z z' v1 v2⟩
                have hmem'_pool : ∀ a q, memGet (memSet mem dst res) a = some q →
                    InPool mulProds0 (res :: quadStack0) q := by
                  intro a q hq
                  cases memGet_memSet_cases hq with
                  | inl h =>
                    rw [h.2]
                    exact Or.inr (Or.inr ⟨res, Or.inl rfl, fun _ _ => rfl⟩)
                  | inr h => exact inPool_cons_older (hmem_pool a q h.2)
                obtain ⟨qa, qsf, osts, hlen, hcost, hval_st, hgs, hfmem, hinv_rec⟩ :=
                  ih (memSet mem dst res) cost' mulProds0 (res :: quadStack0) hmem'_val hmem'_pool hgs1 hrun
                have hpair3 := addrcost_pair_ge_three hs1_pos hs2_pos hsne
                refine ⟨qa + 1, qsf, osts, ?_, ?_, hval_st, hgs, hfmem, ?_⟩
                · simp only [List.length_cons] at hlen
                  omega
                · dsimp only [List.foldl, instReadCost]
                  rw [fold_cons]
                  omega
                · intro u a_u hinv0
                  have hv1_u : hasVar u v1 = false := by
                    cases h1 : hasVar u v1 with
                    | false => rfl
                    | true =>
                      obtain ⟨_, hv1_eq⟩ := hinv0 s1 v1 hg1 h1
                      exact False.elim (hnq1 (by rw [hv1_eq]; intro _ _; rfl))
                  have hv2_u : hasVar u v2 = false := by
                    cases h2 : hasVar u v2 with
                    | false => rfl
                    | true =>
                      obtain ⟨_, hv2_eq⟩ := hinv0 s2 v2 hg2 h2
                      exact False.elim (hnq2 (by rw [hv2_eq]; intro _ _; rfl))
                  have hres_u : hasVar u res = false := hasVar_polyAddSign_false (-1) hv1_u hv2_u
                  have hinv' : ∀ a q, memGet (memSet mem dst res) a = some q → hasVar u q = true →
                      (a = a_u ∧ q = [([u], 1)]) := by
                    intro a q hq hqu
                    cases memGet_memSet_cases hq with
                    | inl h => rw [h.2] at hqu; rw [hres_u] at hqu; cases hqu
                    | inr h => exact hinv0 a q h.2 hqu
                  exact hinv_rec u a_u hinv'
              · have hres_pool : InPool mulProds0 quadStack0 res := by
                  by_cases hs12 : s1 = s2
                  · rw [hs12] at hg1
                    have hv12 : v1 = v2 := by rw [hg1] at hg2; injection hg2
                    refine Or.inl (fun z z' => ?_)
                    dsimp only [res]
                    rw [hv12, omegaPoly_polySub, bxor_self]
                  · by_cases hqz1 : QuadZero v1
                    · refine inPool_quadEq (fun z z' => ?_) (hmem_pool s2 v2 hg2)
                      dsimp only [res]
                      rw [omegaPoly_polySub, hqz1 z z', bxor_false_left]
                    · have hqz2 : QuadZero v2 := by
                        by_cases hqz2' : QuadZero v2
                        · exact hqz2'
                        · exact False.elim (hquad ⟨hs12, hqz1, hqz2'⟩)
                      refine inPool_quadEq (fun z z' => ?_) (hmem_pool s1 v1 hg1)
                      dsimp only [res]
                      rw [omegaPoly_polySub, hqz2 z z', bxor_false_right]
                have hmem'_pool : ∀ a q, memGet (memSet mem dst res) a = some q →
                    InPool mulProds0 quadStack0 q := by
                  intro a q hq
                  cases memGet_memSet_cases hq with
                  | inl h => rw [h.2]; exact hres_pool
                  | inr h => exact hmem_pool a q h.2
                obtain ⟨qa, qsf, osts, hlen, hcost, hval_st, hgs, hfmem, hinv_rec⟩ :=
                  ih (memSet mem dst res) cost' mulProds0 quadStack0 hmem'_val hmem'_pool hstack0 hrun
                refine ⟨qa, qsf, .nonMul [s1, s2] :: osts, hlen, ?_, ?_, hgs, hfmem, ?_⟩
                · dsimp only [allOtherReads, stepReads, List.foldl, instReadCost]
                  rw [fold_reads_app, fold_cons]
                  dsimp only [List.foldl]
                  omega
                · intro st hst
                  cases hst with
                  | inl heq =>
                    rw [heq]
                    intro r hr
                    cases hr with
                    | inl h1 => rw [h1]; exact hs1_pos
                    | inr hr2 =>
                      cases hr2 with
                      | inl h2 => rw [h2]; exact hs2_pos
                      | inr hf => cases hf
                  | inr hr => exact hval_st st hr
                · intro u a_u hinv0
                  cases h1 : hasVar u v1 with
                  | true =>
                    obtain ⟨hs1_eq, _⟩ := hinv0 s1 v1 hg1 h1
                    left
                    refine ⟨.nonMul [s1, s2], Or.inl rfl, ?_⟩
                    unfold stepMatchesInput
                    rw [hs1_eq]; simp
                  | false =>
                    cases h2 : hasVar u v2 with
                    | true =>
                      obtain ⟨hs2_eq, _⟩ := hinv0 s2 v2 hg2 h2
                      left
                      refine ⟨.nonMul [s1, s2], Or.inl rfl, ?_⟩
                      unfold stepMatchesInput
                      rw [hs2_eq]; simp
                    | false =>
                      have hres_u : hasVar u res = false := hasVar_polyAddSign_false (-1) h1 h2
                      have hinv' : ∀ a q, memGet (memSet mem dst res) a = some q → hasVar u q = true →
                          (a = a_u ∧ q = [([u], 1)]) := by
                        intro a q hq hqu
                        cases memGet_memSet_cases hq with
                        | inl h => rw [h.2] at hqu; rw [hres_u] at hqu; cases hqu
                        | inr h => exact hinv0 a q h.2 hqu
                      cases hinv_rec u a_u hinv' with
                      | inl hex =>
                        obtain ⟨st, hst, hm⟩ := hex
                        exact Or.inl ⟨st, Or.inr hst, hm⟩
                      | inr hall => exact Or.inr hall
      | mul dst s1 s2 =>
        unfold stepInst at hstep
        cases hds : (decide (dst < 1) || decide (s1 < 1) || decide (s2 < 1)) with
        | true => rw [ite_true_bool hds] at hstep; cases hstep
        | false =>
          rw [ite_false_bool hds] at hstep
          have hds12 := bool_or_false_left hds
          have hs1_pos : 1 ≤ s1 := pos_of_lt_one_false (bool_or_false_right hds12)
          have hs2_pos : 1 ≤ s2 := pos_of_lt_one_false (bool_or_false_right hds)
          cases hg1 : memGet mem s1 with
          | none => rw [hg1] at hstep; cases hstep
          | some v1 =>
            rw [hg1] at hstep
            cases hg2 : memGet mem s2 with
            | none => rw [hg2] at hstep; cases hstep
            | some v2 =>
              rw [hg2] at hstep
              cases hmul : polyMulChecked v1 v2 with
              | none => rw [hmul] at hstep; cases hstep
              | some prod =>
                rw [hmul] at hstep
                injection hstep with hmp
                injection hmp with hmem' _
                rw [← hmem'] at hrun
                have hv1_val := hmem_valid s1 v1 hg1
                have hv2_val := hmem_valid s2 v2 hg2
                have hprod_val : ValidPoly prod := validPoly_polyMulChecked hv1_val hv2_val hmul
                obtain ⟨_, hprod_om⟩ := polyMulChecked_hom hv1_val hv2_val hmul
                have hmem'_val : ∀ a q, memGet (memSet mem dst prod) a = some q → ValidPoly q := by
                  intro a q hq
                  cases memGet_memSet_cases hq with
                  | inl h => rw [h.2]; exact hprod_val
                  | inr h => exact hmem_valid a q h.2
                by_cases hsne : s1 ≠ s2
                · have hgs1 : GoodStack (prod :: mulProds0) quadStack0 := goodStack_cons_mul hstack0
                  have hmem'_pool : ∀ a q, memGet (memSet mem dst prod) a = some q →
                      InPool (prod :: mulProds0) quadStack0 q := by
                    intro a q hq
                    cases memGet_memSet_cases hq with
                    | inl h =>
                      rw [h.2]
                      exact Or.inr (Or.inl ⟨prod, Or.inl rfl, fun _ _ => rfl⟩)
                    | inr h => exact inPool_cons_mul (hmem_pool a q h.2)
                  obtain ⟨qa, qsf, osts, hlen, hcost, hval_st, hgs, hfmem, hinv_rec⟩ :=
                    ih (memSet mem dst prod) cost' (prod :: mulProds0) quadStack0 hmem'_val hmem'_pool hgs1 hrun
                  refine ⟨qa, qsf, .prodMul s1 s2 v1 v2 prod :: osts, hlen, ?_, ?_, hgs, hfmem, ?_⟩
                  · dsimp only [allOtherReads, stepReads, List.foldl, instReadCost]
                    rw [fold_reads_app, fold_cons]
                    dsimp only [List.foldl]
                    omega
                  · intro st hst
                    cases hst with
                    | inl heq =>
                      rw [heq]
                      exact ⟨hs1_pos, hs2_pos, hsne, hv1_val, hv2_val, hprod_om⟩
                    | inr hr => exact hval_st st hr
                  · intro u a_u hinv0
                    cases h1 : hasVar u v1 with
                    | true =>
                      obtain ⟨hs1_eq, hv1_eq⟩ := hinv0 s1 v1 hg1 h1
                      left
                      refine ⟨.prodMul s1 s2 v1 v2 prod, Or.inl rfl, ?_⟩
                      unfold stepMatchesInput
                      rw [hs1_eq, hv1_eq, nat_beq_refl a_u, isInputPoly_self u]
                      rfl
                    | false =>
                      cases h2 : hasVar u v2 with
                      | true =>
                        obtain ⟨hs2_eq, hv2_eq⟩ := hinv0 s2 v2 hg2 h2
                        left
                        refine ⟨.prodMul s1 s2 v1 v2 prod, Or.inl rfl, ?_⟩
                        unfold stepMatchesInput
                        rw [hs2_eq, hv2_eq, nat_beq_refl a_u, isInputPoly_self u]
                        cases ((s1 == a_u) && isInputPoly u v1) <;> rfl
                      | false =>
                        have hprod_u : hasVar u prod = false := hasVar_polyMulChecked_false h1 h2 hmul
                        have hinv' : ∀ a q, memGet (memSet mem dst prod) a = some q → hasVar u q = true →
                            (a = a_u ∧ q = [([u], 1)]) := by
                          intro a q hq hqu
                          cases memGet_memSet_cases hq with
                          | inl h => rw [h.2] at hqu; rw [hprod_u] at hqu; cases hqu
                          | inr h => exact hinv0 a q h.2 hqu
                        cases hinv_rec u a_u hinv' with
                        | inl hex =>
                          obtain ⟨st, hst, hm⟩ := hex
                          exact Or.inl ⟨st, Or.inr hst, hm⟩
                        | inr hall => exact Or.inr hall
                · have hs12 : s1 = s2 := by
                    by_cases heq : s1 = s2
                    · exact heq
                    · exact False.elim (hsne heq)
                  rw [hs12] at hg1
                  have hv12 : v1 = v2 := by rw [hg1] at hg2; injection hg2
                  have hprod_pool : InPool mulProds0 quadStack0 prod := by
                    refine Or.inl (fun z z' => ?_)
                    rw [hprod_om z z', hv12, and_comm_bool (linEval z' v2) (linEval z v2), bxor_self]
                  have hmem'_pool : ∀ a q, memGet (memSet mem dst prod) a = some q →
                      InPool mulProds0 quadStack0 q := by
                    intro a q hq
                    cases memGet_memSet_cases hq with
                    | inl h => rw [h.2]; exact hprod_pool
                    | inr h => exact hmem_pool a q h.2
                  obtain ⟨qa, qsf, osts, hlen, hcost, hval_st, hgs, hfmem, hinv_rec⟩ :=
                    ih (memSet mem dst prod) cost' mulProds0 quadStack0 hmem'_val hmem'_pool hstack0 hrun
                  refine ⟨qa, qsf, .nonMul [s1, s2] :: osts, hlen, ?_, ?_, hgs, hfmem, ?_⟩
                  · dsimp only [allOtherReads, stepReads, List.foldl, instReadCost]
                    rw [fold_reads_app, fold_cons]
                    dsimp only [List.foldl]
                    omega
                  · intro st hst
                    cases hst with
                    | inl heq =>
                      rw [heq]
                      intro r hr
                      cases hr with
                      | inl h1 => rw [h1]; exact hs1_pos
                      | inr hr2 =>
                        cases hr2 with
                        | inl h2 => rw [h2]; exact hs2_pos
                        | inr hf => cases hf
                    | inr hr => exact hval_st st hr
                  · intro u a_u hinv0
                    cases h1 : hasVar u v1 with
                    | true =>
                      obtain ⟨hs1_eq, _⟩ := hinv0 s1 v1 hg1 h1
                      left
                      refine ⟨.nonMul [s1, s2], Or.inl rfl, ?_⟩
                      unfold stepMatchesInput
                      rw [hs1_eq]; simp
                    | false =>
                      cases h2 : hasVar u v2 with
                      | true =>
                        obtain ⟨hs2_eq, _⟩ := hinv0 s2 v2 hg2 h2
                        left
                        refine ⟨.nonMul [s1, s2], Or.inl rfl, ?_⟩
                        unfold stepMatchesInput
                        rw [hs2_eq]; simp
                      | false =>
                        have hprod_u : hasVar u prod = false := hasVar_polyMulChecked_false h1 h2 hmul
                        have hinv' : ∀ a q, memGet (memSet mem dst prod) a = some q → hasVar u q = true →
                            (a = a_u ∧ q = [([u], 1)]) := by
                          intro a q hq hqu
                          cases memGet_memSet_cases hq with
                          | inl h => rw [h.2] at hqu; rw [hprod_u] at hqu; cases hqu
                          | inr h => exact hinv0 a q h.2 hqu
                        cases hinv_rec u a_u hinv' with
                        | inl hex =>
                          obtain ⟨st, hst, hm⟩ := hex
                          exact Or.inl ⟨st, Or.inr hst, hm⟩
                        | inr hall => exact Or.inr hall

/-! ### Initial Memory (`initMem`) & Output Variable Witnesses -/

theorem initMem_valid_and_pool (ins vs : List Nat) (a : Nat) (q : Poly)
    (h : memGet (List.zip ins (vs.map (fun u => [([u], (1 : Int))]))) a = some q) :
    ValidPoly q ∧ InPool [] [] q ∧ ∃ u, InList u vs ∧ q = [([u], 1)] := by
  induction ins generalizing vs with
  | nil =>
    unfold memGet at h
    cases h
  | cons a0 ins' ih =>
    cases vs with
    | nil =>
      unfold memGet at h
      cases h
    | cons v0 vs' =>
      unfold memGet at h
      cases ha : (a0 == a) with
      | true =>
        have hf : List.find? (fun kv => kv.1 == a)
            ((a0, [([v0], (1 : Int))]) :: List.zip ins' (vs'.map (fun u => [([u], 1)]))) =
            some (a0, [([v0], 1)]) := by
          unfold List.find?
          change (match (a0 == a) with | true => some (a0, [([v0], 1)]) | false => _) = _
          rw [ha]
        rw [hf] at h
        injection h with hq
        rw [← hq]
        refine ⟨?_, Or.inl (fun _ _ => rfl), v0, Or.inl rfl, rfl⟩
        intro mc hmc
        cases hmc with
        | inl heq => rw [heq]; exact ⟨(by decide), Or.inl rfl⟩
        | inr hf0 => cases hf0
      | false =>
        have hf : List.find? (fun kv => kv.1 == a)
            ((a0, [([v0], (1 : Int))]) :: List.zip ins' (vs'.map (fun u => [([u], 1)]))) =
            List.find? (fun kv => kv.1 == a) (List.zip ins' (vs'.map (fun u => [([u], 1)]))) := by
          unfold List.find?
          change (match (a0 == a) with | true => some (a0, [([v0], 1)]) | false => _) = _
          rw [ha]
        rw [hf] at h
        obtain ⟨hv, hp, u, hu, hqu⟩ := ih vs' h
        exact ⟨hv, hp, u, Or.inr hu, hqu⟩

theorem hasVar_singleton_iff (u v : Nat) :
    hasVar u [([v], (1 : Int))] = (v == u) := by
  unfold hasVar monomHasVar
  cases (v == u) <;> rfl

theorem initMem_var_unique (ins vs : List Nat)
    (hlen : ins.length = vs.length) (hnd_v : NoDupN vs)
    (k : Nat) (hk : k < ins.length) :
    let a_k := nthDef 0 ins k
    let u_k := nthDef 0 vs k
    ∀ a q, memGet (List.zip ins (vs.map (fun u => [([u], (1 : Int))]))) a = some q →
      hasVar u_k q = true → (a = a_k ∧ q = [([u_k], 1)]) := by
  induction ins generalizing vs k with
  | nil => cases hk
  | cons a0 ins' ih =>
    cases vs with
    | nil => cases hlen
    | cons v0 vs' =>
      obtain ⟨hne_v0, hnd_vs'⟩ := hnd_v
      simp only [List.length_cons] at hlen
      have hlen' : ins'.length = vs'.length := by omega
      cases k with
      | zero =>
        intro a q hget hvu
        unfold memGet at hget
        cases ha : (a0 == a) with
        | true =>
          have hf : List.find? (fun kv => kv.1 == a)
              ((a0, [([v0], (1 : Int))]) :: List.zip ins' (vs'.map (fun u => [([u], 1)]))) =
              some (a0, [([v0], 1)]) := by
            unfold List.find?
            change (match (a0 == a) with | true => _ | false => _) = _
            rw [ha]
          rw [hf] at hget
          injection hget with hq
          exact ⟨(nat_eq_of_beq ha).symm, hq.symm⟩
        | false =>
          have hf : List.find? (fun kv => kv.1 == a)
              ((a0, [([v0], (1 : Int))]) :: List.zip ins' (vs'.map (fun u => [([u], 1)]))) =
              List.find? (fun kv => kv.1 == a) (List.zip ins' (vs'.map (fun u => [([u], 1)]))) := by
            unfold List.find?
            change (match (a0 == a) with | true => _ | false => _) = _
            rw [ha]
          rw [hf] at hget
          obtain ⟨_, _, u', hu', hqu'⟩ := initMem_valid_and_pool ins' vs' a q hget
          rw [hqu', hasVar_singleton_iff] at hvu
          have huv : u' = v0 := nat_eq_of_beq hvu
          exact False.elim (hne_v0 u' hu' huv)
      | succ k' =>
        simp only [List.length_cons] at hk
        have hk' : k' < ins'.length := by omega
        have hk'_vs : k' < vs'.length := by omega
        have huk_in : InList (nthDef 0 vs' k') vs' := nthDef_inList 0 vs' k' hk'_vs
        have huk_ne : nthDef 0 vs' k' ≠ v0 := hne_v0 _ huk_in
        intro a q hget hvu
        unfold memGet at hget
        cases ha : (a0 == a) with
        | true =>
          have hf : List.find? (fun kv => kv.1 == a)
              ((a0, [([v0], (1 : Int))]) :: List.zip ins' (vs'.map (fun u => [([u], 1)]))) =
              some (a0, [([v0], 1)]) := by
            unfold List.find?
            change (match (a0 == a) with | true => _ | false => _) = _
            rw [ha]
          rw [hf] at hget
          injection hget with hq
          change hasVar (nthDef 0 vs' k') q = true at hvu
          rw [← hq, hasVar_singleton_iff] at hvu
          exact False.elim (huk_ne (nat_eq_of_beq hvu).symm)
        | false =>
          have hf : List.find? (fun kv => kv.1 == a)
              ((a0, [([v0], (1 : Int))]) :: List.zip ins' (vs'.map (fun u => [([u], 1)]))) =
              List.find? (fun kv => kv.1 == a) (List.zip ins' (vs'.map (fun u => [([u], 1)]))) := by
            unfold List.find?
            change (match (a0 == a) with | true => _ | false => _) = _
            rw [ha]
          rw [hf] at hget
          exact ih vs' hlen' hnd_vs' k' hk' a q hget hvu

def witnessOutIdx (u : Nat) : Nat :=
  if u < 16 then 4 * (u / 4) else (u - 16) % 4

def witnessOutForVar (u : Nat) : Poly :=
  nthDef [] expectedList4 (witnessOutIdx u)

def checkWitnessOutAll32 : Bool :=
  symVars32.all (fun u =>
    decide (witnessOutIdx u < 16) &&
    hasVar u (witnessOutForVar u) &&
    !(isInputPoly u (witnessOutForVar u)))

theorem checkWitnessOutAll32_true : checkWitnessOutAll32 = true := rfl

theorem nthDef_symVars32 (k : Nat) (hk : k < 32) : nthDef 0 symVars32 k = k := by
  match k with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl
  | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl
  | 16 => rfl | 17 => rfl | 18 => rfl | 19 => rfl | 20 => rfl | 21 => rfl | 22 => rfl | 23 => rfl
  | 24 => rfl | 25 => rfl | 26 => rfl | 27 => rfl | 28 => rfl | 29 => rfl | 30 => rfl | 31 => rfl
  | _ + 32 => omega

theorem lt_16_of_decide {n : Nat} (h : decide (n < 16) = true) : n < 16 := by
  match n with
  | 0 => omega | 1 => omega | 2 => omega | 3 => omega
  | 4 => omega | 5 => omega | 6 => omega | 7 => omega
  | 8 => omega | 9 => omega | 10 => omega | 11 => omega
  | 12 => omega | 13 => omega | 14 => omega | 15 => omega
  | _ + 16 => cases h

theorem witnessOut_props (u : Nat) (hu : u < 32) :
    InList (witnessOutForVar u) expectedList4 ∧
    hasVar u (witnessOutForVar u) = true ∧
    witnessOutForVar u ≠ [([u], 1)] := by
  have hall_prop : ∀ v, InList v symVars32 →
      (decide (witnessOutIdx v < 16) &&
       hasVar v (witnessOutForVar v) &&
       !(isInputPoly v (witnessOutForVar v))) = true := by
    have hc := checkWitnessOutAll32_true
    unfold checkWitnessOutAll32 at hc
    clear hu u
    induction symVars32 with
    | nil => intro _ h; cases h
    | cons x rest ih =>
      have hx := bool_and_left hc
      have hr := bool_and_right hc
      intro v hv
      cases hv with
      | inl heq => rw [heq]; exact hx
      | inr hm => exact ih hr v hm
  have hu_in : InList u symVars32 := by
    have h1 := nthDef_inList 0 symVars32 u (by rw [symVars32_length]; exact hu)
    rw [nthDef_symVars32 u hu] at h1
    exact h1
  have hp := hall_prop u hu_in
  have hp12 := bool_and_left hp
  have hc1 := lt_16_of_decide (bool_and_left hp12)
  have hc2 := bool_and_right hp12
  have hc3 := bool_not_eq_true (bool_and_right hp)
  have hexp_len : expectedList4.length = 16 := rfl
  refine ⟨nthDef_inList [] expectedList4 (witnessOutIdx u) (by rw [hexp_len]; exact hc1), hc2, ?_⟩
  intro heq
  rw [heq, isInputPoly_self u] at hc3
  cases hc3

end Matmul4x4.Proofs.Algebra
