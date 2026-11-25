/-
  F_2 Exterior / Multilinear Algebra on `Spec.Poly` (`LinVec` & `QuadForm`):
  1. Exact homomorphism from `Spec.Poly` (`polyAdd`, `polySub`, `polyMulChecked`) to `(LinVec, QuadForm)`
     without needing canonical-order assumptions on `Poly`.
  2. Exact structure of `expectedMatmulOutputs 4`: 16 linearly independent outputs (`NoDup p.outputs`),
     every non-zero output combination has `imDim ≥ 8` (`¬ ImDimLe ω 7`).
  3. F_{16} companion-field Plotkin rank bound: spanning all 16 outputs with wedges `u_t ∧ v_t`
     forces `wedges.length ≥ 30`.
-/
import Matmul4x4.Locked.Spec
import Matmul4x4.Proofs.Pigeonhole
import Matmul4x4.Proofs.TierDecomp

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
  add_assoc x y z := by funext i; exact bxor_assoc (x i) (y i)
  add_self x := by funext i; exact bxor_self (x i)

def qZero : QuadForm := fun _ _ => false
def qAdd (q1 q2 : QuadForm) : QuadForm := fun a b => bxor (q1 a b) (q2 a b)
def qScale (b : Bool) (q : QuadForm) : QuadForm := fun a b => b && q a b

def quadXorMod : XorMod QuadForm where
  zero := qZero
  add := qAdd
  add_zero x := by funext a b; exact bxor_false (x a b)
  zero_add x := by funext a b; exact false_bxor (x a b)
  add_comm x y := by funext a b; exact bxor_comm (x a b) (y a b)
  add_assoc x y z := by funext a b; exact bxor_assoc (x a b) (y a b)
  add_self x := by funext a b; exact bxor_self (x a b)

def wedge (u v : LinVec) : QuadForm :=
  fun a b => bxor (u a && v b) (u b && v a)

def iota (q : QuadForm) (r : Fin 32) : LinVec :=
  fun c => q r c

theorem wedge_self (u : LinVec) : wedge u u = qZero := by
  funext a b; unfold wedge qZero
  rw [Bool.and_comm (u a) (u b), bxor_self]

theorem iota_wedge (u v : LinVec) (r : Fin 32) :
    iota (wedge u v) r = vAdd (vScale (u r) v) (vScale (v r) u) := rfl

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
  refine ⟨gs1 ++ gs2, by simp; omega, ?_⟩
  intro r
  have hiota : iota (qAdd q1 q2) r = vAdd (iota q1 r) (iota q2 r) := rfl
  rw [hiota]
  apply inSpan_add linXorMod (gs1 ++ gs2)
  · exact inSpan_mono linXorMod gs1
      (fun g hg => inSpan_mem linXorMod (gs1 ++ gs2) (List.mem_append_left gs2 hg)) (hs1 r)
  · exact inSpan_mono linXorMod gs2
      (fun g hg => inSpan_mem linXorMod (gs1 ++ gs2) (List.mem_append_right gs1 hg)) (hs2 r)

/-! ### Part 2: Parity Homomorphism on `Spec.Poly` -/

def intOdd (c : Int) : Bool := decide (c % 2 ≠ 0)

theorem intOdd_zero : intOdd 0 = false := by decide

theorem intOdd_add (a b : Int) : intOdd (a + b) = bxor (intOdd a) (intOdd b) := by
  unfold intOdd
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0 <;> simp [bxor] <;> omega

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

theorem coeffMod2_polyInsert (target m : Monom) (c : Int) :
    ∀ (p : Poly),
      coeffMod2 target (polyInsert m c p) = bxor (m == target && intOdd c) (coeffMod2 target p)
  | [] => by
    simp only [polyInsert, coeffMod2]
    by_cases hc : (c == 0) = true
    · have hcz : c = 0 := eq_of_beq hc
      subst hcz
      simp [intOdd_zero, false_bxor, coeffMod2]
    · simp [hc, coeffMod2, bxor_false]
  | (m', c') :: rest => by
    simp only [polyInsert]
    by_cases heq : (m == m') = true
    · have hmm : m = m' := eq_of_beq heq
      subst hmm
      simp only [heq, ↓reduceIte]
      by_cases hcz : (c' + c == 0) = true
      · have hsum0 : c' + c = 0 := eq_of_beq hcz
        have hodd_eq : intOdd c' = intOdd c := by
          have := intOdd_add c' c
          rw [hsum0, intOdd_zero] at this
          cases intOdd c' <;> cases intOdd c <;> simp [bxor] at this ⊢
        simp only [hcz, ↓reduceIte, coeffMod2, hodd_eq]
        rw [← bxor_assoc, bxor_self, false_bxor]
      · simp only [hcz, Bool.false_eq_true, ↓reduceIte, coeffMod2, intOdd_add]
        rw [and_bxor_distrib_left, ← bxor_assoc, bxor_comm (m == target && intOdd c') _, bxor_assoc]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : monomLt m m' = true
      · simp only [hlt, ↓reduceIte]
        by_cases hc0 : (c == 0) = true
        · have hcz : c = 0 := eq_of_beq hc0
          subst hcz
          simp [intOdd_zero, false_bxor]
        · simp [hc0, coeffMod2]
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte, coeffMod2,
                   coeffMod2_polyInsert target m c rest, bxor_left_comm]

theorem coeffMod2_polyAddSign (target : Monom) (p q : Poly) (sign : Int)
    (hsign : ∀ c, intOdd (sign * c) = intOdd c) :
    coeffMod2 target (polyAddSign p q sign) = bxor (coeffMod2 target p) (coeffMod2 target q) := by
  unfold polyAddSign
  induction q generalizing p with
  | nil => simp [coeffMod2, bxor_false]
  | cons mc rest ih =>
    rcases mc with ⟨m, c⟩
    simp only [List.foldl_cons, coeffMod2]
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
  funext a b; unfold qOfPoly qAdd
  split
  · exact coeffMod2_polyAddSign [a.val, b.val] p q 1 intOdd_one_mul
  · split
    · exact coeffMod2_polyAddSign [b.val, a.val] p q 1 intOdd_one_mul
    · rfl

theorem qOfPoly_polySub (p q : Poly) : qOfPoly (polySub p q) = qAdd (qOfPoly p) (qOfPoly q) := by
  funext a b; unfold qOfPoly qAdd
  split
  · exact coeffMod2_polyAddSign [a.val, b.val] p q (-1) intOdd_neg
  · split
    · exact coeffMod2_polyAddSign [b.val, a.val] p q (-1) intOdd_neg
    · rfl

/-! ### Part 3: Degree Invariant & `polyMulChecked` Exact Wedge Identity -/

def ValidDeg (p : Poly) : Prop :=
  ∀ mc ∈ p, 1 ≤ mc.1.length ∧ mc.1.length ≤ 2

theorem validDeg_polyInsert {m : Monom} {c : Int} {p : Poly}
    (hm : 1 ≤ m.length ∧ m.length ≤ 2) (hp : ValidDeg p) :
    ValidDeg (polyInsert m c p) := by
  induction p with
  | nil =>
    simp only [polyInsert]
    split
    · intro _ h; cases h
    · intro x hx; simp at hx; subst hx; exact hm
  | cons mc rest ih =>
    rcases mc with ⟨m', c'⟩
    have hm' := hp (m', c') (List.Mem.head _)
    have hrest : ValidDeg rest := fun x hx => hp x (List.Mem.tail _ hx)
    simp only [polyInsert]
    split
    · split
      · exact hrest
      · intro x hx
        cases hx with
        | head => exact hm'
        | tail _ hr => exact hrest x hr
    · split
      · split
        · exact hp
        · intro x hx
          cases hx with
          | head => exact hm
          | tail _ hr => exact hp x hr
      · intro x hx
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

theorem foldl_max_ge_init : ∀ (p : Poly) (d : Nat),
    p.foldl (fun acc (mc : Monom × Int) => Nat.max acc mc.1.length) d ≥ d
  | [], d => Nat.le_refl d
  | (m, _) :: rest, d => by
    simp only [List.foldl_cons]
    have ih := foldl_max_ge_init rest (Nat.max d m.length)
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
      omega
    | tail _ hr => exact ih _ hr

theorem coeffMod2_eq_false_of_len_ne (target : Monom) :
    ∀ (p : Poly), (∀ mc ∈ p, mc.1.length ≠ target.length) → coeffMod2 target p = false
  | [], _ => rfl
  | (m, c) :: rest, h => by
    simp only [coeffMod2]
    have hne : m.length ≠ target.length := h (m, c) (List.Mem.head _)
    have hbeq : (m == target) = false := by
      by_cases hb : (m == target) = true
      · have heq := eq_of_beq hb; subst heq; exact False.elim (hne rfl)
      · cases m == target <;> simp_all
    rw [hbeq, Bool.false_and, false_bxor]
    exact coeffMod2_eq_false_of_len_ne target rest (fun x hx => h x (List.Mem.tail _ hx))

theorem qOfPoly_eq_zero_of_maxDeg_le_one {p : Poly} (hdeg : maxDeg p ≤ 1) :
    qOfPoly p = qZero := by
  funext a b; unfold qOfPoly qZero
  have hlen : ∀ x y : Nat, coeffMod2 [x, y] p = false := by
    intro x y
    apply coeffMod2_eq_false_of_len_ne [x, y] p
    intro mc hmc
    have := maxDeg_ge_mem hmc
    simp; omega
  split
  · exact hlen a.val b.val
  · split
    · exact hlen b.val a.val
    · rfl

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

theorem inner_mul_pair {x y u1 : Nat} (hxy : x < y) (c1 : Int) :
    ∀ (q : Poly), (∀ mc2 ∈ q, mc2.1.length = 1) →
      q.foldr (fun mc2 b => bxor (monomMul [u1] mc2.1 == [x, y] && (intOdd c1 && intOdd mc2.2)) b) false =
      bxor ((u1 == x && intOdd c1) && coeffMod2 [y] q)
           ((u1 == y && intOdd c1) && coeffMod2 [x] q)
  | [], _ => by simp [coeffMod2, bxor_self]
  | (m2, c2) :: rest, hq => by
    have hl2 : m2.length = 1 := hq (m2, c2) (List.Mem.head _)
    obtain ⟨u2, rfl⟩ : ∃ u2, m2 = [u2] := by
      cases m2 with
      | nil => simp at hl2
      | cons u2 tl =>
        cases tl with
        | nil => exact ⟨u2, rfl⟩
        | cons _ _ => simp at hl2
    have ih := inner_mul_pair hxy c1 rest (fun mc hmc => hq mc (List.Mem.tail _ hmc))
    simp only [List.foldr_cons, coeffMod2, ih, monomMul_singletons]
    have hcond : ((if u1 ≤ u2 then [u1, u2] else [u2, u1]) == [x, y]) =
        bxor (u1 == x && u2 == y) (u1 == y && u2 == x) := by
      by_cases hle : u1 ≤ u2
      · simp only [hle, ↓reduceIte]
        by_cases h1 : u1 = x <;> by_cases h2 : u2 = y
        · subst h1 h2
          have hne : (x == y) = false := by simp; omega
          simp [hne, bxor]
        · simp [h1, h2]
          by_cases h3 : u1 = y <;> by_cases h4 : u2 = x
          · omega
          · simp [h3, h4, bxor]
          · simp [h3, h4, bxor]
          · simp [h3, h4, bxor]
        · simp [h1, h2]
          by_cases h3 : u1 = y <;> by_cases h4 : u2 = x
          · omega
          · simp [h3, h4, bxor]
          · simp [h3, h4, bxor]
          · simp [h3, h4, bxor]
        · simp [h1, h2]
          by_cases h3 : u1 = y <;> by_cases h4 : u2 = x
          · omega
          · simp [h3, h4, bxor]
          · simp [h3, h4, bxor]
          · simp [h3, h4, bxor]
      · simp only [hle, ↓reduceIte]
        by_cases h1 : u2 = x <;> by_cases h2 : u1 = y
        · subst h1 h2
          have hne : (y == x) = false := by simp; omega
          simp [hne, bxor]
        · simp [h1, h2]
          by_cases h3 : u1 = x <;> by_cases h4 : u2 = y
          · omega
          · simp [h3, h4, bxor]
          · simp [h3, h4, bxor]
          · simp [h3, h4, bxor]
        · simp [h1, h2]
          by_cases h3 : u1 = x <;> by_cases h4 : u2 = y
          · omega
          · simp [h3, h4, bxor]
          · simp [h3, h4, bxor]
          · simp [h3, h4, bxor]
        · simp [h1, h2]
          by_cases h3 : u1 = x <;> by_cases h4 : u2 = y
          · omega
          · simp [h3, h4, bxor]
          · simp [h3, h4, bxor]
          · simp [h3, h4, bxor]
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
  have hall2 : ∀ (xs : Poly) (acc : Poly),
      (∀ mc1 ∈ xs, mc1.1.length = 1) →
      (∀ mc ∈ acc, mc.1.length = 2) →
      ∀ mc ∈ xs.foldl stepFn acc, mc.1.length = 2 := by
    intro xs acc hxs hacc
    induction xs generalizing acc with
    | nil => exact hacc
    | cons mc1 rest ih =>
      apply ih (fun m hm => hxs m (List.Mem.tail _ hm))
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
        apply ihq (fun m hm => hqs m (List.Mem.tail _ hm))
        have hl2 : mc2.1.length = 1 := hqs mc2 (List.Mem.head _)
        obtain ⟨u2, hu2⟩ : ∃ u2, mc2.1 = [u2] := by
          cases hm : mc2.1 with
          | nil => rw [hm] at hl2; simp at hl2
          | cons u2 tl => cases tl with | nil => exact ⟨u2, rfl⟩ | cons _ _ => rw [hm] at hl2; simp at hl2
        rw [hu2, monomMul_singletons]
        have hlen2 : (if u1 ≤ u2 then [u1, u2] else [u2, u1]).length = 2 := by split <;> rfl
        intro mc hmc
        -- every element of polyInsert m c a2 has length = m.length or ∈ a2
        have hpi : ∀ (m : Monom) (c : Int) (ls : Poly),
            m.length = 2 → (∀ z ∈ ls, z.1.length = 2) → ∀ z ∈ polyInsert m c ls, z.1.length = 2 := by
          intro m c ls hm2 hls
          induction ls with
          | nil =>
            simp only [polyInsert]; split
            · intro _ h; cases h
            · intro z hz; simp at hz; subst hz; exact hm2
          | cons hd tl ihtl =>
            rcases hd with ⟨m', c'⟩
            have hm'2 := hls (m', c') (List.Mem.head _)
            have htl2 := fun z hz => hls z (List.Mem.tail _ hz)
            simp only [polyInsert]
            split
            · split
              · exact htl2
              · intro z hz; cases hz with | head => exact hm'2 | tail _ h => exact htl2 z h
            · split
              · split
                · exact hls
                · intro z hz; cases hz with | head => exact hm2 | tail _ h => exact hls z h
              · intro z hz; cases hz with | head => exact hm'2 | tail _ h => exact ihtl htl2 z h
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
      simpa [coeffMod2, false_bxor] using hmain
    intro xs acc hxs
    induction xs generalizing acc with
    | nil => simp [coeffMod2, bxor_false]
    | cons mc1 rest ih =>
      rcases mc1 with ⟨m1, c1⟩
      have hl1 : m1.length = 1 := hxs (m1, c1) (List.Mem.head _)
      obtain ⟨u1, rfl⟩ : ∃ u1, m1 = [u1] := by
        cases m1 with
        | nil => simp at hl1
        | cons u1 tl => cases tl with | nil => exact ⟨u1, rfl⟩ | cons _ _ => simp at hl1
      simp only [List.foldl_cons, coeffMod2]
      rw [ih _ (fun m hm => hxs m (List.Mem.tail _ hm))]
      dsimp [stepFn]
      rw [inner_mul_foldl, inner_mul_pair hxy c1 q hq1]
      cases (coeffMod2 [x, y] acc) <;> cases ([u1] == [x]) <;> cases ([u1] == [y]) <;>
        cases (u1 == x) <;> cases (u1 == y) <;> cases (intOdd c1) <;>
        cases (coeffMod2 [x] rest) <;> cases (coeffMod2 [y] rest) <;>
        cases (coeffMod2 [x] q) <;> cases (coeffMod2 [y] q) <;> simp_all [bxor]

theorem polyMulChecked_props {v1 v2 prod : Poly}
    (hd1 : ValidDeg v1) (hd2 : ValidDeg v2)
    (hmul : polyMulChecked v1 v2 = some prod) :
    ValidDeg prod ∧
    lOfPoly prod = vZero ∧
    qOfPoly prod = wedge (lOfPoly v1) (lOfPoly v2) ∧
    (qOfPoly prod ≠ qZero → qOfPoly v1 = qZero ∧ qOfPoly v2 = qZero) := by
  unfold polyMulChecked at hmul
  by_cases hemp : (v1.isEmpty || v2.isEmpty) = true
  · simp only [hemp, ↓reduceIte, Option.some.injEq] at hmul
    subst hmul
    have hz_l : lOfPoly [] = vZero := rfl
    have hz_q : qOfPoly [] = qZero := by
      funext a b; unfold qOfPoly qZero
      split
      · rfl
      · split <;> rfl
    have hw_zero : wedge (lOfPoly v1) (lOfPoly v2) = qZero := by
      cases hv1 : v1 with
      | nil =>
        funext a b; simp [wedge, lOfPoly, coeffMod2, qZero, bxor]
      | cons _ _ =>
        cases hv2 : v2 with
        | nil =>
          funext a b; simp [wedge, lOfPoly, coeffMod2, qZero, bxor]
        | cons _ _ =>
          rw [hv1, hv2] at hemp; simp at hemp
    refine ⟨fun _ h => by cases h, hz_l, by rw [hz_q, hw_zero], fun hne => False.elim (hne hz_q)⟩
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hmul
    by_cases hgt : maxDeg v1 + maxDeg v2 > 2
    · simp [hgt] at hmul
    · simp only [hgt, ↓reduceIte, Option.some.injEq] at hmul
      have hne1 : v1 ≠ [] := by intro h; subst h; simp at hemp
      have hne2 : v2 ≠ [] := by intro h; subst h; simp at hemp
      have hdeg1_ge : maxDeg v1 ≥ 1 := by
        cases hv1 : v1 with
        | nil => exact False.elim (hne1 hv1)
        | cons mc1 _ =>
          have h1 := (hd1 mc1 (by rw [hv1]; exact List.Mem.head _)).1
          have h2 := maxDeg_ge_mem (p := v1) (mc := mc1) (by rw [hv1]; exact List.Mem.head _)
          omega
      have hdeg2_ge : maxDeg v2 ≥ 1 := by
        cases hv2 : v2 with
        | nil => exact False.elim (hne2 hv2)
        | cons mc2 _ =>
          have h1 := (hd2 mc2 (by rw [hv2]; exact List.Mem.head _)).1
          have h2 := maxDeg_ge_mem (p := v2) (mc := mc2) (by rw [hv2]; exact List.Mem.head _)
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
      subst hmul
      refine ⟨hvd, ?_, ?_, ?_⟩
      · funext u; exact hlz u.val
      · funext a b; unfold qOfPoly wedge lOfPoly
        split
        · next hab => exact hxy a.val b.val hab
        · split
          · next hba =>
            rw [hxy b.val a.val hba, bxor_comm]
          · next hab hba =>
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
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩)
    (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩) (x : Fin 4) : P x := by
  rcases x with ⟨v, hv⟩
  have hv4 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hv4 with rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem qOfPoly_expected (i j : Fin 4) :
    qOfPoly (nthDef [] (expectedMatmulOutputs 4) (4 * i.val + j.val)) = cOut i j := by
  funext a b
  have hexp_all :
      (finList 4).all (fun i' =>
        (finList 4).all (fun j' =>
          nthDef [] (expectedMatmulOutputs 4) (4 * i'.val + j'.val) ==
            polyInsert [4 * i'.val + 3, 16 + 12 + j'.val] 1
              (polyInsert [4 * i'.val + 2, 16 + 8 + j'.val] 1
                (polyInsert [4 * i'.val + 1, 16 + 4 + j'.val] 1
                  (polyInsert [4 * i'.val + 0, 16 + 0 + j'.val] 1 []))))) = true := by
    decide
  have hexp : nthDef [] (expectedMatmulOutputs 4) (4 * i.val + j.val) =
      polyInsert [4 * i.val + 3, 16 + 12 + j.val] 1
        (polyInsert [4 * i.val + 2, 16 + 8 + j.val] 1
          (polyInsert [4 * i.val + 1, 16 + 4 + j.val] 1
            (polyInsert [4 * i.val + 0, 16 + 0 + j.val] 1 []))) :=
    eq_of_beq (forall_fin_of_all _ (forall_fin_of_all _ hexp_all i) j)
  rw [hexp]
  unfold qOfPoly cOut
  have ho1 : intOdd 1 = true := by decide
  split
  · next hab =>
    simp only [coeffMod2_polyInsert, coeffMod2, ho1, Bool.and_true, bxor_false]
    have hba0 : (b.val == 4 * i.val + 0 && a.val == 16 + 0 + j.val) = false := by
      by_cases h : b.val = 4 * i.val + 0 <;> simp [h]; omega
    have hba1 : (b.val == 4 * i.val + 1 && a.val == 16 + 4 + j.val) = false := by
      by_cases h : b.val = 4 * i.val + 1 <;> simp [h]; omega
    have hba2 : (b.val == 4 * i.val + 2 && a.val == 16 + 8 + j.val) = false := by
      by_cases h : b.val = 4 * i.val + 2 <;> simp [h]; omega
    have hba3 : (b.val == 4 * i.val + 3 && a.val == 16 + 12 + j.val) = false := by
      by_cases h : b.val = 4 * i.val + 3 <;> simp [h]; omega
    have heq2 : ∀ u v : Nat, ([u, v] == [a.val, b.val]) = (a.val == u && b.val == v) := by
      intro u v
      by_cases h1 : a.val = u <;> by_cases h2 : b.val = v <;> simp [h1, h2]
      · exact Ne.symm h2
      · exact Ne.symm h1
      · intro hh; exact h1 hh.symm
    simp only [heq2, hba0, hba1, hba2, hba3, Bool.or_false]
    cases (a.val == 4 * i.val + 0 && b.val == 16 + 0 + j.val) <;>
      cases (a.val == 4 * i.val + 1 && b.val == 16 + 4 + j.val) <;>
      cases (a.val == 4 * i.val + 2 && b.val == 16 + 8 + j.val) <;>
      cases (a.val == 4 * i.val + 3 && b.val == 16 + 12 + j.val) <;> rfl
  · split
    · next hba =>
      simp only [coeffMod2_polyInsert, coeffMod2, ho1, Bool.and_true, bxor_false]
      have hab0 : (a.val == 4 * i.val + 0 && b.val == 16 + 0 + j.val) = false := by
        by_cases h : a.val = 4 * i.val + 0 <;> simp [h]; omega
      have hab1 : (a.val == 4 * i.val + 1 && b.val == 16 + 4 + j.val) = false := by
        by_cases h : a.val = 4 * i.val + 1 <;> simp [h]; omega
      have hab2 : (a.val == 4 * i.val + 2 && b.val == 16 + 8 + j.val) = false := by
        by_cases h : a.val = 4 * i.val + 2 <;> simp [h]; omega
      have hab3 : (a.val == 4 * i.val + 3 && b.val == 16 + 12 + j.val) = false := by
        by_cases h : a.val = 4 * i.val + 3 <;> simp [h]; omega
      have heq2 : ∀ u v : Nat, ([u, v] == [b.val, a.val]) = (b.val == u && a.val == v) := by
        intro u v
        by_cases h1 : b.val = u <;> by_cases h2 : a.val = v <;> simp [h1, h2]
        · exact Ne.symm h2
        · exact Ne.symm h1
        · intro hh; exact h1 hh.symm
      simp only [heq2, hab0, hab1, hab2, hab3, Bool.false_or]
      cases (b.val == 4 * i.val + 0 && a.val == 16 + 0 + j.val) <;>
        cases (b.val == 4 * i.val + 1 && a.val == 16 + 4 + j.val) <;>
        cases (b.val == 4 * i.val + 2 && a.val == 16 + 8 + j.val) <;>
        cases (b.val == 4 * i.val + 3 && a.val == 16 + 12 + j.val) <;> rfl
    · next hab hba =>
      have heq : a.val = b.val := by omega
      have h0 : ((a.val == 4 * i.val + 0 && b.val == 16 + 0 + j.val) ||
                 (b.val == 4 * i.val + 0 && a.val == 16 + 0 + j.val)) = false := by
        rw [heq]; by_cases h : b.val = 4 * i.val + 0 <;> simp [h]; omega
      have h1 : ((a.val == 4 * i.val + 1 && b.val == 16 + 4 + j.val) ||
                 (b.val == 4 * i.val + 1 && a.val == 16 + 4 + j.val)) = false := by
        rw [heq]; by_cases h : b.val = 4 * i.val + 1 <;> simp [h]; omega
      have h2 : ((a.val == 4 * i.val + 2 && b.val == 16 + 8 + j.val) ||
                 (b.val == 4 * i.val + 2 && a.val == 16 + 8 + j.val)) = false := by
        rw [heq]; by_cases h : b.val = 4 * i.val + 2 <;> simp [h]; omega
      have h3 : ((a.val == 4 * i.val + 3 && b.val == 16 + 12 + j.val) ||
                 (b.val == 4 * i.val + 3 && a.val == 16 + 12 + j.val)) = false := by
        rw [heq]; by_cases h : b.val = 4 * i.val + 3 <;> simp [h]; omega
      simp [h0, h1, h2, h3, bxor]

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
  unfold evalCOutPivot; split <;> rfl

theorem evalCOutPivot_add (j : Nat) (q1 q2 : QuadForm) :
    evalCOutPivot j (qAdd q1 q2) = bxor (evalCOutPivot j q1) (evalCOutPivot j q2) := by
  unfold evalCOutPivot; split
  · rfl
  · rfl

theorem evalCOutPivot_cOutList (i j : Nat) (hi : i < 16) (hj : j < 16) :
    evalCOutPivot j (nthDef qZero cOutList i) = (i == j) := by
  let a : Fin 16 := ⟨i, hi⟩
  let b : Fin 16 := ⟨j, hj⟩
  have hnth : nthDef qZero cOutList a.val = cOutIdx a :=
    nthDef_finList_map qZero cOutIdx a
  change evalCOutPivot b.val (nthDef qZero cOutList a.val) = (a.val == b.val)
  rw [hnth]
  have hall : (finList 16).all (fun a' =>
      (finList 16).all (fun b' =>
        evalCOutPivot b'.val (cOutIdx a') == (a'.val == b'.val))) = true := by decide
  exact eq_of_beq (forall_fin_of_all _ (forall_fin_of_all _ hall a) b)

theorem cOutIdx_ne {a b : Fin 16} (h : a ≠ b) : cOutIdx a ≠ cOutIdx b := by
  intro heq
  have hp1 := evalCOutPivot_cOutList a.val b.val a.isLt b.isLt
  have hp2 := evalCOutPivot_cOutList b.val b.val b.isLt b.isLt
  rw [nthDef_finList_map qZero cOutIdx a] at hp1
  rw [nthDef_finList_map qZero cOutIdx b] at hp2
  rw [heq, hp2] at hp1
  have hab : a.val = b.val := by simp at hp1; omega
  exact h (Fin.ext hab)

theorem noDup_outputs_of_valid {p : Program} {finalMem : Mem} {opsCost : Nat}
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    p.outputs.length = 16 ∧ (∀ a ∈ p.outputs, a ≥ 1) ∧ NoDup p.outputs := by
  obtain ⟨hlen, hpos, hnth⟩ := collectOutputs_props p.outputs hcol
  rw [expectedMatmulOutputs4_len] at hlen
  refine ⟨hlen, hpos, ?_⟩
  have hinj : ∀ i j, i < p.outputs.length → j < p.outputs.length →
      nthDef 0 p.outputs i = nthDef 0 p.outputs j → i = j := by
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
  suffices ∀ (xs : List Nat),
      (∀ i j, i < xs.length → j < xs.length → nthDef 0 xs i = nthDef 0 xs j → i = j) →
      NoDup xs by
    exact this p.outputs hinj
  intro xs hxs
  induction xs with
  | nil => trivial
  | cons x rest ih =>
    refine ⟨?_, ih (fun i j hi hj he => by
      have := hxs (i + 1) (j + 1) (by simp; omega) (by simp; omega) he
      omega)⟩
    intro hmem
    have hex : ∃ k, k < rest.length ∧ nthDef 0 rest k = x := by
      induction rest with
      | nil => cases hmem
      | cons y ys ihy =>
        cases hmem with
        | head => exact ⟨0, by simp, rfl⟩
        | tail _ hm =>
          obtain ⟨k, hk, he⟩ := ihy hm
          exact ⟨k + 1, by simp; omega, he⟩
    obtain ⟨k, hk, he⟩ := hex
    have h0k := hxs 0 (k + 1) (by simp) (by simp; omega) (by simpa [nthDef] using he.symm)
    omega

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
        by_cases hb : evalCOutPivot j (omegaMask mask) = true
        · exact False.elim (hex ⟨⟨j, hj⟩, hb⟩)
        · cases evalCOutPivot j (omegaMask mask) <;> simp_all
      have hz : ∀ (k : Nat) (f : Nat → QuadForm → Bool),
          (∀ j < k, f j (omegaMask mask) = false) → encodeBits f k (omegaMask mask) = 0 := by
        intro k f hf
        induction k generalizing f with
        | zero => rfl
        | succ k ih =>
          simp only [encodeBits, hf 0 (by omega), Bool.false_eq_true, ↓reduceIte]
          rw [ih (fun i => f (i + 1)) (fun j hj => hf (j + 1) (by omega))]
          omega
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
    if _ : t < 8 then v (nthDef ⟨0, by decide⟩ cols t) else false
  have hpiv8 : ∀ s t, s < 8 → t < 8 → evalCol t (nthDef vZero vs s) = (s == t) := by
    intro s t hs ht
    let r_s := nthDef ⟨0, by decide⟩ rows s
    let c_t := nthDef ⟨0, by decide⟩ cols t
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
      simp [evalCol, ht, iota, c_t]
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
        simp [evalCOutPivot, idx.isLt, cOutIdx, cOut_eq_cOutNat]
      rw [hlhs, hrhs]
      have hfast : (finList 16).all (fun id0 =>
          (finList 8).all (fun sf =>
            (finList 8).all (fun tf =>
              (finList 16).all (fun qf =>
                cOutNat (qf.val / 4) (qf.val % 4)
                  (row8Nat (id0.val / 4) (id0.val % 4) sf.val)
                  (col8Nat (id0.val / 4) (id0.val % 4) tf.val) ==
                ((sf.val == tf.val) &&
                 cOutNat (qf.val / 4) (qf.val % 4) (4 * (id0.val / 4)) (16 + id0.val % 4)))))) = true := by
        decide
      exact eq_of_beq (forall_fin_of_all _ (forall_fin_of_all _
        (forall_fin_of_all _ (forall_fin_of_all _ hfast idx) ⟨s, hs⟩) ⟨t, ht⟩) qid)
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
        split
        · change bxor (w r_s c_t) ((comb quadXorMod ws' (m / 2)) r_s c_t) =
                 ((s == t) && evalCOutPivot idx.val (qAdd w (comb quadXorMod ws' (m / 2))))
          rw [evalCOutPivot_add, and_bxor_distrib_left, hws w (List.Mem.head _), hr]
        · exact hr
    unfold omegaMask
    rw [hlift cOutList mask hgen_eq, hbit, Bool.and_true]
  have hvslen : vs.length = 8 := by rfl
  have h8le : vs.length ≤ gs.length := by
    apply pivots_le_length linXorMod gs vs evalCol
    · intro t; unfold evalCol; split <;> rfl
    · intro t x y; unfold evalCol; split <;> rfl
    · intro s t hs ht; rw [hvslen] at hs ht; exact hpiv8 s t hs ht
    · intro v hv
      simp only [vs, List.mem_map] at hv
      obtain ⟨r, _, rfl⟩ := hv
      exact hspan r
  omega

/-- F_{16} companion matrices over F_2 (`x^4 + x + 1`). -/
def matMul4 (A B : Fin 4 → Fin 4 → Bool) (i j : Fin 4) : Bool :=
  let f0 : Fin 4 := ⟨0, by decide⟩
  let f1 : Fin 4 := ⟨1, by decide⟩
  let f2 : Fin 4 := ⟨2, by decide⟩
  let f3 : Fin 4 := ⟨3, by decide⟩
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

theorem f16Mat_invertible :
    ∀ m : Fin 16, m.val > 0 →
      ∃ inv : Fin 16,
        (∀ i j : Fin 4, matMul4 (f16Mat m) (f16Mat inv) i j = idMat4 i j) ∧
        (∀ i j : Fin 4, matMul4 (f16Mat inv) (f16Mat m) i j = idMat4 i j) := by
  have hall : (finList 16).all (fun m =>
      !(decide (m.val > 0)) ||
      (finList 16).any (fun inv =>
        (finList 4).all (fun i =>
          (finList 4).all (fun j =>
            (matMul4 (f16Mat m) (f16Mat inv) i j == idMat4 i j) &&
            (matMul4 (f16Mat inv) (f16Mat m) i j == idMat4 i j))))) = true := by
    decide
  intro m hmpos
  have hm := forall_fin_of_all _ hall m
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
      [⟨0,by decide⟩, ⟨1,by decide⟩, ⟨2,by decide⟩, ⟨3,by decide⟩,
       ⟨4,by decide⟩, ⟨5,by decide⟩, ⟨6,by decide⟩, ⟨7,by decide⟩,
       ⟨8,by decide⟩, ⟨9,by decide⟩, ⟨10,by decide⟩, ⟨11,by decide⟩,
       ⟨12,by decide⟩, ⟨13,by decide⟩, ⟨14,by decide⟩, ⟨15,by decide⟩] := by decide

theorem omegaMat4_f16_decomp (m : Fin 16) :
    let b0 := (m.val % 2 == 1)
    let b1 := ((m.val / 2) % 2 == 1)
    let b2 := ((m.val / 4) % 2 == 1)
    let b3 := ((m.val / 8) % 2 == 1)
    omegaMat4 (f16Mat m) =
      qAdd (qAdd (qScale b0 (omegaMat4 idMat4)) (qScale b1 (omegaMat4 compP1)))
           (qAdd (qScale b2 (omegaMat4 compP2)) (qScale b3 (omegaMat4 compP3))) := by
  funext a b
  unfold omegaMat4
  rw [finList16_explicit]
  simp only [List.foldr_cons, List.foldr_nil, f16Mat, qAdd, qScale, qZero]
  let b0 := (m.val % 2 == 1)
  let b1 := ((m.val / 2) % 2 == 1)
  let b2 := ((m.val / 4) % 2 == 1)
  let b3 := ((m.val / 8) % 2 == 1)
  change _ = bxor (bxor (b0 && _) (b1 && _)) (bxor (b2 && _) (b3 && _))
  have hdist : ∀ (g : Bool) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : Bool),
      (g && bxor x0 (bxor x1 (bxor x2 (bxor x3 (bxor x4 (bxor x5 (bxor x6 (bxor x7
        (bxor x8 (bxor x9 (bxor x10 (bxor x11 (bxor x12 (bxor x13 (bxor x14 (bxor x15 false)))))))))))))))) =
      bxor (g && x0) (bxor (g && x1) (bxor (g && x2) (bxor (g && x3) (bxor (g && x4)
        (bxor (g && x5) (bxor (g && x6) (bxor (g && x7) (bxor (g && x8) (bxor (g && x9)
        (bxor (g && x10) (bxor (g && x11) (bxor (g && x12) (bxor (g && x13)
        (bxor (g && x14) (g && x15))))))))))))))) := by
    intro g x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
    cases g <;> simp [bxor_false]
  rw [hdist b0, hdist b1, hdist b2, hdist b3]
  have hterm : ∀ (c p0 p1 p2 p3 : Bool),
      (bxor (bxor (b0 && p0) (b1 && p1)) (bxor (b2 && p2) (b3 && p3)) && c) =
      bxor (bxor (b0 && (p0 && c)) (b1 && (p1 && c)))
           (bxor (b2 && (p2 && c)) (b3 && (p3 && c))) := by
    intro c p0 p1 p2 p3
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases c <;>
      cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;> rfl
  repeat rw [hterm]
  have h4shuffle : ∀ (u0 u1 u2 u3 v0 v1 v2 v3 : Bool),
      bxor (bxor (bxor u0 u1) (bxor u2 u3)) (bxor (bxor v0 v1) (bxor v2 v3)) =
      bxor (bxor (bxor u0 v0) (bxor u1 v1)) (bxor (bxor u2 v2) (bxor u3 v3)) := by
    intro u0 u1 u2 u3 v0 v1 v2 v3
    cases u0 <;> cases u1 <;> cases u2 <;> cases u3 <;>
      cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> rfl
  simp only [bxor_false]
  repeat rw [h4shuffle]

theorem invertible_mat4_imDim_32 {A B : Fin 4 → Fin 4 → Bool}
    (hAB : ∀ i j : Fin 4, matMul4 A B i j = idMat4 i j)
    (hBA : ∀ i j : Fin 4, matMul4 B A i j = idMat4 i j)
    (gs : List LinVec)
    (hspan : ∀ r : Fin 32, InSpan linXorMod gs (iota (omegaMat4 A) r)) :
    32 ≤ gs.length := by
  let f0 : Fin 4 := ⟨0, by decide⟩
  let f1 : Fin 4 := ⟨1, by decide⟩
  let f2 : Fin 4 := ⟨2, by decide⟩
  let f3 : Fin 4 := ⟨3, by decide⟩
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
          unfold omegaMat4
          rw [hfold_eval]
          by_cases hcf : c.val < 16
          · simp only [hcf, ↓reduceIte]
            let ic : Fin 4 := ⟨c.val / 4, by omega⟩
            let rem : Fin 4 := ⟨c.val % 4, by omega⟩
            have hcval : c.val = 4 * ic.val + rem.val := by dsimp [ic, rem]; omega
            rw [hcval]
            have hc_all : (finList 4).all (fun k' =>
                (finList 4).all (fun jf' =>
                  (finList 4).all (fun ic' =>
                    (finList 4).all (fun rem' =>
                      (finList 16).map (fun idx =>
                        cOutNat (idx.val / 4) (idx.val % 4) (16 + 4 * k'.val + jf'.val) (4 * ic'.val + rem'.val)) ==
                      (finList 16).map (fun idx =>
                        (rem'.val == k'.val) && (idx.val / 4 == ic'.val) && (idx.val % 4 == jf'.val)))))) = true := by
              decide
            have hmap := eq_of_beq (forall_fin_of_all _ (forall_fin_of_all _
              (forall_fin_of_all _ (forall_fin_of_all _ hc_all k0) j) ic) rem)
            rw [finList16_explicit] at hmap ⊢
            simp only [List.map_cons, List.Cons.injEq] at hmap
            rcases hmap with ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, _⟩
            simp only [List.foldr_cons, List.foldr_nil]
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15]
            have hrem_simp : ((4 * ic.val + rem.val) % 4 == k0.val) = (rem.val == k0.val) := by
              have : (4 * ic.val + rem.val) % 4 = rem.val := by omega
              rw [this]
            have hdiv_simp : (⟨(4 * ic.val + rem.val) / 4, by omega⟩ : Fin 4) = ic := by
              apply Fin.ext; dsimp; omega
            rw [hrem_simp, hdiv_simp]
            revert ic; apply fin4_cases <;> (revert j; apply fin4_cases) <;>
              cases (rem.val == k0.val) <;> simp [bxor]
          · simp only [hcf, ↓reduceIte]
            let chi : Fin 16 := ⟨c.val - 16, by omega⟩
            have hcval : c.val = 16 + chi.val := by dsimp [chi]; omega
            rw [hcval]
            have hhi_all : (finList 4).all (fun k' =>
                (finList 4).all (fun jf' =>
                  (finList 16).all (fun chi' =>
                    (finList 16).all (fun idx =>
                      !(cOutNat (idx.val / 4) (idx.val % 4) (16 + 4 * k'.val + jf'.val) (16 + chi'.val)))))) = true := by
              decide
            have hallf : ∀ idx : Fin 16,
                cOutNat (idx.val / 4) (idx.val % 4) (16 + 4 * k0.val + j.val) (16 + chi.val) = false := by
              intro idx
              have hb := forall_fin_of_all _ (forall_fin_of_all _
                (forall_fin_of_all _ (forall_fin_of_all _ hhi_all k0) j) chi) idx
              cases cOutNat (idx.val / 4) (idx.val % 4) (16 + 4 * k0.val + j.val) (16 + chi.val) <;> simp_all
            suffices ∀ ls : List (Fin 16),
                ls.foldr (fun idx acc => bxor (A ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩ &&
                  cOutNat (idx.val / 4) (idx.val % 4) (16 + 4 * k0.val + j.val) (16 + chi.val)) acc) false = false by
              exact this (finList 16)
            intro ls
            induction ls with
            | nil => rfl
            | cons hd tl ih =>
              simp only [List.foldr_cons, hallf hd, Bool.and_false, false_bxor, ih]
        dsimp [comb4, vAdd, vScale, iota, r0, r1, r2, r3]
        rw [hstep f0, hstep f1, hstep f2, hstep f3]
        by_cases hclt : c.val < 16
        · simp only [hclt, ↓reduceIte]
          by_cases hrem : (c.val % 4 == k0.val) = true
          · simp only [hrem, ↓reduceIte]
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
              simp [hci, hcu]
            · have hcne : c ≠ u := by
                intro he; subst he
                dsimp [i0] at hci; simp at hci
              simp [hci, hcne]
          · simp only [hrem, Bool.false_eq_true, ↓reduceIte, Bool.and_false, bxor_self, unitVec]
            have hcne : c ≠ u := by
              intro he; subst he
              dsimp [k0] at hrem; simp at hrem
            simp [hcne]
        · simp only [hclt, ↓reduceIte, Bool.and_false, bxor_self, unitVec]
          have hcne : c ≠ u := by intro he; subst he; exact hclt hu16
          simp [hcne]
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
          unfold omegaMat4
          rw [hfold_eval]
          by_cases hcge : 16 ≤ c.val
          · simp only [hcge, ↓reduceIte]
            let kc : Fin 4 := ⟨(c.val - 16) / 4, by omega⟩
            let jc : Fin 4 := ⟨(c.val - 16) % 4, by omega⟩
            have hcval : c.val = 16 + 4 * kc.val + jc.val := by dsimp [kc, jc]; omega
            rw [hcval]
            have hc_all : (finList 4).all (fun k' =>
                (finList 4).all (fun if' =>
                  (finList 4).all (fun kc' =>
                    (finList 4).all (fun jc' =>
                      (finList 16).map (fun idx =>
                        cOutNat (idx.val / 4) (idx.val % 4) (4 * if'.val + k'.val) (16 + 4 * kc'.val + jc'.val)) ==
                      (finList 16).map (fun idx =>
                        (kc'.val == k'.val) && (idx.val / 4 == if'.val) && (idx.val % 4 == jc'.val)))))) = true := by
              decide
            have hmap := eq_of_beq (forall_fin_of_all _ (forall_fin_of_all _
              (forall_fin_of_all _ (forall_fin_of_all _ hc_all k0) i) kc) jc)
            rw [finList16_explicit] at hmap ⊢
            simp only [List.map_cons, List.Cons.injEq] at hmap
            rcases hmap with ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, _⟩
            simp only [List.foldr_cons, List.foldr_nil]
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15]
            have hdiv_simp : ((16 + 4 * kc.val + jc.val - 16) / 4 == k0.val) = (kc.val == k0.val) := by
              have : (16 + 4 * kc.val + jc.val - 16) / 4 = kc.val := by omega
              rw [this]
            have hmod_simp : (⟨(16 + 4 * kc.val + jc.val - 16) % 4, by omega⟩ : Fin 4) = jc := by
              apply Fin.ext; dsimp; omega
            rw [hdiv_simp, hmod_simp]
            revert i; apply fin4_cases <;> (revert jc; apply fin4_cases) <;>
              cases (kc.val == k0.val) <;> simp [bxor]
          · simp only [hcge, ↓reduceIte]
            let clo : Fin 16 := ⟨c.val, by omega⟩
            have hlo_all : (finList 4).all (fun k' =>
                (finList 4).all (fun if' =>
                  (finList 16).all (fun clo' =>
                    (finList 16).all (fun idx =>
                      !(cOutNat (idx.val / 4) (idx.val % 4) (4 * if'.val + k'.val) clo'.val))))) = true := by
              decide
            have hallf : ∀ idx : Fin 16,
                cOutNat (idx.val / 4) (idx.val % 4) (4 * i.val + k0.val) c.val = false := by
              intro idx
              have hb := forall_fin_of_all _ (forall_fin_of_all _
                (forall_fin_of_all _ (forall_fin_of_all _ hlo_all k0) i) clo) idx
              dsimp [clo] at hb
              cases cOutNat (idx.val / 4) (idx.val % 4) (4 * i.val + k0.val) c.val <;> simp_all
            suffices ∀ ls : List (Fin 16),
                ls.foldr (fun idx acc => bxor (A ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩ &&
                  cOutNat (idx.val / 4) (idx.val % 4) (4 * i.val + k0.val) c.val) acc) false = false by
              exact this (finList 16)
            intro ls
            induction ls with
            | nil => rfl
            | cons hd tl ih =>
              simp only [List.foldr_cons, hallf hd, Bool.and_false, false_bxor, ih]
        dsimp [comb4, vAdd, vScale, iota, r0, r1, r2, r3]
        rw [hstep f0, hstep f1, hstep f2, hstep f3]
        by_cases hcge : 16 ≤ c.val
        · simp only [hcge, ↓reduceIte]
          by_cases hdiv : ((c.val - 16) / 4 == k0.val) = true
          · simp only [hdiv, ↓reduceIte]
            have hmul := hBA j0 ⟨(c.val - 16) % 4, by omega⟩
            unfold matMul4 idMat4 at hmul
            dsimp [f0, f1, f2, f3] at hmul ⊢
            rw [hmul]
            unfold unitVec
            have hk_eq : (c.val - 16) / 4 = k0.val := eq_of_beq hdiv
            by_cases hcj : (j0.val == (c.val - 16) % 4) = true
            · have hjv : j0.val = (c.val - 16) % 4 := eq_of_beq hcj
              have hcu : c = u := Fin.ext (by dsimp [k0, j0] at hk_eq hjv; omega)
              simp [hcj, hcu]
            · have hcne : c ≠ u := by
                intro he; subst he
                dsimp [j0] at hcj; simp at hcj
              simp [hcj, hcne]
          · simp only [hdiv, Bool.false_eq_true, ↓reduceIte, Bool.and_false, bxor_self, unitVec]
            have hcne : c ≠ u := by
              intro he; subst he
              dsimp [k0] at hdiv; simp at hdiv
            simp [hcne]
        · simp only [hcge, ↓reduceIte, Bool.and_false, bxor_self, unitVec]
          have hcne : c ≠ u := by intro he; subst he; omega
          simp [hcne]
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
    simp [eval32, fj.isLt, unitVec]
    by_cases he : fj = fi
    · subst he; simp
    · have hvne : fi.val ≠ fj.val := fun hv => he (Fin.ext hv.symm)
      simp [he, hvne]
  have hle := pivots_le_length linXorMod gs basis32 eval32
    (fun j => by unfold eval32; split <;> rfl)
    (fun j x y => by unfold eval32; split <;> rfl)
    hpiv32
    (fun v hv => by
      simp only [basis32, List.mem_map] at hv
      obtain ⟨u, _, rfl⟩ := hv
      exact hunit u)
  rw [hlen32] at hle
  exact hle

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
  let rec activeVecs : List (LinVec × LinVec) → Nat → List LinVec
    | [], _ => []
    | (u, v) :: rest, mask =>
      let tail := activeVecs rest (mask / 2)
      if mask % 2 == 1 then u :: v :: tail else tail
  let rec maskWt : Nat → Nat → Nat
    | 0, _ => 0
    | k + 1, mask => (if mask % 2 == 1 then 1 else 0) + maskWt k (mask / 2)
  have hact_len : ∀ (ws : List (LinVec × LinVec)) (mask : Nat),
      (activeVecs ws mask).length = 2 * maskWt ws.length mask := by
    intro ws
    induction ws with
    | nil => intro _; rfl
    | cons uv rest ih =>
      rcases uv with ⟨u, v⟩
      intro mask
      simp only [activeVecs, List.length_cons, maskWt]
      have := ih (mask / 2)
      split <;> simp_all <;> omega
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
      split
      · change InSpan linXorMod (u :: v :: activeVecs rest (mask / 2))
                 (vAdd (iota (wedge u v) r) _)
        apply inSpan_add linXorMod
        · rw [iota_wedge]
          apply inSpan_add linXorMod
          · exact inSpan_vScale _ _ (inSpan_mem linXorMod _ (List.Mem.tail _ (List.Mem.head _)))
          · exact inSpan_vScale _ _ (inSpan_mem linXorMod _ (List.Mem.head _))
        · exact inSpan_mono linXorMod (activeVecs rest (mask / 2))
            (fun g hg => inSpan_mem linXorMod _ (List.Mem.tail _ (List.Mem.tail _ hg))) ihr
      · exact ihr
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
      rw [finList16_explicit]; rfl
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
        have hbit_div : ∀ x y : Nat,
            ((if bxor (x % 2 == 1) (y % 2 == 1) then 1 else 0) + 2 * maskXor k (x / 2) (y / 2)) % 2 == 1 =
            bxor (x % 2 == 1) (y % 2 == 1) := by
          intro x y
          cases bxor (x % 2 == 1) (y % 2 == 1) <;> simp <;> omega
        have hdiv2 : ∀ x y : Nat,
            ((if bxor (x % 2 == 1) (y % 2 == 1) then 1 else 0) + 2 * maskXor k (x / 2) (y / 2)) / 2 =
            maskXor k (x / 2) (y / 2) := by
          intro x y
          cases bxor (x % 2 == 1) (y % 2 == 1) <;> simp <;> omega
        have hif_mod : ∀ (b : Bool) (a : Nat), ((if b then a else 0) % 2 == 1) = (b && (a % 2 == 1)) := by
          intro b a; cases b <;> simp
        have hif_div : ∀ (b : Bool) (a : Nat), (if b then a else 0) / 2 = (if b then a / 2 else 0) := by
          intro b a; cases b <;> simp
        simp only [maskWt, maskXor]
        rw [hbit_div, hdiv2, hbit_div, hbit_div, hdiv2, hdiv2,
            hif_mod b0 a0, hif_mod b1 a1, hif_mod b2 a2, hif_mod b3 a3,
            hif_div b0 a0, hif_div b1 a1, hif_div b2 a2, hif_div b3 a3]
      have hcol8 : ∀ (x0 x1 x2 x3 : Bool),
          sumList (fun (f : Fin 16) =>
            let b0 := (f.val % 2 == 1)
            let b1 := ((f.val / 2) % 2 == 1)
            let b2 := ((f.val / 4) % 2 == 1)
            let b3 := ((f.val / 8) % 2 == 1)
            if bxor (bxor (b0 && x0) (b1 && x1)) (bxor (b2 && x2) (b3 && x3)) then 1 else 0)
            (finList 16) ≤ 8 := by
        intro x0 x1 x2 x3
        cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> decide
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
          simp only [sumList, hstep_f f, ih_ls]
      rw [hsum_eq]
      have h8 := hcol8 c0 c1 c2 c3
      omega
  have hwlen : wForms.length = wedges.length := List.length_map _
  have h240 : 240 ≤ sumList (fun f : Fin 16 => maskWt wedges.length (fMask f)) (finList 16) := by
    rw [finList16_explicit]
    have h1 := hwt_ge_16 ⟨1, by decide⟩ (by decide)
    have h2 := hwt_ge_16 ⟨2, by decide⟩ (by decide)
    have h3 := hwt_ge_16 ⟨3, by decide⟩ (by decide)
    have h4 := hwt_ge_16 ⟨4, by decide⟩ (by decide)
    have h5 := hwt_ge_16 ⟨5, by decide⟩ (by decide)
    have h6 := hwt_ge_16 ⟨6, by decide⟩ (by decide)
    have h7 := hwt_ge_16 ⟨7, by decide⟩ (by decide)
    have h8 := hwt_ge_16 ⟨8, by decide⟩ (by decide)
    have h9 := hwt_ge_16 ⟨9, by decide⟩ (by decide)
    have h10 := hwt_ge_16 ⟨10, by decide⟩ (by decide)
    have h11 := hwt_ge_16 ⟨11, by decide⟩ (by decide)
    have h12 := hwt_ge_16 ⟨12, by decide⟩ (by decide)
    have h13 := hwt_ge_16 ⟨13, by decide⟩ (by decide)
    have h14 := hwt_ge_16 ⟨14, by decide⟩ (by decide)
    have h15 := hwt_ge_16 ⟨15, by decide⟩ (by decide)
    simp only [sumList]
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