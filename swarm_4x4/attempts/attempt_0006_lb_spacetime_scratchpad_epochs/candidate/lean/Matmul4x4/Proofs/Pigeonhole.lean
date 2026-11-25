/-
  Pure kernel elementary combinatorics & F_2 vector-space dimension lemmas:
  1. `inj_le` & `surj_le` (finite pigeonhole without Finset/Fintype).
  2. `NoDup`, `sumList`, `countGt_ge_sub` (pigeonhole lower bound on elements > S).
  3. `XorMod`, `comb`, `InSpan`, and `pivots_le_length` (F_2 linear independence / rank bound).
-/

namespace Matmul4x4.Proofs.Pigeonhole

/-- Explicit boolean XOR avoiding standard-library version drift. -/
def bxor (a b : Bool) : Bool :=
  match a, b with
  | true, false => true
  | false, true => true
  | _, _ => false

theorem bxor_false (a : Bool) : bxor a false = a := by cases a <;> rfl
theorem false_bxor (a : Bool) : bxor false a = a := by cases a <;> rfl
theorem bxor_self (a : Bool) : bxor a a = false := by cases a <;> rfl
theorem bxor_comm (a b : Bool) : bxor a b = bxor b a := by cases a <;> cases b <;> rfl
theorem bxor_assoc (a b c : Bool) : bxor (bxor a b) c = bxor a (bxor b c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem bxor_left_comm (a b c : Bool) : bxor a (bxor b c) = bxor b (bxor a c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem and_bxor_distrib_left (a b c : Bool) :
    (a && bxor b c) = bxor (a && b) (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem bxor_and_distrib_right (a b c : Bool) :
    (bxor a b && c) = bxor (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem beq_false_of_ne' {α : Type} [BEq α] [LawfulBEq α] {x y : α} (h : x ≠ y) :
    (x == y) = false := by
  cases hxy : (x == y)
  · rfl
  · exact False.elim (h (eq_of_beq hxy))

theorem beq_true_of_eq' {α : Type} [BEq α] [LawfulBEq α] {x y : α} (h : x = y) :
    (x == y) = true := by
  subst h; exact ReflBEq.rfl

def b2n (b : Bool) : Nat := if b then 1 else 0

@[simp] theorem b2n_true : b2n true = 1 := rfl
@[simp] theorem b2n_false : b2n false = 0 := rfl

theorem b2n_decide_pos {P : Prop} [Decidable P] (h : P) : b2n (decide P) = 1 := by
  rw [decide_eq_true h]; rfl

theorem b2n_decide_neg {P : Prop} [Decidable P] (h : ¬ P) : b2n (decide P) = 0 := by
  rw [decide_eq_false h]; rfl

/-- Power of 2 defined directly by structural recursion. -/
def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

@[simp] theorem pow2_zero : pow2 0 = 1 := rfl
@[simp] theorem pow2_succ (n : Nat) : pow2 (n + 1) = 2 * pow2 n := rfl

theorem pow2_pos (n : Nat) : 0 < pow2 n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow2_succ]; omega

theorem pow2_strict_mono {a b : Nat} (h : a < b) : pow2 a < pow2 b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [pow2_succ]
    by_cases hab : a = b
    · subst hab
      have hp := pow2_pos a
      omega
    · have hlt : a < b := by omega
      have ihb := ih hlt
      omega

theorem le_of_pow2_le {a b : Nat} (h : pow2 a ≤ pow2 b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := by omega
    have := pow2_strict_mono hlt
    omega

/-- Finite Pigeonhole (Surjection form): if `[0..N)` surjects onto `[0..M)`, then `M ≤ N`. -/
theorem surj_le (N : Nat) : ∀ (M : Nat) (f : Nat → Nat),
    (∀ y, y < M → ∃ x, x < N ∧ f x = y) → M ≤ N := by
  induction N with
  | zero =>
    intro M f h
    by_cases hM : M = 0
    · omega
    · obtain ⟨x, hx, _⟩ := h 0 (by omega)
      omega
  | succ N ih =>
    intro M f h
    cases M with
    | zero => omega
    | succ M' =>
      let f' : Nat → Nat := fun x => if f x = M' then f N else f x
      have h' : ∀ y, y < M' → ∃ x, x < N ∧ f' x = y := by
        intro y hy
        obtain ⟨x, hx, hfx⟩ := h y (by omega)
        by_cases hxN : x < N
        · refine ⟨x, hxN, ?_⟩
          dsimp [f']
          by_cases hEq : f x = M'
          · omega
          · rw [if_neg hEq]; exact hfx
        · have hxEq : x = N := by omega
          rw [hxEq] at hfx
          obtain ⟨x0, hx0, hfx0⟩ := h M' (by omega)
          have hx0N : x0 < N := by
            by_cases hc : x0 < N
            · exact hc
            · have hEq0 : x0 = N := by omega
              subst hEq0; omega
          refine ⟨x0, hx0N, ?_⟩
          dsimp [f']
          rw [if_pos hfx0]
          exact hfx
      have hle := ih M' f' h'
      omega

/-- Finite Pigeonhole (Injection form): if `[0..M)` injects into `[0..N)`, then `M ≤ N`. -/
theorem inj_le (N : Nat) : ∀ (M : Nat) (g : Nat → Nat),
    (∀ i, i < M → g i < N) →
    (∀ i j, i < M → j < M → g i = g j → i = j) →
    M ≤ N := by
  induction N with
  | zero =>
    intro M g hb _
    by_cases hM : M = 0
    · omega
    · have := hb 0 (by omega); omega
  | succ N ih =>
    intro M g hb hinj
    cases M with
    | zero => omega
    | succ M' =>
      let g' : Nat → Nat := fun i => if g i = N then g M' else g i
      have hb' : ∀ i, i < M' → g' i < N := by
        intro i hi
        have hi_lt := hb i (by omega)
        dsimp [g']
        by_cases hEq : g i = N
        · rw [if_pos hEq]
          have hM_lt := hb M' (by omega)
          by_cases hM_eq : g M' = N
          · have := hinj i M' (by omega) (by omega) (by omega)
            omega
          · omega
        · rw [if_neg hEq]; omega
      have hinj' : ∀ i j, i < M' → j < M' → g' i = g' j → i = j := by
        intro i j hi hj heq
        dsimp [g'] at heq
        by_cases hiN : g i = N <;> by_cases hjN : g j = N
        · exact hinj i j (by omega) (by omega) (by omega)
        · rw [if_pos hiN, if_neg hjN] at heq
          have := hinj M' j (by omega) (by omega) heq
          omega
        · rw [if_neg hiN, if_pos hjN] at heq
          have := hinj i M' (by omega) (by omega) heq
          omega
        · rw [if_neg hiN, if_neg hjN] at heq
          exact hinj i j (by omega) (by omega) heq
      have hle := ih M' g' hb' hinj'
      omega

/-- Duplicate-free predicate defined structurally. -/
def NoDup {α : Type} : List α → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDup xs

/-- Total indexing with default element. -/
def nthDef {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, i + 1 => nthDef d xs i

@[simp] theorem nthDef_nil {α : Type} (d : α) (i : Nat) : nthDef d [] i = d := rfl
@[simp] theorem nthDef_zero {α : Type} (d : α) (x : α) (xs : List α) : nthDef d (x :: xs) 0 = x := rfl
@[simp] theorem nthDef_succ {α : Type} (d : α) (x : α) (xs : List α) (i : Nat) :
    nthDef d (x :: xs) (i + 1) = nthDef d xs i := rfl

theorem nthDef_mem {α : Type} (d : α) (xs : List α) : ∀ (i : Nat),
    i < xs.length → nthDef d xs i ∈ xs := by
  induction xs with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    intro i hi
    cases i with
    | zero => exact List.Mem.head _
    | succ i' =>
      simp only [List.length_cons] at hi
      exact List.Mem.tail _ (ih i' (by omega))

theorem exists_nthDef_of_mem {α : Type} (d : α) {w : α} :
    ∀ (xs : List α), w ∈ xs → ∃ i, i < xs.length ∧ nthDef d xs i = w := by
  intro xs
  induction xs with
  | nil => intro hw; cases hw
  | cons u us ih =>
    intro hw
    cases hw with
    | head => exact ⟨0, by simp, rfl⟩
    | tail _ hm =>
      obtain ⟨i, hi, heq⟩ := ih hm
      exact ⟨i + 1, by simp only [List.length_cons]; omega, heq⟩

theorem nthDef_inj_of_noDup {α : Type} (d : α) (xs : List α) (hnd : NoDup xs) :
    ∀ i j, i < xs.length → j < xs.length → nthDef d xs i = nthDef d xs j → i = j := by
  induction xs with
  | nil => intro i _ hi _ _; simp at hi
  | cons x xs ih =>
    rcases hnd with ⟨hx, hnd_tl⟩
    intro i j hi hj heq
    simp only [List.length_cons] at hi hj
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [nthDef_zero, nthDef_succ] at heq
        have hmem := nthDef_mem d xs j' (by omega)
        rw [← heq] at hmem
        exact False.elim (hx hmem)
    | succ i' =>
      cases j with
      | zero =>
        simp only [nthDef_zero, nthDef_succ] at heq
        have hmem := nthDef_mem d xs i' (by omega)
        rw [heq] at hmem
        exact False.elim (hx hmem)
      | succ j' =>
        simp only [nthDef_succ] at heq
        have := ih hnd_tl i' j' (by omega) (by omega) heq
        omega

theorem noDup_of_nthDef_inj {α : Type} (d : α) :
    ∀ (xs : List α),
      (∀ i j, i < xs.length → j < xs.length → nthDef d xs i = nthDef d xs j → i = j) →
      NoDup xs := by
  intro xs
  induction xs with
  | nil => intro _; trivial
  | cons x rest ih =>
    intro hxs
    refine ⟨?_, ih (fun i j hi hj he => by
      have := hxs (i + 1) (j + 1)
        (by simp only [List.length_cons]; omega)
        (by simp only [List.length_cons]; omega) he
      omega)⟩
    intro hmem
    obtain ⟨k, hk, he⟩ := exists_nthDef_of_mem d rest hmem
    have h0k := hxs 0 (k + 1)
      (by simp only [List.length_cons]; omega)
      (by simp only [List.length_cons]; omega)
      (by simp only [nthDef_zero, nthDef_succ]; exact he.symm)
    omega

/-- Structural sum over a list. -/
def sumList {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumList f xs

@[simp] theorem sumList_nil {α : Type} (f : α → Nat) : sumList f [] = 0 := rfl
@[simp] theorem sumList_cons {α : Type} (f : α → Nat) (x : α) (xs : List α) :
    sumList f (x :: xs) = f x + sumList f xs := rfl

theorem foldl_add_eq_sumList {α : Type} (f : α → Nat) (xs : List α) :
    ∀ (init : Nat), xs.foldl (fun acc x => acc + f x) init = init + sumList f xs := by
  induction xs with
  | nil => intro init; simp
  | cons x xs ih =>
    intro init
    simp only [List.foldl_cons, sumList_cons]
    rw [ih (init + f x)]
    omega

theorem sumList_add {α : Type} (f g : α → Nat) (xs : List α) :
    sumList (fun x => f x + g x) xs = sumList f xs + sumList g xs := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp only [sumList_cons, ih]; omega

theorem sumList_le {α : Type} (f g : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, f x ≤ g x) : sumList f xs ≤ sumList g xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [sumList_cons]
    have h1 := h x (List.Mem.head _)
    have h2 := ih (fun y hy => h y (List.Mem.tail _ hy))
    omega

theorem sumList_append {α : Type} (f : α → Nat) (xs ys : List α) :
    sumList f (xs ++ ys) = sumList f xs + sumList f ys := by
  induction xs with
  | nil => simp
  | cons _ xs ih => simp only [List.cons_append, sumList_cons, ih]; omega

theorem sumList_const {α : Type} (c : Nat) (xs : List α) :
    sumList (fun _ => c) xs = c * xs.length := by
  induction xs with
  | nil => simp
  | cons _ tl ih =>
    simp only [sumList_cons, List.length_cons, ih, Nat.mul_add, Nat.mul_one]
    omega

/-- Count elements strictly above `S`. -/
def countGt (S : Nat) (xs : List Nat) : Nat :=
  sumList (fun a => b2n (decide (a > S))) xs

theorem filter_cons_pos {α : Type} (p : α → Bool) (x : α) (xs : List α) (h : p x = true) :
    (x :: xs).filter p = x :: xs.filter p := by
  simp [List.filter, h]

theorem filter_cons_neg {α : Type} (p : α → Bool) (x : α) (xs : List α) (h : p x = false) :
    (x :: xs).filter p = xs.filter p := by
  simp [List.filter, h]

theorem filter_partition_length {α : Type} (p q : α → Bool) (xs : List α)
    (hpq : ∀ x ∈ xs, q x = !(p x)) :
    xs.length = (xs.filter p).length + (xs.filter q).length := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    have h1 := hpq x (List.Mem.head _)
    have iht := ih (fun y hy => hpq y (List.Mem.tail _ hy))
    cases hpx : p x
    · have hqx : q x = true := by rw [h1, hpx]; rfl
      rw [filter_cons_neg p x tl hpx, filter_cons_pos q x tl hqx]
      simp only [List.length_cons]
      omega
    · have hqx : q x = false := by rw [h1, hpx]; rfl
      rw [filter_cons_pos p x tl hpx, filter_cons_neg q x tl hqx]
      simp only [List.length_cons]
      omega

theorem filter_partition_sumList {α : Type} (f : α → Nat) (p q : α → Bool) (xs : List α)
    (hpq : ∀ x ∈ xs, q x = !(p x)) :
    sumList f xs = sumList f (xs.filter p) + sumList f (xs.filter q) := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    have h1 := hpq x (List.Mem.head _)
    have iht := ih (fun y hy => hpq y (List.Mem.tail _ hy))
    cases hpx : p x
    · have hqx : q x = true := by rw [h1, hpx]; rfl
      rw [filter_cons_neg p x tl hpx, filter_cons_pos q x tl hqx]
      simp only [sumList_cons]
      omega
    · have hqx : q x = false := by rw [h1, hpx]; rfl
      rw [filter_cons_pos p x tl hpx, filter_cons_neg q x tl hqx]
      simp only [sumList_cons]
      omega

theorem sumList_ge_filter {α : Type} (f : α → Nat) (p : α → Bool) (xs : List α) :
    sumList f xs ≥ sumList f (xs.filter p) := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x tl ih =>
    cases hpx : p x
    · rw [filter_cons_neg p x tl hpx]
      simp only [sumList_cons]
      omega
    · rw [filter_cons_pos p x tl hpx]
      simp only [sumList_cons]
      omega

theorem mem_filter_imp {α : Type} (p : α → Bool) {x : α} {xs : List α} :
    x ∈ xs.filter p → x ∈ xs ∧ p x = true := by
  induction xs with
  | nil => intro h; simp at h
  | cons y ys ih =>
    intro h
    cases hp : p y
    · rw [filter_cons_neg p y ys hp] at h
      obtain ⟨h1, h2⟩ := ih h
      exact ⟨List.Mem.tail _ h1, h2⟩
    · rw [filter_cons_pos p y ys hp] at h
      cases h with
      | head => exact ⟨List.Mem.head _, hp⟩
      | tail _ hm =>
        obtain ⟨h1, h2⟩ := ih hm
        exact ⟨List.Mem.tail _ h1, h2⟩

theorem mem_filter_of {α : Type} (p : α → Bool) {x : α} {xs : List α} :
    x ∈ xs → p x = true → x ∈ xs.filter p := by
  induction xs with
  | nil => intro h _; cases h
  | cons y ys ih =>
    intro h hp
    cases h with
    | head =>
      rw [filter_cons_pos p x ys hp]
      exact List.Mem.head _
    | tail _ hm =>
      cases hpy : p y
      · rw [filter_cons_neg p y ys hpy]
        exact ih hm hp
      · rw [filter_cons_pos p y ys hpy]
        exact List.Mem.tail _ (ih hm hp)

def myFilterMap {α β : Type} (f : α → Option β) : List α → List β
  | [] => []
  | x :: xs =>
    match f x with
    | some y => y :: myFilterMap f xs
    | none => myFilterMap f xs

theorem myFilterMap_len_le {α β : Type} (f : α → Option β) (xs : List α) :
    (myFilterMap f xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [myFilterMap, List.length_cons]
    cases f x with
    | none => dsimp only []; omega
    | some _ => dsimp only []; simp only [List.length_cons]; omega

theorem mem_myFilterMap_of {α β : Type} (f : α → Option β) {x : α} {y : β} {xs : List α} :
    x ∈ xs → f x = some y → y ∈ myFilterMap f xs := by
  induction xs with
  | nil => intro h _; cases h
  | cons a xs ih =>
    intro h hf
    cases h with
    | head => simp [myFilterMap, hf]
    | tail _ hm =>
      simp only [myFilterMap]
      cases f a <;> simp [ih hm hf]

def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (finList n).map Fin.succ

theorem length_finList (n : Nat) : (finList n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finList, ih]

theorem mem_finList {n : Nat} (x : Fin n) : x ∈ finList n := by
  induction n with
  | zero => exact absurd x.isLt (Nat.not_lt_zero _)
  | succ n ih =>
    rcases x with ⟨v, hv⟩
    cases v with
    | zero => exact List.Mem.head _
    | succ k =>
      simp only [finList, List.mem_cons, List.mem_map]
      exact Or.inr ⟨⟨k, by omega⟩, ih ⟨k, by omega⟩, rfl⟩

theorem nthDef_finList_map {α : Type} (d : α) {n : Nat} :
    ∀ (g : Fin n → α) (x : Fin n),
      nthDef d ((finList n).map g) x.val = g x := by
  induction n with
  | zero => intro _ x; exact absurd x.isLt (Nat.not_lt_zero _)
  | succ n ih =>
    intro g x
    rcases x with ⟨v, hv⟩
    cases v with
    | zero => rfl
    | succ k =>
      simp only [finList, List.map_cons, nthDef_succ]
      have ihk := ih (fun i => g i.succ) ⟨k, by omega⟩
      rw [List.map_map]
      exact ihk

theorem forall_fin_of_all {n : Nat} (p : Fin n → Bool)
    (h : (finList n).all p = true) : ∀ x : Fin n, p x = true := by
  intro x
  rw [List.all_eq_true] at h
  exact h x (mem_finList x)

theorem exists_fin_of_any {n : Nat} (p : Fin n → Bool)
    (h : (finList n).any p = true) : ∃ x : Fin n, p x = true := by
  rw [List.any_eq_true] at h
  obtain ⟨x, _, hpx⟩ := h
  exact ⟨x, hpx⟩

theorem noDup_filter {α : Type} (p : α → Bool) {xs : List α} (hnd : NoDup xs) :
    NoDup (xs.filter p) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rcases hnd with ⟨hx, hnd_tl⟩
    cases hp : p x
    · rw [filter_cons_neg p x xs hp]
      exact ih hnd_tl
    · rw [filter_cons_pos p x xs hp]
      refine ⟨?_, ih hnd_tl⟩
      intro hm
      exact hx (mem_filter_imp p hm).1

theorem length_eq_filter_le_add_countGt (S : Nat) (xs : List Nat) :
    xs.length = (xs.filter (fun a => decide (a ≤ S))).length + countGt S xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold countGt at ih ⊢
    by_cases hx : x ≤ S
    · have h1 : decide (x ≤ S) = true := decide_eq_true hx
      have h2 : ¬ (x > S) := by omega
      rw [filter_cons_pos _ x xs h1]
      simp only [List.length_cons, sumList_cons, b2n_decide_neg h2]
      omega
    · have h1 : decide (x ≤ S) = false := decide_eq_false hx
      have h2 : x > S := by omega
      rw [filter_cons_neg _ x xs h1]
      simp only [List.length_cons, sumList_cons, b2n_decide_pos h2]
      omega

/-- Key Pigeonhole Corollary: among `N` pairwise-distinct positive addresses `≥ 1`,
    at most `S` are `≤ S`, so at least `N - S` are strictly `> S`. -/
theorem countGt_ge_sub (S : Nat) (xs : List Nat)
    (hpos : ∀ a ∈ xs, a ≥ 1) (hnd : NoDup xs) :
    countGt S xs ≥ xs.length - S := by
  have hsplit := length_eq_filter_le_add_countGt S xs
  let leList := xs.filter (fun a => decide (a ≤ S))
  have hle_nd : NoDup leList := noDup_filter _ hnd
  have hle_len : leList.length ≤ S := by
    apply inj_le S leList.length (fun i => nthDef 1 leList i - 1)
    · intro i hi
      have hm := nthDef_mem 1 leList i hi
      obtain ⟨hmx, hmp⟩ := mem_filter_imp (fun a => decide (a ≤ S)) hm
      have hge1 := hpos _ hmx
      have hleS : nthDef 1 leList i ≤ S := of_decide_eq_true hmp
      omega
    · intro i j hi hj heq
      have hmi := nthDef_mem 1 leList i hi
      have hmj := nthDef_mem 1 leList j hj
      have hge1_i := hpos _ (mem_filter_imp _ hmi).1
      have hge1_j := hpos _ (mem_filter_imp _ hmj).1
      have hval : nthDef 1 leList i = nthDef 1 leList j := by omega
      exact nthDef_inj_of_noDup 1 leList hle_nd i j hi hj hval
  change xs.length = leList.length + countGt S xs at hsplit
  omega

/-- Abstract F_2 vector space (characteristic-2 abelian group). -/
structure XorMod (V : Type) where
  zero      : V
  add       : V → V → V
  add_zero  : ∀ x, add x zero = x
  zero_add  : ∀ x, add zero x = x
  add_comm  : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_self  : ∀ x, add x x = zero

def comb {V : Type} (M : XorMod V) : List V → Nat → V
  | [], _ => M.zero
  | g :: gs, mask =>
    let rest := comb M gs (mask / 2)
    if mask % 2 == 1 then M.add g rest else rest

def InSpan {V : Type} (M : XorMod V) (gs : List V) (v : V) : Prop :=
  ∃ mask, mask < pow2 gs.length ∧ comb M gs mask = v

theorem comb_zero {V : Type} (M : XorMod V) (gs : List V) : comb M gs 0 = M.zero := by
  induction gs with
  | nil => rfl
  | cons _ gs ih => simp [comb, ih]

theorem comb_pow2 {V : Type} (M : XorMod V) (ws : List V) :
    ∀ (k : Nat), k < ws.length → comb M ws (pow2 k) = nthDef M.zero ws k := by
  induction ws with
  | nil => intro _ hk; simp at hk
  | cons w ws' ihw =>
    intro k hk
    simp only [List.length_cons] at hk
    cases k with
    | zero =>
      simp [comb, comb_zero M ws', M.add_zero]
    | succ k' =>
      simp only [comb, nthDef_succ]
      have hmod : ¬ ((pow2 (k' + 1) % 2 == 1) = true) := by
        rw [pow2_succ]; have : (2 * pow2 k') % 2 = 0 := by omega
        simp [this]
      have hdiv : pow2 (k' + 1) / 2 = pow2 k' := by rw [pow2_succ]; omega
      rw [if_neg hmod, hdiv]
      exact ihw k' (by omega)

theorem inSpan_zero {V : Type} (M : XorMod V) (gs : List V) : InSpan M gs M.zero :=
  ⟨0, pow2_pos gs.length, comb_zero M gs⟩

theorem inSpan_mem {V : Type} (M : XorMod V) (gs : List V) {v : V} (hv : v ∈ gs) :
    InSpan M gs v := by
  induction gs with
  | nil => cases hv
  | cons g gs ih =>
    cases hv with
    | head =>
      refine ⟨1, ?_, ?_⟩
      · simp only [List.length_cons, pow2_succ]
        have := pow2_pos gs.length; omega
      · simp [comb, comb_zero M gs, M.add_zero]
    | tail _ hm =>
      obtain ⟨m, hm_lt, hm_eq⟩ := ih hm
      refine ⟨2 * m, ?_, ?_⟩
      · simp only [List.length_cons, pow2_succ]; omega
      · have hmod : ¬ (((2 * m) % 2 == 1) = true) := by
          have : (2 * m) % 2 = 0 := by omega
          simp [this]
        have hdiv : (2 * m) / 2 = m := by omega
        simp only [comb]
        rw [if_neg hmod, hdiv, hm_eq]

def maskXor : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, m1, m2 =>
    let bit := if bxor (m1 % 2 == 1) (m2 % 2 == 1) then 1 else 0
    bit + 2 * maskXor k (m1 / 2) (m2 / 2)

theorem maskXor_lt_pow2 (k : Nat) : ∀ (m1 m2 : Nat), maskXor k m1 m2 < pow2 k := by
  induction k with
  | zero => intro _ _; simp [maskXor]
  | succ k ih =>
    intro m1 m2
    have ihr := ih (m1 / 2) (m2 / 2)
    simp only [maskXor, pow2_succ]
    cases bxor (m1 % 2 == 1) (m2 % 2 == 1) <;> simp <;> omega

theorem comb_maskXor {V : Type} (M : XorMod V) (gs : List V) :
    ∀ (m1 m2 : Nat),
      comb M gs (maskXor gs.length m1 m2) = M.add (comb M gs m1) (comb M gs m2) := by
  induction gs with
  | nil => intro _ _; simp [comb, M.add_zero]
  | cons g gs ih =>
    intro m1 m2
    have ihr := ih (m1 / 2) (m2 / 2)
    let b1 := (m1 % 2 == 1)
    let b2 := (m2 % 2 == 1)
    let r := maskXor gs.length (m1 / 2) (m2 / 2)
    let bit := if bxor b1 b2 then 1 else 0
    have hmod : ((bit + 2 * r) % 2 == 1) = bxor b1 b2 := by
      dsimp [bit]
      cases bxor b1 b2 <;> simp <;> omega
    have hdiv : (bit + 2 * r) / 2 = r := by
      dsimp [bit]
      cases bxor b1 b2 <;> simp <;> omega
    simp only [List.length_cons, maskXor, comb]
    change (if (bit + 2 * r) % 2 == 1 then M.add g (comb M gs ((bit + 2 * r) / 2))
            else comb M gs ((bit + 2 * r) / 2)) =
           M.add (if b1 then M.add g (comb M gs (m1 / 2)) else comb M gs (m1 / 2))
                 (if b2 then M.add g (comb M gs (m2 / 2)) else comb M gs (m2 / 2))
    rw [hmod, hdiv]
    dsimp [r]
    rw [ihr]
    let x := comb M gs (m1 / 2)
    let y := comb M gs (m2 / 2)
    change (if bxor b1 b2 = true then M.add g (M.add x y) else M.add x y) =
           M.add (if b1 = true then M.add g x else x) (if b2 = true then M.add g y else y)
    cases b1 <;> cases b2 <;> simp [bxor]
    · rw [← M.add_assoc, M.add_comm g x, M.add_assoc]
    · rw [M.add_assoc]
    · rw [M.add_assoc g x (M.add g y), ← M.add_assoc x g y, M.add_comm x g,
          M.add_assoc g x y, ← M.add_assoc g g (M.add x y), M.add_self, M.zero_add]

theorem inSpan_add {V : Type} (M : XorMod V) (gs : List V) {x y : V}
    (hx : InSpan M gs x) (hy : InSpan M gs y) : InSpan M gs (M.add x y) := by
  obtain ⟨m1, _, hm1⟩ := hx
  obtain ⟨m2, _, hm2⟩ := hy
  refine ⟨maskXor gs.length m1 m2, maskXor_lt_pow2 gs.length m1 m2, ?_⟩
  rw [comb_maskXor, hm1, hm2]

theorem inSpan_mono {V : Type} (M : XorMod V) (gs1 : List V) {gs2 : List V}
    (hsub : ∀ g ∈ gs1, InSpan M gs2 g) :
    ∀ {v : V}, InSpan M gs1 v → InSpan M gs2 v := by
  induction gs1 with
  | nil =>
    intro v ⟨mask, _, hm⟩
    have hcz : comb M [] mask = M.zero := rfl
    rw [← hm, hcz]
    exact inSpan_zero M gs2
  | cons g gs1 ih =>
    intro v ⟨mask, hlt, hm⟩
    rw [← hm]
    simp only [comb]
    simp only [List.length_cons, pow2_succ] at hlt
    have hrest : InSpan M gs2 (comb M gs1 (mask / 2)) :=
      ih (fun x hx => hsub x (List.Mem.tail _ hx)) ⟨mask / 2, by omega, rfl⟩
    by_cases hb : (mask % 2 == 1) = true
    · rw [if_pos hb]
      exact inSpan_add M gs2 (hsub g (List.Mem.head _)) hrest
    · rw [if_neg hb]
      exact hrest

/-- Encode `k` linear boolean functionals on `v` into a natural number `< 2^k`. -/
def encodeBits {V : Type} (evalBit : Nat → V → Bool) : Nat → V → Nat
  | 0, _ => 0
  | k + 1, v => (if evalBit 0 v then 1 else 0) + 2 * encodeBits (fun i => evalBit (i + 1)) k v

theorem encodeBits_add_zero_on {V : Type} (M : XorMod V) (k : Nat) :
    ∀ (evalBit : Nat → V → Bool) (v0 u : V),
      (∀ j x w, evalBit j (M.add x w) = bxor (evalBit j x) (evalBit j w)) →
      (∀ j, j < k → evalBit j v0 = false) →
      encodeBits evalBit k (M.add v0 u) = encodeBits evalBit k u := by
  induction k with
  | zero => intro _ _ _ _ _; rfl
  | succ k ih =>
    intro evalBit v0 u hadd hv0
    simp only [encodeBits, hadd 0, hv0 0 (by omega), false_bxor]
    have ihk := ih (fun i => evalBit (i + 1)) v0 u
      (fun j x w => hadd (j + 1) x w) (fun j hj => hv0 (j + 1) (by omega))
    rw [ihk]

theorem eval_comb_false_of_all_false {V : Type} (M : XorMod V) (ws : List V) (f : V → Bool)
    (fz : f M.zero = false)
    (fa : ∀ x w, f (M.add x w) = bxor (f x) (f w))
    (fw : ∀ w ∈ ws, f w = false) :
    ∀ m, f (comb M ws m) = false := by
  induction ws with
  | nil => intro _; exact fz
  | cons w ws' ih =>
    intro m
    simp only [comb]
    have hr := ih (fun u hu => fw u (List.Mem.tail _ hu)) (m / 2)
    by_cases hb : (m % 2 == 1) = true
    · rw [if_pos hb, fa, fw w (List.Mem.head _), hr]; rfl
    · rw [if_neg hb]; exact hr

theorem encodeBits_comb_pivots {V : Type} (M : XorMod V) (vs : List V) :
    ∀ (evalBit : Nat → V → Bool),
      (∀ j, evalBit j M.zero = false) →
      (∀ j x y, evalBit j (M.add x y) = bxor (evalBit j x) (evalBit j y)) →
      (∀ i j, i < vs.length → j < vs.length → evalBit j (nthDef M.zero vs i) = (i == j)) →
      ∀ y, y < pow2 vs.length → encodeBits evalBit vs.length (comb M vs y) = y := by
  induction vs with
  | nil =>
    intro evalBit _ _ _ y hy
    simp only [List.length_nil, pow2_zero] at hy
    simp only [List.length_nil, encodeBits]
    omega
  | cons v0 vs ih =>
    intro evalBit hz hadd hpiv y hy
    simp only [List.length_cons, pow2_succ] at hy
    have ih_half := ih (fun i => evalBit (i + 1))
      (fun j => hz (j + 1)) (fun j x w => hadd (j + 1) x w)
      (by intro i j hi hj
          have h1 := hpiv (i + 1) (j + 1)
            (by simp only [List.length_cons]; omega)
            (by simp only [List.length_cons]; omega)
          simpa using h1)
      (y / 2) (by omega)
    have h0_rest : ∀ m, evalBit 0 (comb M vs m) = false := by
      apply eval_comb_false_of_all_false M vs (evalBit 0) (hz 0) (hadd 0)
      intro w hw
      obtain ⟨i, hi, rfl⟩ := exists_nthDef_of_mem M.zero vs hw
      have hp := hpiv (i + 1) 0 (by simp only [List.length_cons]; omega) (by simp)
      simpa using hp
    have h0_v0 : evalBit 0 v0 = true := by
      have hp := hpiv 0 0 (by simp) (by simp)
      simpa using hp
    have hv0_hi : ∀ j, j < vs.length → evalBit (j + 1) v0 = false := by
      intro j hj
      have hp := hpiv 0 (j + 1) (by simp) (by simp only [List.length_cons]; omega)
      simpa using hp
    simp only [List.length_cons, encodeBits, comb]
    by_cases hm : y % 2 = 1
    · have hb : (y % 2 == 1) = true := by simp [hm]
      rw [if_pos hb, hadd 0, h0_v0, h0_rest (y / 2)]
      have htr : (bxor true false = true) := rfl
      rw [if_pos htr]
      rw [encodeBits_add_zero_on M vs.length (fun i => evalBit (i + 1)) v0 _
            (fun j x w => hadd (j + 1) x w) hv0_hi]
      rw [ih_half]
      omega
    · have hmod0 : y % 2 = 0 := by omega
      have hb : ¬ ((y % 2 == 1) = true) := by simp [hmod0]
      rw [if_neg hb]
      have hf : ¬ (evalBit 0 (comb M vs (y / 2)) = true) := by simp [h0_rest (y / 2)]
      rw [if_neg hf, ih_half]
      omega

/-- Fundamental F_2 Pivot Dimension Bound:
    If `vs` has diagonal linear functionals `evalBit j (vs[i]) = (i == j)` and every `v ∈ vs`
    lies in `InSpan M gs`, then `vs.length ≤ gs.length`. -/
theorem pivots_le_length {V : Type} (M : XorMod V) (gs vs : List V)
    (evalBit : Nat → V → Bool)
    (hz : ∀ j, evalBit j M.zero = false)
    (hadd : ∀ j x y, evalBit j (M.add x y) = bxor (evalBit j x) (evalBit j y))
    (hpiv : ∀ i j, i < vs.length → j < vs.length → evalBit j (nthDef M.zero vs i) = (i == j))
    (hspan : ∀ v ∈ vs, InSpan M gs v) :
    vs.length ≤ gs.length := by
  apply le_of_pow2_le
  apply surj_le (pow2 gs.length) (pow2 vs.length) (fun mask => encodeBits evalBit vs.length (comb M gs mask))
  intro y hy
  have hcomb_in : InSpan M gs (comb M vs y) :=
    inSpan_mono M vs hspan ⟨y, hy, rfl⟩
  obtain ⟨mask, hmask_lt, hmask_eq⟩ := hcomb_in
  refine ⟨mask, hmask_lt, ?_⟩
  rw [hmask_eq]
  exact encodeBits_comb_pivots M vs evalBit hz hadd hpiv y hy

end Matmul4x4.Proofs.Pigeonhole
