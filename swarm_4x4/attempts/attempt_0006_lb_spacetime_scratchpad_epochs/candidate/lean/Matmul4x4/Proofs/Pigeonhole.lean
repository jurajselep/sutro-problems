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

def b2n (b : Bool) : Nat := if b then 1 else 0

/-- Power of 2 defined directly by structural recursion. -/
def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

theorem pow2_pos (n : Nat) : 0 < pow2 n := by
  induction n with
  | zero => decide
  | succ _ ih => unfold pow2; omega

theorem pow2_strict_mono {a b : Nat} (h : a < b) : pow2 a < pow2 b := by
  induction h with
  | refl =>
    have := pow2_pos a
    unfold pow2; omega
  | step _ ih =>
    unfold pow2; omega

theorem le_of_pow2_le {a b : Nat} (h : pow2 a ≤ pow2 b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := by omega
    have := pow2_strict_mono hlt
    omega

/-- Finite Pigeonhole (Surjection form): if `[0..N)` surjects onto `[0..M)`, then `M ≤ N`. -/
theorem surj_le : ∀ (N M : Nat) (f : Nat → Nat),
    (∀ y, y < M → ∃ x, x < N ∧ f x = y) → M ≤ N
  | 0, M, f, h => by
    by_cases hM : M = 0
    · omega
    · obtain ⟨x, hx, _⟩ := h 0 (by omega)
      omega
  | N + 1, M, f, h => by
    match M with
    | 0 => omega
    | M' + 1 =>
      let f' : Nat → Nat := fun x => if f x = M' then f N else f x
      have h' : ∀ y, y < M' → ∃ x, x < N ∧ f' x = y := by
        intro y hy
        obtain ⟨x, hx, hfx⟩ := h y (by omega)
        by_cases hxN : x < N
        · refine ⟨x, hxN, ?_⟩
          simp only [f']
          split
          · next hEq => omega
          · exact hfx
        · have hxEq : x = N := by omega
          subst hxEq
          obtain ⟨x0, hx0, hfx0⟩ := h M' (by omega)
          have hx0N : x0 < N := by
            by_cases hc : x0 < N
            · exact hc
            · have : x0 = N := by omega
              subst this; omega
          refine ⟨x0, hx0N, ?_⟩
          simp only [f', hfx0, ↓reduceIte, hfx]
      have ih := surj_le N M' f' h'
      omega

/-- Finite Pigeonhole (Injection form): if `[0..M)` injects into `[0..N)`, then `M ≤ N`. -/
theorem inj_le : ∀ (N M : Nat) (g : Nat → Nat),
    (∀ i, i < M → g i < N) →
    (∀ i j, i < M → j < M → g i = g j → i = j) →
    M ≤ N
  | 0, M, g, hb, _ => by
    by_cases hM : M = 0
    · omega
    · have := hb 0 (by omega); omega
  | N + 1, M, g, hb, hinj => by
    match M with
    | 0 => omega
    | M' + 1 =>
      let g' : Nat → Nat := fun i => if g i = N then g M' else g i
      have hb' : ∀ i, i < M' → g' i < N := by
        intro i hi
        have hi_lt := hb i (by omega)
        simp only [g']
        split
        · next hEq =>
          have hM_lt := hb M' (by omega)
          by_cases hM_eq : g M' = N
          · have := hinj i M' (by omega) (by omega) (by omega)
            omega
          · omega
        · next hNe => omega
      have hinj' : ∀ i j, i < M' → j < M' → g' i = g' j → i = j := by
        intro i j hi hj heq
        simp only [g'] at heq
        split at heq <;> split at heq
        · next hiN hjN =>
          exact hinj i j (by omega) (by omega) (by omega)
        · next hiN hjN =>
          have := hinj M' j (by omega) (by omega) heq
          omega
        · next hiN hjN =>
          have := hinj i M' (by omega) (by omega) heq
          omega
        · exact hinj i j (by omega) (by omega) heq
      have ih := inj_le N M' g' hb' hinj'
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

theorem nthDef_mem {α : Type} (d : α) : ∀ (xs : List α) (i : Nat),
    i < xs.length → nthDef d xs i ∈ xs
  | [], _, h => by simp at h
  | x :: _, 0, _ => List.Mem.head _
  | _ :: xs, i + 1, h => List.Mem.tail _ (nthDef_mem d xs i (by simp at h; omega))

theorem nthDef_inj_of_noDup {α : Type} (d : α) : ∀ (xs : List α),
    NoDup xs → ∀ i j, i < xs.length → j < xs.length → nthDef d xs i = nthDef d xs j → i = j
  | [], _, i, _, hi, _, _ => by simp at hi
  | x :: xs, ⟨hx, hnd⟩, 0, 0, _, _, _ => rfl
  | x :: xs, ⟨hx, _⟩, 0, j + 1, _, hj, heq => by
    have hmem := nthDef_mem d xs j (by simp at hj; omega)
    rw [← heq] at hmem
    exact False.elim (hx hmem)
  | x :: xs, ⟨hx, _⟩, i + 1, 0, hi, _, heq => by
    have hmem := nthDef_mem d xs i (by simp at hi; omega)
    rw [heq] at hmem
    exact False.elim (hx hmem)
  | _ :: xs, ⟨_, hnd⟩, i + 1, j + 1, hi, hj, heq => by
    have := nthDef_inj_of_noDup d xs hnd i j (by simp at hi; omega) (by simp at hj; omega) heq
    omega

/-- Structural sum over a list. -/
def sumList {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumList f xs

theorem foldl_add_eq_sumList {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (init : Nat), xs.foldl (fun acc x => acc + f x) init = init + sumList f xs
  | [], init => by simp [sumList]
  | x :: xs, init => by
    simp only [List.foldl_cons, sumList]
    rw [foldl_add_eq_sumList f xs (init + f x)]
    omega

theorem sumList_add {α : Type} (f g : α → Nat) :
    ∀ (xs : List α), sumList (fun x => f x + g x) xs = sumList f xs + sumList g xs
  | [] => rfl
  | _ :: xs => by simp only [sumList, sumList_add f g xs]; omega

theorem sumList_le {α : Type} (f g : α → Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, f x ≤ g x) → sumList f xs ≤ sumList g xs
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
    simp only [sumList]
    have h1 := h x (List.Mem.head _)
    have h2 := sumList_le f g xs (fun y hy => h y (List.Mem.tail _ hy))
    omega

theorem sumList_append {α : Type} (f : α → Nat) :
    ∀ (xs ys : List α), sumList f (xs ++ ys) = sumList f xs + sumList f ys
  | [], _ => by simp [sumList]
  | _ :: xs, ys => by simp only [List.cons_append, sumList, sumList_append f xs ys]; omega

/-- Count elements strictly above `S`. -/
def countGt (S : Nat) (xs : List Nat) : Nat :=
  sumList (fun a => b2n (decide (a > S))) xs

/-- Filter preserving `NoDup`. -/
theorem mem_filter_imp {α : Type} (p : α → Bool) {x : α} :
    ∀ {xs : List α}, x ∈ xs.filter p → x ∈ xs ∧ p x = true
  | [], h => by simp at h
  | y :: ys, h => by
    simp only [List.filter] at h
    split at h
    · next hp =>
      cases h with
      | head => exact ⟨List.Mem.head _, hp⟩
      | tail _ hm =>
        obtain ⟨h1, h2⟩ := mem_filter_imp p hm
        exact ⟨List.Mem.tail _ h1, h2⟩
    · obtain ⟨h1, h2⟩ := mem_filter_imp p h
      exact ⟨List.Mem.tail _ h1, h2⟩

theorem mem_filter_of {α : Type} (p : α → Bool) {x : α} :
    ∀ {xs : List α}, x ∈ xs → p x = true → x ∈ xs.filter p
  | [], h, _ => by cases h
  | _ :: _, List.Mem.head _, hp => by simp [List.filter, hp]
  | _ :: ys, List.Mem.tail _ hm, hp => by
    simp only [List.filter]
    split <;> simp [mem_filter_of p hm hp]

def myFilterMap {α β : Type} (f : α → Option β) : List α → List β
  | [] => []
  | x :: xs =>
    match f x with
    | some y => y :: myFilterMap f xs
    | none => myFilterMap f xs

theorem myFilterMap_len_le {α β : Type} (f : α → Option β) :
    ∀ (xs : List α), (myFilterMap f xs).length ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := myFilterMap_len_le f xs
    simp only [myFilterMap, List.length_cons]
    cases f x <;> simp <;> omega

theorem mem_myFilterMap_of {α β : Type} (f : α → Option β) {x : α} {y : β} :
    ∀ {xs : List α}, x ∈ xs → f x = some y → y ∈ myFilterMap f xs
  | [], h, _ => by cases h
  | _ :: _, List.Mem.head _, hf => by simp [myFilterMap, hf]
  | a :: xs, List.Mem.tail _ hm, hf => by
    simp only [myFilterMap]
    cases f a <;> simp [mem_myFilterMap_of f hm hf]

def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (finList n).map Fin.succ

theorem length_finList : ∀ (n : Nat), (finList n).length = n
  | 0 => rfl
  | n + 1 => by simp [finList, length_finList n]

theorem mem_finList : ∀ {n : Nat} (x : Fin n), x ∈ finList n
  | 0, ⟨_, h⟩ => by omega
  | _ + 1, ⟨0, _⟩ => List.Mem.head _
  | n + 1, ⟨k + 1, hk⟩ => by
    simp only [finList, List.mem_cons, List.mem_map]
    exact Or.inr ⟨⟨k, by omega⟩, mem_finList ⟨k, by omega⟩, rfl⟩

theorem nthDef_finList_map {α : Type} (d : α) :
    ∀ {n : Nat} (g : Fin n → α) (x : Fin n),
      nthDef d ((finList n).map g) x.val = g x
  | 0, _, ⟨_, h⟩ => by omega
  | _ + 1, _, ⟨0, _⟩ => rfl
  | n + 1, g, ⟨k + 1, hk⟩ => by
    simp only [finList, List.map_cons, nthDef]
    have ih := nthDef_finList_map d (fun i => g i.succ) ⟨k, by omega⟩
    rw [List.map_map]
    exact ih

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

theorem noDup_filter {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, NoDup xs → NoDup (xs.filter p)
  | [], _ => trivial
  | x :: xs, ⟨hx, hnd⟩ => by
    simp only [List.filter]
    split
    · refine ⟨?_, noDup_filter p hnd⟩
      intro hm
      exact hx (mem_filter_imp p hm).1
    · exact noDup_filter p hnd

theorem length_eq_filter_le_add_countGt (S : Nat) :
    ∀ (xs : List Nat), xs.length = (xs.filter (fun a => decide (a ≤ S))).length + countGt S xs
  | [] => rfl
  | x :: xs => by
    have ih := length_eq_filter_le_add_countGt S xs
    simp only [List.length_cons, List.filter, countGt, sumList, b2n]
    by_cases hx : x ≤ S
    · have h1 : decide (x ≤ S) = true := decide_eq_true hx
      have h2 : decide (x > S) = false := decide_eq_false (by omega)
      simp only [h1, h2, List.length_cons]; omega
    · have h1 : decide (x ≤ S) = false := decide_eq_false hx
      have h2 : decide (x > S) = true := decide_eq_true (by omega)
      simp only [h1, h2]; omega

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

theorem comb_zero {V : Type} (M : XorMod V) : ∀ (gs : List V), comb M gs 0 = M.zero
  | [] => rfl
  | _ :: gs => by simp [comb, comb_zero M gs]

theorem inSpan_zero {V : Type} (M : XorMod V) (gs : List V) : InSpan M gs M.zero :=
  ⟨0, pow2_pos gs.length, comb_zero M gs⟩

theorem inSpan_mem {V : Type} (M : XorMod V) :
    ∀ (gs : List V) {v : V}, v ∈ gs → InSpan M gs v
  | [], h => by cases h
  | g :: gs, h => by
    cases h with
    | head =>
      refine ⟨1, ?_, ?_⟩
      · have := pow2_pos gs.length; unfold pow2; omega
      · simp [comb, comb_zero M gs, M.add_zero]
    | tail _ hm =>
      obtain ⟨m, hm_lt, hm_eq⟩ := inSpan_mem M gs hm
      refine ⟨2 * m, ?_, ?_⟩
      · unfold pow2; omega
      · have hmod : (2 * m) % 2 = 0 := by omega
        have hdiv : (2 * m) / 2 = m := by omega
        simp [comb, hmod, hdiv, hm_eq]

def maskXor : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, m1, m2 =>
    let bit := if bxor (m1 % 2 == 1) (m2 % 2 == 1) then 1 else 0
    bit + 2 * maskXor k (m1 / 2) (m2 / 2)

theorem maskXor_lt_pow2 : ∀ (k m1 m2 : Nat), maskXor k m1 m2 < pow2 k
  | 0, _, _ => by decide
  | k + 1, m1, m2 => by
    have ih := maskXor_lt_pow2 k (m1 / 2) (m2 / 2)
    simp only [maskXor, pow2]
    split <;> omega

theorem comb_maskXor {V : Type} (M : XorMod V) :
    ∀ (gs : List V) (m1 m2 : Nat),
      comb M gs (maskXor gs.length m1 m2) = M.add (comb M gs m1) (comb M gs m2)
  | [], _, _ => by simp [comb, M.add_zero]
  | g :: gs, m1, m2 => by
    have ih := comb_maskXor M gs (m1 / 2) (m2 / 2)
    let b1 := (m1 % 2 == 1)
    let b2 := (m2 % 2 == 1)
    let r := maskXor gs.length (m1 / 2) (m2 / 2)
    let bit := if bxor b1 b2 then 1 else 0
    have hmod : (bit + 2 * r) % 2 == 1 = bxor b1 b2 := by
      dsimp [bit]
      cases hbx : bxor b1 b2 <;> simp <;> omega
    have hdiv : (bit + 2 * r) / 2 = r := by
      dsimp [bit]
      cases bxor b1 b2 <;> simp <;> omega
    simp only [List.length_cons, maskXor, comb]
    change (if (bit + 2 * r) % 2 == 1 then M.add g (comb M gs ((bit + 2 * r) / 2))
            else comb M gs ((bit + 2 * r) / 2)) =
           M.add (if b1 then M.add g (comb M gs (m1 / 2)) else comb M gs (m1 / 2))
                 (if b2 then M.add g (comb M gs (m2 / 2)) else comb M gs (m2 / 2))
    rw [hmod, hdiv]
    change (if bxor b1 b2 then M.add g (comb M gs r) else comb M gs r) = _
    dsimp [r]
    rw [ih]
    let x := comb M gs (m1 / 2)
    let y := comb M gs (m2 / 2)
    cases b1 <;> cases b2 <;> simp only [bxor, ↓reduceIte, Bool.false_eq_true]
    · rfl
    · rw [← M.add_assoc, M.add_comm x g, M.add_assoc]
    · rw [M.add_assoc]
    · rw [M.add_assoc g x (M.add g y), ← M.add_assoc x g y, M.add_comm x g,
          M.add_assoc g x y, ← M.add_assoc g g (M.add x y), M.add_self, M.zero_add]

theorem inSpan_add {V : Type} (M : XorMod V) (gs : List V) {x y : V}
    (hx : InSpan M gs x) (hy : InSpan M gs y) : InSpan M gs (M.add x y) := by
  obtain ⟨m1, _, hm1⟩ := hx
  obtain ⟨m2, _, hm2⟩ := hy
  refine ⟨maskXor gs.length m1 m2, maskXor_lt_pow2 gs.length m1 m2, ?_⟩
  rw [comb_maskXor, hm1, hm2]

theorem inSpan_mono {V : Type} (M : XorMod V) :
    ∀ (gs1 : List V) {gs2 : List V} {v : V},
      (∀ g ∈ gs1, InSpan M gs2 g) → InSpan M gs1 v → InSpan M gs2 v
  | [], _, _, _, ⟨_, _, hm⟩ => by rw [← hm, comb_zero]; exact inSpan_zero M _
  | g :: gs1, gs2, _, hsub, ⟨mask, hlt, hm⟩ => by
    rw [← hm]; simp only [comb]
    have hrest : InSpan M gs2 (comb M gs1 (mask / 2)) :=
      inSpan_mono M gs1 (fun x hx => hsub x (List.Mem.tail _ hx))
        ⟨mask / 2, by unfold pow2 at hlt; omega, rfl⟩
    split
    · exact inSpan_add M gs2 (hsub g (List.Mem.head _)) hrest
    · exact hrest

/-- Encode `k` linear boolean functionals on `v` into a natural number `< 2^k`. -/
def encodeBits {V : Type} (evalBit : Nat → V → Bool) : Nat → V → Nat
  | 0, _ => 0
  | k + 1, v => (if evalBit 0 v then 1 else 0) + 2 * encodeBits (fun i => evalBit (i + 1)) k v

theorem encodeBits_add_zero_on {V : Type} (M : XorMod V) :
    ∀ (k : Nat) (evalBit : Nat → V → Bool) (v0 u : V),
      (∀ j x w, evalBit j (M.add x w) = bxor (evalBit j x) (evalBit j w)) →
      (∀ j, j < k → evalBit j v0 = false) →
      encodeBits evalBit k (M.add v0 u) = encodeBits evalBit k u
  | 0, _, _, _, _, _ => rfl
  | k + 1, evalBit, v0, u, hadd, hv0 => by
    simp only [encodeBits, hadd 0, hv0 0 (by omega), false_bxor]
    have ih := encodeBits_add_zero_on M k (fun i => evalBit (i + 1)) v0 u
      (fun j x w => hadd (j + 1) x w) (fun j hj => hv0 (j + 1) (by omega))
    rw [ih]

theorem encodeBits_comb_pivots {V : Type} (M : XorMod V) :
    ∀ (vs : List V) (evalBit : Nat → V → Bool),
      (∀ j, evalBit j M.zero = false) →
      (∀ j x y, evalBit j (M.add x y) = bxor (evalBit j x) (evalBit j y)) →
      (∀ i j, i < vs.length → j < vs.length → evalBit j (nthDef M.zero vs i) = (i == j)) →
      ∀ y, y < pow2 vs.length → encodeBits evalBit vs.length (comb M vs y) = y
  | [], evalBit, _, _, _, y, hy => by
    unfold pow2 at hy; simp [encodeBits]; omega
  | v0 :: vs, evalBit, hz, hadd, hpiv, y, hy => by
    have ih := encodeBits_comb_pivots M vs (fun i => evalBit (i + 1))
      (fun j => hz (j + 1)) (fun j x w => hadd (j + 1) x w)
      (by intro i j hi hj
          have h1 := hpiv (i + 1) (j + 1) (by simp; omega) (by simp; omega)
          simpa [nthDef] using h1)
      (y / 2) (by simp only [List.length_cons, pow2] at hy; omega)
    have h0_rest : ∀ m, evalBit 0 (comb M vs m) = false := by
      intro m
      have haux : ∀ (ws : List V) (f : V → Bool),
          f M.zero = false →
          (∀ x w, f (M.add x w) = bxor (f x) (f w)) →
          (∀ w ∈ ws, f w = false) →
          ∀ m, f (comb M ws m) = false := by
        intro ws f fz fa fw m
        induction ws generalizing m with
        | nil => exact fz
        | cons w ws' ihw =>
          simp only [comb]
          have hr := ihw (fun u hu => fw u (List.Mem.tail _ hu)) (m / 2)
          split
          · rw [fa, fw w (List.Mem.head _), hr]; rfl
          · exact hr
      apply haux vs (evalBit 0) (hz 0) (hadd 0)
      intro w hw
      have hex : ∃ i, i < vs.length ∧ nthDef M.zero vs i = w := by
        induction vs with
        | nil => cases hw
        | cons u us ihu =>
          cases hw with
          | head => exact ⟨0, by simp, rfl⟩
          | tail _ hmem =>
            obtain ⟨i, hi, heq⟩ := ihu hmem
            exact ⟨i + 1, by simp; omega, heq⟩
      obtain ⟨i, hi, rfl⟩ := hex
      have hp := hpiv (i + 1) 0 (by simp; omega) (by simp)
      simpa [nthDef] using hp
    have h0_v0 : evalBit 0 v0 = true := by
      have hp := hpiv 0 0 (by simp) (by simp)
      simpa [nthDef] using hp
    have hv0_hi : ∀ j, j < vs.length → evalBit (j + 1) v0 = false := by
      intro j hj
      have hp := hpiv 0 (j + 1) (by simp) (by simp; omega)
      simpa [nthDef] using hp
    simp only [List.length_cons, encodeBits, comb]
    by_cases hm : y % 2 = 1
    · have hb : (y % 2 == 1) = true := by simp [hm]
      simp only [hb, ↓reduceIte, hadd 0, h0_v0, h0_rest]
      have htr : bxor true false = true := rfl
      rw [htr, ↓reduceIte]
      rw [encodeBits_add_zero_on M vs.length (fun i => evalBit (i + 1)) v0 _
            (fun j x w => hadd (j + 1) x w) hv0_hi]
      rw [ih]
      omega
    · have hmod0 : y % 2 = 0 := by omega
      have hb : (y % 2 == 1) = false := by simp [hmod0]
      simp only [hb, Bool.false_eq_true, ↓reduceIte, h0_rest]
      rw [ih]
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
