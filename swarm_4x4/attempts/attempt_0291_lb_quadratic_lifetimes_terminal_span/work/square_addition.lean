private theorem square_monom (k : Nat) (x y : Monom)
    (hx : x.length = 1) (hy : y.length = 1) :
    (monomMul x y == [k,k]) = ((x == [k]) && (y == [k])) := by
  obtain ⟨x, rfl⟩ : ∃ a, x = [a] := by
    cases x with
    | nil => simp at hx
    | cons a t => cases t with
      | nil => exact ⟨a,rfl⟩
      | cons b t => simp at hx
  obtain ⟨y, rfl⟩ : ∃ a, y = [a] := by
    cases y with
    | nil => simp at hy
    | cons a t => cases t with
      | nil => exact ⟨a,rfl⟩
      | cons b t => simp at hy
  rw [monomMul_singletons]
  split <;> simp [list1_beq, list2_beq, Bool.and_comm]

private theorem inner_square (k : Nat) (x : Monom) (c : Int) (q : Poly)
    (hx : x.length = 1) (hq : ∀ t ∈ q, t.1.length = 1) :
    q.foldr (fun t b => bxor ((monomMul x t.1 == [k,k]) &&
      (intOdd c && intOdd t.2)) b) false =
      (((x == [k]) && intOdd c) && coeffMod2 [k] q) := by
  induction q with
  | nil => simp [bxor_false]
  | cons t rest ih =>
    obtain ⟨y,d⟩ := t
    have hy := hq (y,d) (List.Mem.head _)
    simp only [List.foldr_cons, coeffMod2_cons]
    rw [square_monom k x y hx hy, ih (fun t ht => hq t (List.Mem.tail _ ht))]
    cases (x == [k]) <;> cases (y == [k]) <;> cases intOdd c <;>
      cases intOdd d <;> cases coeffMod2 [k] rest <;> rfl

private theorem outer_square (k : Nat) (p q acc : Poly)
    (hp : ∀ t ∈ p, t.1.length = 1) (hq : ∀ t ∈ q, t.1.length = 1) :
    coeffMod2 [k,k] (p.foldl (fun acc x =>
      q.foldl (fun acc y => polyInsert (monomMul x.1 y.1) (x.2 * y.2) acc) acc) acc) =
        bxor (coeffMod2 [k,k] acc) (coeffMod2 [k] p && coeffMod2 [k] q) := by
  induction p generalizing acc with
  | nil => simp [bxor_false]
  | cons t rest ih =>
    obtain ⟨x,c⟩ := t
    have hx := hp (x,c) (List.Mem.head _)
    simp only [List.foldl_cons, coeffMod2_cons]
    rw [ih _ (fun t ht => hp t (List.Mem.tail _ ht)), inner_mul_foldl, inner_square k x c q hx hq]
    cases coeffMod2 [k,k] acc <;> cases (x == [k]) <;> cases intOdd c <;>
      cases coeffMod2 [k] rest <;> cases coeffMod2 [k] q <;> rfl

/-- The square coefficient detects a coordinate present in both actual factors. -/
theorem square_product (k : Nat) {x y z : Poly}
    (hx : ValidDeg x) (hy : ValidDeg y) (h : polyMulChecked x y = some z) :
    coeffMod2 [k,k] z = (coeffMod2 [k] x && coeffMod2 [k] y) := by
  cases x with
  | nil =>
    simp [polyMulChecked] at h
    subst z
    rfl
  | cons a xs =>
    cases y with
    | nil =>
      simp [polyMulChecked] at h
      subst z
      simp
    | cons b ys =>
      have hleft := maxDeg_ge_mem (p := a :: xs) (List.Mem.head xs)
      have hright := maxDeg_ge_mem (p := b :: ys) (List.Mem.head ys)
      have ha := (hx a (List.Mem.head xs)).1
      have hb := (hy b (List.Mem.head ys)).1
      simp only [polyMulChecked, List.isEmpty_cons, Bool.or_self, Bool.false_eq_true,
        if_false] at h
      split at h
      · contradiction
      · rename_i hdeg
        obtain rfl := Option.some.inj h
        simpa [false_bxor] using outer_square k (a :: xs) (b :: ys) []
          (fun t ht => by
            have := (hx t ht).1
            have := maxDeg_ge_mem ht
            omega)
          (fun t ht => by
            have := (hy t ht).1
            have := maxDeg_ge_mem ht
            omega)

