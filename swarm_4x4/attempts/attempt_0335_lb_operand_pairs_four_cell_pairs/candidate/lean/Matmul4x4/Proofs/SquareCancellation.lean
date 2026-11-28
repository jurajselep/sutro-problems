import Matmul4x4.Proofs.Algebra

namespace Matmul4x4.Proofs.SquareCancellation

open Matmul4x4.Spec Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.Pigeonhole

private theorem list1_beq (a b : Nat) : ([a] == [b]) = (a == b) := by
  simp [BEq.beq, List.beq]

private theorem list2_beq (a b c d : Nat) : ([a, b] == [c, d]) = (a == c && b == d) := by
  simp [BEq.beq, List.beq]

private theorem square_key (x u v : Nat) :
    (monomMul [u] [v] == [x, x]) = (u == x && v == x) := by
  rw [monomMul_singletons]
  split
  · exact list2_beq u v x x
  · rw [list2_beq, Bool.and_comm]

private theorem inner_square (x u : Nat) (c : Int) (q : Poly)
    (hq : ∀ mc ∈ q, mc.1.length = 1) :
    q.foldr (fun mc b => bxor (monomMul [u] mc.1 == [x, x] &&
      (intOdd c && intOdd mc.2)) b) false =
    ((u == x && intOdd c) && coeffMod2 [x] q) := by
  induction q with
  | nil => simp [coeffMod2_nil]
  | cons mc rest ih =>
    rcases mc with ⟨m, d⟩
    have hl : m.length = 1 := hq (m, d) (List.Mem.head _)
    obtain ⟨v, rfl⟩ : ∃ v, m = [v] := by
      cases m with
      | nil => simp at hl
      | cons v tail => cases tail with
        | nil => exact ⟨v, rfl⟩
        | cons w rest => simp at hl
    simp only [List.foldr_cons, coeffMod2_cons, list1_beq, square_key,
      ih (fun z hz => hq z (List.Mem.tail _ hz))]
    cases (u == x) <;> cases (v == x) <;> cases (intOdd c) <;>
      cases (intOdd d) <;> cases (coeffMod2 [x] rest) <;> rfl

private theorem outer_square (x : Nat) (p q acc : Poly)
    (hp : ∀ mc ∈ p, mc.1.length = 1) (hq : ∀ mc ∈ q, mc.1.length = 1) :
    coeffMod2 [x, x] (p.foldl (fun acc mc =>
      q.foldl (fun acc' mc' => polyInsert (monomMul mc.1 mc'.1) (mc.2 * mc'.2) acc') acc)
      acc) =
    bxor (coeffMod2 [x, x] acc) (coeffMod2 [x] p && coeffMod2 [x] q) := by
  induction p generalizing acc with
  | nil => simp [coeffMod2_nil, bxor_false]
  | cons mc rest ih =>
    rcases mc with ⟨m, c⟩
    have hl : m.length = 1 := hp (m, c) (List.Mem.head _)
    obtain ⟨u, rfl⟩ : ∃ u, m = [u] := by
      cases m with
      | nil => simp at hl
      | cons u tail => cases tail with
        | nil => exact ⟨u, rfl⟩
        | cons v rest => simp at hl
    simp only [List.foldl_cons, coeffMod2_cons, list1_beq]
    rw [ih _ (fun z hz => hp z (List.Mem.tail _ hz)), inner_mul_foldl, inner_square x u c q hq]
    cases (coeffMod2 [x, x] acc) <;> cases (u == x && intOdd c) <;>
      cases (coeffMod2 [x] rest) <;> cases (coeffMod2 [x] q) <;> rfl

/-- The repeated-variable coefficient of a checked product is the pointwise
intersection of its two operand parities. -/
theorem checked_mul_square (p q r : Poly) (x : Nat)
    (hp : ValidDeg p) (hq : ValidDeg q) (hmul : polyMulChecked p q = some r) :
    coeffMod2 [x, x] r = (coeffMod2 [x] p && coeffMod2 [x] q) := by
  cases p with
  | nil => simp [polyMulChecked] at hmul; subst r; simp
  | cons a p =>
    cases q with
    | nil => simp [polyMulChecked] at hmul; subst r; simp
    | cons b q =>
      simp only [polyMulChecked, List.isEmpty_cons, Bool.or_self, Bool.false_eq_true,
        ite_false] at hmul
      split at hmul
      · contradiction
      · rename_i hsum
        have hpmin : 1 ≤ maxDeg (a :: p) :=
          Nat.le_trans (hp a (List.Mem.head _)).1 (maxDeg_ge_mem (List.Mem.head _))
        have hqmin : 1 ≤ maxDeg (b :: q) :=
          Nat.le_trans (hq b (List.Mem.head _)).1 (maxDeg_ge_mem (List.Mem.head _))
        have hp1 : ∀ mc ∈ a :: p, mc.1.length = 1 := by
          intro mc hm
          have := (hp mc hm).1
          have := maxDeg_ge_mem hm
          omega
        have hq1 : ∀ mc ∈ b :: q, mc.1.length = 1 := by
          intro mc hm
          have := (hq mc hm).1
          have := maxDeg_ge_mem hm
          omega
        injection hmul with hr
        rw [← hr]
        simpa [coeffMod2_nil, false_bxor] using outer_square x (a :: p) (b :: q) [] hp1 hq1

/-- The only nonzero binary quadratic product with zero exterior part is
the square of its common operand direction. -/
theorem square_only_operands {p q r : Poly} (hp : ValidDeg p) (hq : ValidDeg q)
    (hmul : polyMulChecked p q = some r) (hw : qOfPoly r = qZero)
    {x : Fin 32} (hx : coeffMod2 [x.val, x.val] r = true) :
    lOfPoly p = lOfPoly q ∧ ∀ y : Fin 32, coeffMod2 [y.val, y.val] r = lOfPoly p y := by
  have hwedge := (polyMulChecked_props hp hq hmul).2.2.1
  rw [hw] at hwedge
  rw [checked_mul_square p q r x.val hp hq hmul] at hx
  have ⟨hpx, hqx⟩ := Bool.and_eq_true_iff.mp hx
  have heq : lOfPoly p = lOfPoly q := by
    funext y
    have hy := congrFun (congrFun hwedge x) y
    change false = bxor (lOfPoly p x && lOfPoly q y) (lOfPoly p y && lOfPoly q x) at hy
    change lOfPoly p x = true at hpx
    change lOfPoly q x = true at hqx
    rw [hpx, hqx] at hy
    cases hpy : lOfPoly p y <;> cases hqy : lOfPoly q y <;>
      simp [hpy, hqy, bxor] at hy ⊢
  refine ⟨heq, ?_⟩
  intro y
  rw [checked_mul_square p q r y.val hp hq hmul]
  change (lOfPoly p y && lOfPoly q y) = lOfPoly p y
  rw [← heq, Bool.and_self]

#print axioms checked_mul_square
#print axioms square_only_operands

end Matmul4x4.Proofs.SquareCancellation
