
theorem cutFailures_spec (q : Nat) (t k : F) :
    cutFailures q t k = Pigeonhole.sumList
      (fun f : F => (q.testBit f.val && failed t k f).toNat) points := by
  rw [cutFailures, pop_spec]
  apply congrArg (fun g : F → Nat => Pigeonhole.sumList g points)
  funext f
  have ones : ∀ f : F, (65535 : Nat).testBit f.val = true := by decide
  simp [Nat.testBit_and, Nat.testBit_xor, ones, inverseMask_spec, seen_spec, failed, Bool.and_assoc]

open Pigeonhole

/-- Weighted rank demand for degree-one stars with fixed inverse functionals
and degree-two stars with arbitrary pairs of tags. -/
theorem weighted_budget (m : Major) (h0 : has m 0 = false) (h4 : size m = 4)
    (leaves pairs : List (F × F)) (pairCap : Nat)
    (rank : ∀ f : F, (nearCut m).testBit f.val = true →
      32 ≤ sumList (fun leaf => leafAt f leaf.1) leaves + sumList (pairAt f) pairs)
    (pair : ∀ tu ∈ pairs, pop (nearCut m &&& (seen tu.1 ||| seen tu.2)) ≤ pairCap) :
    32 * pop (nearCut m) ≤ eligibleCap m * leaves.length + pairCap * pairs.length +
      sumList (fun leaf => min 2 (cutFailures (nearCut m) leaf.1 leaf.2)) leaves := by
  let cut := nearCut m
  let indicator := fun f : F => (cut.testBit f.val).toNat
  have swap (xs ys : List (F × F)) (weight₁ weight₂ : F → (F × F) → Nat) :
      sumList (fun f => sumList (weight₁ f) xs + sumList (weight₂ f) ys) points =
        sumList (fun x => sumList (fun f => weight₁ f x) points) xs +
        sumList (fun y => sumList (fun f => weight₂ f y) points) ys := by
    have commute (zs : List (F × F)) (weight : F → (F × F) → Nat) :
        sumList (fun f => sumList (weight f) zs) points =
          sumList (fun z => sumList (fun f => weight f z) points) zs := by
      induction zs with
      | nil => simp [sumList_const]
      | cons z zs ih => simp only [sumList_cons, sumList_add, ih]
    rw [sumList_add, commute xs, commute ys]
  have scale (k : Nat) {α : Type} (zs : List α) (g : α → Nat) :
      sumList (fun z => k * g z) zs = k * sumList g zs := by
    induction zs with
    | nil => simp
    | cons z zs ih => simp [ih, Nat.mul_add]
  have andCount (a b : Bool) : (a && b).toNat = a.toNat * b.toNat := by
    cases a <;> cases b <;> decide
  have leafWeight (tu : F × F) :
      sumList (fun f => indicator f * leafAt f tu.1) points = visible cut tu.1 := by
    simp only [visible, pop_spec, Nat.testBit_and, andCount, seen_spec, indicator, leafAt]
  have pairWeight (tu : F × F) :
      sumList (fun f => indicator f * pairAt f tu) points =
        pop (cut &&& (seen tu.1 ||| seen tu.2)) := by
    simp only [pop_spec, Nat.testBit_and, Nat.testBit_or, andCount, seen_spec, indicator, pairAt]
  have demand := sumList_le (fun f => 32 * indicator f)
      (fun f => sumList (fun tu => indicator f * leafAt f tu.1) leaves +
        sumList (fun tu => indicator f * pairAt f tu) pairs) points (by
    intro f _
    rw [scale, scale]
    cases b : cut.testBit f.val
    · simp [indicator, b]
    · simpa [indicator, b] using rank f b)
  rw [scale, show sumList indicator points = pop cut from (pop_spec _).symm,
    swap leaves pairs] at demand
  simp only [leafWeight, pairWeight] at demand
  have leavesBound := sumList_le (fun tu => visible cut tu.1)
    (fun tu => eligibleCap m + min 2 (cutFailures cut tu.1 tu.2)) leaves
    (fun tu _ => visibility_le m h0 h4 tu.1 tu.2)
  have pairsBound := sumList_le (fun tu : F × F => pop (cut &&& (seen tu.1 ||| seen tu.2)))
    (fun _ => pairCap) pairs pair
  rw [sumList_add, sumList_const] at leavesBound
  rw [sumList_const] at pairsBound
  omega

/-- One cut failure charge per leaf cannot account for this excess. -/
theorem one_charge_counterexample :
    let m : Major := ⟨2,0,5,1⟩
    has m 0 = false ∧ size m = 4 ∧
      visible (nearCut m) 1 = 6 ∧ eligibleCap m = 4 ∧
      cutFailures (nearCut m) 1 8 = 4 := by decide
