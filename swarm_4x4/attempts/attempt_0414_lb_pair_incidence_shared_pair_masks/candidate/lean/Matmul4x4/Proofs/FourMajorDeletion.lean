import Matmul4x4.Proofs.MajorLeafCensusDefinition
import Matmul4x4.Proofs.MajorLeafWeights

namespace Matmul4x4.Proofs.FourMajorDeletion

open MajorLeafTables MajorLeafCatalogue MajorLeafWeights MajorLeafCensus
open InversePairingCharacter CharacterRows

abbrev F := Fin 16

set_option maxRecDepth 20000
set_option maxHeartbeats 200000000

/-- The successful inverse pairings of each of the sixteen functionals. -/
def inverseMask (k : F) : Nat :=
  (#[0, 18806, 21480, 6814, 11736, 25774, 32304, 14150, 38204, 56394, 50900, 36770, 47332, 61842, 60172, 41594] : Array Nat)[k.val]?.getD 0

theorem inverseMask_spec : ∀ k f : F,
    (inverseMask k).testBit f.val = charBit k (inverseCode f) := by decide

def nearCut (m : Major) : Nat :=
  let cut := weighted (tags m)
  word (fun i => cut.testBit i && !has m (Fin.ofNat 16 i)) 0 16

def visible (cut : Nat) (t : F) : Nat := pop (cut &&& seen t)

def eligibleCap (m : Major) : Nat :=
  let cut := nearCut m
  let eligible := tags m
  points.foldl (fun cap t =>
    if eligible.testBit t.val then max cap (visible cut t) else cap) 0

def cutFailures (cut : Nat) (t k : F) : Nat :=
  pop ((cut &&& seen t) &&& (65535 ^^^ inverseMask k))

private def specialCut (q : Nat) : Bool :=
  q == 27388 || q == 55154 || q == 48526

private def census (m : Major) : Bool :=
  if has m 0 then true else
  let q := nearCut m
  let cap := eligibleCap m
  (specialCut q && cap == 4) || points.all (fun t => visible q t ≤ cap)

-- The nibble filters enumerate the masks of weight four.
private def page (a : F) : Bool :=
  (points.filter (fun b => pop4 a.val + pop4 b.val ≤ 4)).all fun b =>
    (points.filter (fun c => pop4 a.val + pop4 b.val + pop4 c.val ≤ 4)).all fun c =>
      (points.filter (fun d => pop4 a.val + pop4 b.val + pop4 c.val + pop4 d.val = 4)).all
        fun d => census ⟨a,b,c,d⟩

private theorem page0 : page 0 = true := by decide +kernel
private theorem page1 : page 1 = true := by decide +kernel
private theorem page2 : page 2 = true := by decide +kernel
private theorem page3 : page 3 = true := by decide +kernel
private theorem page4 : page 4 = true := by decide +kernel
private theorem page5 : page 5 = true := by decide +kernel
private theorem page6 : page 6 = true := by decide +kernel
private theorem page7 : page 7 = true := by decide +kernel
private theorem page8 : page 8 = true := by decide +kernel
private theorem page9 : page 9 = true := by decide +kernel
private theorem page10 : page 10 = true := by decide +kernel
private theorem page11 : page 11 = true := by decide +kernel
private theorem page12 : page 12 = true := by decide +kernel
private theorem page13 : page 13 = true := by decide +kernel
private theorem page14 : page 14 = true := by decide +kernel
private theorem page15 : page 15 = true := by decide +kernel

set_option maxHeartbeats 1000000

private theorem checked (m : Major) (h : size m = 4) : census m = true := by
  obtain ⟨a,b,c,d⟩ := m
  change pop4 a.val + pop4 b.val + pop4 c.val + pop4 d.val = 4 at h
  have ha := all16 (fun a => page a = true)
    page0 page1 page2 page3 page4 page5 page6 page7
    page8 page9 page10 page11 page12 page13 page14 page15 a
  exact List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp ha b
      (List.mem_filter.mpr ⟨all_points b, decide_eq_true (by omega)⟩)) c
      (List.mem_filter.mpr ⟨all_points c, decide_eq_true (by omega)⟩)) d
    (List.mem_filter.mpr ⟨all_points d, decide_eq_true h⟩)


open Pigeonhole

/-- A cut character can be excluded from the common failure charge. -/
def retainedFailure (q : Nat) (drop t k f : F) : Nat :=
  (q.testBit f.val && (f != drop) && failed t k f).toNat

private theorem failure_sum (q : Nat) (t k : F) :
    cutFailures q t k = sumList (fun f : F => (q.testBit f.val && failed t k f).toNat) points := by
  rw [cutFailures, pop_spec]
  apply congrArg (fun g : F → Nat => sumList g points)
  funext f
  have ones : ∀ f : F, (65535 : Nat).testBit f.val = true := by decide
  simp [Nat.testBit_and, Nat.testBit_xor, ones, inverseMask_spec, seen_spec, failed, Bool.and_assoc]

private theorem dropped_at_most_one (drop : F) :
    sumList (fun f : F => (f == drop).toNat) points = 1 := by decide +revert

private theorem loss_bound (q : Nat) (drop t k : F) :
    cutFailures q t k ≤ 1 + sumList (retainedFailure q drop t k) points := by
  rw [failure_sum, ← dropped_at_most_one drop, ← sumList_add]
  apply sumList_le
  intro f _
  by_cases h : f = drop
  · subst f
    cases hq : q.testBit drop.val <;> cases hf : failed t k drop <;>
      simp [retainedFailure, hq, hf]
  · have neq : (f == drop) = false := Bool.eq_false_iff.mpr (fun b => h (beq_iff_eq.mp b))
    simp [retainedFailure, bne, neq]

private def excessFloor (q : Nat) : Prop := ∀ t : F, 4 < visible q t →
  visible q t = 6 ∧ ∀ k : F, 2 ≤ cutFailures q t k

private theorem special_floor (q : Nat) (h : specialCut q = true) : excessFloor q := by
  simp only [specialCut, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl|rfl)|rfl <;> unfold excessFloor <;> decide +kernel

/-- The same deleted character works for every leaf and every functional.
Each excess leaf contributes two extra visibility units and has a retained failure. -/
theorem visibility_le (m : Major) (h0 : has m 0 = false) (h4 : size m = 4) (drop t k : F) :
    visible (nearCut m) t ≤ eligibleCap m +
      2 * sumList (retainedFailure (nearCut m) drop t k) points := by
  have h := checked m h4
  simp only [census, h0, Bool.false_eq_true, ite_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨shape, cap⟩ | bounds
  · rw [cap]
    by_cases over : 4 < visible (nearCut m) t
    · obtain ⟨eq, misses⟩ := special_floor _ shape t over
      have atLeast := misses k
      have loss := loss_bound (nearCut m) drop t k
      omega
    · omega
  · have within := bounds t (all_points t)
    omega

private theorem sum_visibility (cut leafCap pairCap : Nat) (demand : F → Nat)
    (leaves pairs : List (F × F)) (charge : F × F → Nat)
    (rank : ∀ f : F, cut.testBit f.val = true →
      demand f ≤ sumList (fun leaf => leafAt f leaf.1) leaves + sumList (pairAt f) pairs)
    (leaf : ∀ tu ∈ leaves, visible cut tu.1 ≤ leafCap + charge tu)
    (pair : ∀ tu ∈ pairs, pop (cut &&& (seen tu.1 ||| seen tu.2)) ≤ pairCap) :
    sumList (fun f : F => (cut.testBit f.val).toNat * demand f) points ≤ leafCap * leaves.length + pairCap * pairs.length +
      sumList charge leaves := by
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
  have total := sumList_le (fun f => indicator f * demand f)
      (fun f => sumList (fun tu => indicator f * leafAt f tu.1) leaves +
        sumList (fun tu => indicator f * pairAt f tu) pairs) points (by
    intro f _
    rw [scale, scale]
    cases b : cut.testBit f.val
    · simp [indicator, b]
    · simpa [indicator, b] using rank f b)
  rw [swap leaves pairs] at total
  simp only [leafWeight, pairWeight] at total
  have leavesBound := sumList_le (fun tu => visible cut tu.1)
    (fun tu => leafCap + charge tu) leaves
    leaf
  have pairsBound := sumList_le (fun tu : F × F => pop (cut &&& (seen tu.1 ||| seen tu.2)))
    (fun _ => pairCap) pairs pair
  rw [sumList_add, sumList_const] at leavesBound
  rw [sumList_const] at pairsBound
  exact Nat.le_trans (Nat.le_trans total (Nat.add_le_add leavesBound pairsBound))
    (Nat.le_of_eq (Nat.add_right_comm _ _ _))


/-- Rank demand on the full exactly-two cut, with the failure budget charged
only on retained characters. The capacities may come from separate graph bounds. -/
theorem weighted_capacity (m : Major) (h0 : has m 0 = false) (h4 : size m = 4)
    (drop : F) (leaves pairs : List (F × F)) (pairCap : Nat) (demand capacity : F → Nat)
    (rank : ∀ f : F, (nearCut m).testBit f.val = true →
      demand f ≤ sumList (fun leaf => leafAt f leaf.1) leaves + sumList (pairAt f) pairs)
    (pair : ∀ tu ∈ pairs, pop (nearCut m &&& (seen tu.1 ||| seen tu.2)) ≤ pairCap)
    (budget : ∀ f : F, sumList (fun tu => retainedFailure (nearCut m) drop tu.1 tu.2 f) leaves
      ≤ capacity f) :
    sumList (fun f : F => ((nearCut m).testBit f.val).toNat * demand f) points ≤
      eligibleCap m * leaves.length + pairCap * pairs.length +
      2 * sumList (fun f : F => if (nearCut m).testBit f.val && (f != drop)
        then capacity f else 0) points := by
  let g := fun (tu : F × F) f => retainedFailure (nearCut m) drop tu.1 tu.2 f
  have commute (xs : List (F × F)) :
      sumList (fun tu => 2 * sumList (g tu) points) xs =
        2 * sumList (fun f => sumList (fun tu => g tu f) xs) points := by
    induction xs with
    | nil => simp [sumList_const]
    | cons x xs ih => simp only [sumList_cons, ih, sumList_add, Nat.mul_add]
  have total := sum_visibility (nearCut m) (eligibleCap m) pairCap demand leaves pairs
    (fun tu => 2 * sumList (g tu) points) rank
    (fun tu _ => visibility_le m h0 h4 drop tu.1 tu.2) pair
  rw [commute] at total
  have bound := sumList_le (fun f => sumList (fun tu => g tu f) leaves)
      (fun f : F => if (nearCut m).testBit f.val && (f != drop) then capacity f else 0)
      points (by
    intro f _
    cases h : (nearCut m).testBit f.val && (f != drop)
    · simp [g, retainedFailure, h, sumList_const]
    · simpa [h] using budget f)
  omega

/-- These three exact two-failure sets prevent a common two-way split. -/
theorem triangle_counterexample :
    let m : Major := ⟨2,0,5,1⟩
    has m 0 = false ∧ size m = 4 ∧ eligibleCap m = 4 ∧
    visible (nearCut m) 6 = 6 ∧ visible (nearCut m) 14 = 6 ∧
    ((nearCut m &&& seen 6) &&& (65535 ^^^ inverseMask 6)) = 12 ∧
    ((nearCut m &&& seen 14) &&& (65535 ^^^ inverseMask 2)) = 20 ∧
    ((nearCut m &&& seen 6) &&& (65535 ^^^ inverseMask 12)) = 24 := by decide

end Matmul4x4.Proofs.FourMajorDeletion
