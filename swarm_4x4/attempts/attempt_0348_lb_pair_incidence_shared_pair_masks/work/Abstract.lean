import Matmul4x4.Proofs.MajorLeafCensusDefinition
import Matmul4x4.Proofs.MajorLeafWeights

namespace Matmul4x4.Proofs.ExactlyTwoFailureCut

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

private def tracksExcess (q : Nat) : Prop := ∀ t : F, 4 < visible q t →
  visible q t = 6 ∧ ∀ k : F, 2 ≤ cutFailures q t k

private theorem special_excess (q : Nat) (h : specialCut q = true) : tracksExcess q := by
  simp only [specialCut, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl|rfl)|rfl <;> unfold tracksExcess <;> decide +kernel

/-- A leaf exceeding the eligible cap has exactly two extra visible
characters and every inverse functional fails on at least two cut characters. -/
theorem excess (m : Major) (h0 : has m 0 = false) (h4 : size m = 4) (t : F)
    (over : eligibleCap m < visible (nearCut m) t) :
    visible (nearCut m) t = eligibleCap m + 2 ∧
      ∀ k : F, 2 ≤ cutFailures (nearCut m) t k := by
  have h := checked m h4
  simp only [census, h0, Bool.false_eq_true, ite_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨shape, cap⟩ | bounds
  · rw [cap] at over ⊢
    exact special_excess _ shape t over
  · exact (Nat.not_lt_of_ge (bounds t (all_points t)) over).elim

/-- Two units suffice even when a leaf has more than two cut failures. -/
theorem visibility_le (m : Major) (h0 : has m 0 = false) (h4 : size m = 4) (t k : F) :
    visible (nearCut m) t ≤ eligibleCap m + min 2 (cutFailures (nearCut m) t k) := by
  by_cases over : eligibleCap m < visible (nearCut m) t
  · obtain ⟨eq, misses⟩ := excess m h0 h4 t over
    exact Nat.le_of_eq (eq.trans (congrArg (fun n => eligibleCap m + n)
      (Nat.min_eq_left (misses k)).symm))
  · exact Nat.le_trans (Nat.le_of_not_gt over) (Nat.le_add_right _ _)


theorem cutFailures_spec (q : Nat) (t k : F) :
    cutFailures q t k = Pigeonhole.sumList
      (fun f : F => (q.testBit f.val && failed t k f).toNat) points := by
  rw [cutFailures, pop_spec]
  apply congrArg (fun g : F → Nat => Pigeonhole.sumList g points)
  funext f
  have ones : ∀ f : F, (65535 : Nat).testBit f.val = true := by decide
  simp [Nat.testBit_and, Nat.testBit_xor, ones, inverseMask_spec, seen_spec, failed, Bool.and_assoc]

open Pigeonhole

private theorem sum_visibility (cut leafCap pairCap : Nat)
    (leaves pairs : List (F × F)) (charge : F × F → Nat)
    (rank : ∀ f : F, cut.testBit f.val = true →
      32 ≤ sumList (fun leaf => leafAt f leaf.1) leaves + sumList (pairAt f) pairs)
    (leaf : ∀ tu ∈ leaves, visible cut tu.1 ≤ leafCap + charge tu)
    (pair : ∀ tu ∈ pairs, pop (cut &&& (seen tu.1 ||| seen tu.2)) ≤ pairCap) :
    32 * pop cut ≤ leafCap * leaves.length + pairCap * pairs.length +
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
    (fun tu => leafCap + charge tu) leaves
    leaf
  have pairsBound := sumList_le (fun tu : F × F => pop (cut &&& (seen tu.1 ||| seen tu.2)))
    (fun _ => pairCap) pairs pair
  rw [sumList_add, sumList_const] at leavesBound
  rw [sumList_const] at pairsBound
  exact Nat.le_trans (Nat.le_trans demand (Nat.add_le_add leavesBound pairsBound))
    (Nat.le_of_eq (Nat.add_right_comm _ _ _))

/-- Weighted rank demand for degree-one stars with fixed inverse functionals
and degree-two stars with arbitrary pairs of tags. -/
theorem weighted_budget (m : Major) (h0 : has m 0 = false) (h4 : size m = 4)
    (leaves pairs : List (F × F)) (pairCap : Nat)
    (rank : ∀ f : F, (nearCut m).testBit f.val = true →
      32 ≤ sumList (fun leaf => leafAt f leaf.1) leaves + sumList (pairAt f) pairs)
    (pair : ∀ tu ∈ pairs, pop (nearCut m &&& (seen tu.1 ||| seen tu.2)) ≤ pairCap) :
    32 * pop (nearCut m) ≤ eligibleCap m * leaves.length + pairCap * pairs.length +
      sumList (fun leaf => min 2 (cutFailures (nearCut m) leaf.1 leaf.2)) leaves := by
  exact sum_visibility (nearCut m) (eligibleCap m) pairCap leaves pairs
    (fun tu => min 2 (cutFailures (nearCut m) tu.1 tu.2))
    rank (fun tu _ => visibility_le m h0 h4 tu.1 tu.2) pair

/-- One cut failure charge per leaf cannot account for this excess. -/
theorem one_charge_counterexample :
    let m : Major := ⟨2,0,5,1⟩
    has m 0 = false ∧ size m = 4 ∧
      visible (nearCut m) 1 = 6 ∧ eligibleCap m = 4 ∧
      cutFailures (nearCut m) 1 8 = 4 := by decide

end Matmul4x4.Proofs.ExactlyTwoFailureCut
