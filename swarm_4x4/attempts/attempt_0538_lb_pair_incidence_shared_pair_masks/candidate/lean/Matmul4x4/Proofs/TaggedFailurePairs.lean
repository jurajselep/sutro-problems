import Matmul4x4.Proofs.MajorLeafCensusDefinition
import Matmul4x4.Proofs.MajorLeafWeights

namespace Matmul4x4.Proofs.TaggedFailurePairs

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

def failureMask (cut : Nat) (t k : F) : Nat :=
  (cut &&& seen t) &&& (65535 ^^^ inverseMask k)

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

/-- Neighbours of the first visible character in the graph of exact
two-element failure sets. -/
def rightSide (q : Nat) (t : F) : Nat :=
  let pivot := ((points.find? (fun f => (q &&& seen t).testBit f.val)).getD 0).val
  let bit := 2 ^ pivot
  points.foldl (fun acc k =>
    let misses := failureMask q t k
    if pop misses == 2 && misses.testBit pivot then acc ||| (misses ^^^ bit)
    else acc) 0

def leftSide (q : Nat) (t : F) : Nat :=
  (q &&& seen t) ^^^ rightSide q t

private def crosses (q : Nat) (t k : F) : Bool :=
  (failureMask q t k &&& leftSide q t != 0) &&
    (failureMask q t k &&& rightSide q t != 0)

private def crossMask (left right : Nat) (f g : F) : Nat :=
  if left.testBit f.val && right.testBit g.val then 2 ^ f.val + 2 ^ g.val else 0

private def checkedTag (q : Nat) (t : F) : Bool :=
  let left := leftSide q t
  let right := rightSide q t
  let failures := points.map (failureMask q t)
  visible q t == 6 &&
  pop left == 3 && pop right == 3 &&
  left &&& right == 0 && left ||| right == q &&& seen t &&
  points.all (crosses q t) &&
  (points.filter (fun f => left.testBit f.val)).all (fun f =>
    (points.filter (fun g => right.testBit g.val)).all (fun g =>
      failures.contains (crossMask left right f g)))

private def checkedCut (q : Nat) : Bool :=
  points.all (fun t => visible q t ≤ 4 || checkedTag q t)

set_option maxHeartbeats 200000000 in
private theorem cut₁ : checkedCut 27388 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
private theorem cut₂ : checkedCut 55154 = true := by decide +kernel
set_option maxHeartbeats 200000000 in
private theorem cut₃ : checkedCut 48526 = true := by decide +kernel

private theorem checked_excess (m : Major) (h0 : has m 0 = false) (h4 : size m = 4)
    (t : F) (over : eligibleCap m < visible (nearCut m) t) :
    eligibleCap m = 4 ∧ checkedTag (nearCut m) t = true := by
  have h := checked m h4
  simp only [census, h0, Bool.false_eq_true, ite_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨shape, cap⟩ | bounds
  · rw [cap] at over
    have cutOK : checkedCut (nearCut m) = true := by
      simp only [specialCut, Bool.or_eq_true, beq_iff_eq] at shape
      rcases shape with (h|h)|h <;> rw [h]
      · exact cut₁
      · exact cut₂
      · exact cut₃
    have ht := List.all_eq_true.mp cutOK t (all_points t)
    simp [Nat.not_le_of_gt over] at ht
    exact ⟨cap, ht⟩
  · exact (Nat.not_lt_of_ge (bounds t (all_points t)) over).elim

/-- An excess leaf sees six cut characters. The possible exact two-character
failures are the nine cross pairs of its two tag-dependent triples.
Every functional fails somewhere on each side. -/
theorem excess_cross_pairs (m : Major) (h0 : has m 0 = false) (h4 : size m = 4)
    (t : F) (over : eligibleCap m < visible (nearCut m) t) :
    let q := nearCut m
    let l := leftSide q t
    let r := rightSide q t
    visible q t = eligibleCap m + 2 ∧ pop l = 3 ∧ pop r = 3 ∧
    l &&& r = 0 ∧ l ||| r = q &&& seen t ∧
    (∀ k : F, failureMask q t k &&& l ≠ 0 ∧ failureMask q t k &&& r ≠ 0) ∧
    (∀ f g : F, l.testBit f.val = true → r.testBit g.val = true →
      ∃ k : F, failureMask q t k = 2 ^ f.val + 2 ^ g.val) := by
  obtain ⟨cap, ht⟩ := checked_excess m h0 h4 t over
  simp only [checkedTag, Bool.and_eq_true, beq_iff_eq] at ht
  rcases ht with ⟨⟨⟨⟨⟨⟨vis, left⟩, right⟩, disjoint⟩, union⟩, hits⟩, pairs⟩
  refine ⟨by rw [cap, vis], left, right, disjoint, union, ?_, ?_⟩
  · intro k
    simpa [crosses] using List.all_eq_true.mp hits k (all_points k)
  · intro f g hf hg
    have hp := List.all_eq_true.mp
      (List.all_eq_true.mp pairs f (List.mem_filter.mpr ⟨all_points f, hf⟩))
      g (List.mem_filter.mpr ⟨all_points g, hg⟩)
    rw [List.contains_iff_mem, List.mem_map] at hp
    obtain ⟨k, _, hk⟩ := hp
    exact ⟨k, by simpa [crossMask, hf, hg] using hk⟩

/-- Credit only excess leaves and at most one unit from each tag-dependent pool. -/
def charge (m : Major) (tk : F × F) : Nat :=
  let q := nearCut m
  let (t, k) := tk
  if eligibleCap m < visible q t then
    (failureMask q t k &&& leftSide q t != 0).toNat +
      (failureMask q t k &&& rightSide q t != 0).toNat
  else 0

theorem charge_eq (m : Major) (h0 : has m 0 = false) (h4 : size m = 4)
    (tk : F × F) : charge m tk = if eligibleCap m < visible (nearCut m) tk.1 then 2 else 0 := by
  by_cases over : eligibleCap m < visible (nearCut m) tk.1
  · obtain ⟨_, _, _, _, _, hits, _⟩ := excess_cross_pairs m h0 h4 tk.1 over
    obtain ⟨left, right⟩ := hits tk.2
    have hl : (failureMask (nearCut m) tk.1 tk.2 &&& leftSide (nearCut m) tk.1 != 0) = true :=
      bne_iff_ne.mpr left
    have hr : (failureMask (nearCut m) tk.1 tk.2 &&& rightSide (nearCut m) tk.1 != 0) = true :=
      bne_iff_ne.mpr right
    simp [charge, over, hl, hr]
  · simp [charge, over]

theorem visibility_le (m : Major) (h0 : has m 0 = false) (h4 : size m = 4)
    (tk : F × F) : visible (nearCut m) tk.1 ≤ eligibleCap m + charge m tk := by
  rw [charge_eq m h0 h4 tk]
  by_cases over : eligibleCap m < visible (nearCut m) tk.1
  · obtain ⟨vis, _, _, _, _, _, _⟩ := excess_cross_pairs m h0 h4 tk.1 over
    exact Nat.le_of_eq (by simpa [over] using vis)
  · simpa [over] using Nat.le_of_not_gt over

/-- Connect the finite masks to the inverse pairing of the actual character. -/
theorem failureMask_spec (q : Nat) (t k f : F) :
    (failureMask q t k).testBit f.val = (q.testBit f.val && failed t k f) := by
  have ones : ∀ f : F, (65535 : Nat).testBit f.val = true := by decide
  simp [failureMask, Nat.testBit_and, Nat.testBit_xor, ones, inverseMask_spec,
    seen_spec, failed, Bool.and_assoc]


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
      sumList (charge m) leaves := by
  exact sum_visibility (nearCut m) (eligibleCap m) pairCap leaves pairs
    (charge m) rank (fun tu _ => visibility_le m h0 h4 tu) pair

end Matmul4x4.Proofs.TaggedFailurePairs
