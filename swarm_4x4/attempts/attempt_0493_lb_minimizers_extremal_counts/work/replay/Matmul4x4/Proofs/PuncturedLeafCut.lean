import Matmul4x4.Proofs.MajorLeafCensusDefinition
import Matmul4x4.Proofs.MajorLeafWeights

namespace Matmul4x4.Proofs.PuncturedLeafCut

open MajorLeafTables MajorLeafCatalogue MajorLeafWeights MajorLeafCensus
open InversePairingCharacter CharacterRows Pigeonhole

abbrev F := Fin 16

/-- Success bits for the sixteen functionals of the inverse character. -/
def inverseMask (k : F) : Nat :=
  (#[0, 18806, 21480, 6814, 11736, 25774, 32304, 14150,
    38204, 56394, 50900, 36770, 47332, 61842, 60172, 41594] : Array Nat)[k.val]?.getD 0

theorem inverseMask_spec : ∀ k f : F,
    (inverseMask k).testBit f.val = charBit k (inverseCode f) := by decide

def outside (m : Major) : Nat :=
  word (fun i => i != 0 && !has m (Fin.ofNat 16 i)) 0 16

def nearCut (m : Major) : Nat := weighted (tags m) &&& outside m

def puncture (cut : Nat) (pivot : F) : Nat := cut &&& (65535 ^^^ (1 <<< pivot.val))

def visible (cut : Nat) (t : F) : Nat := pop (cut &&& seen t)

def eligibleCap (m : Major) (cut : Nat) : Nat :=
  points.foldl (fun cap t =>
    if (tags m).testBit t.val then max cap (visible cut t) else cap) 0

def failureMask (t k : F) : Nat := seen t &&& (65535 ^^^ inverseMask k)

/-- A leaf invisible at the deleted character can spend one unit if any
non-major character outside the original cut witnesses a failed pairing. -/
def offCutCharge (m : Major) (pivot t k : F) : Nat :=
  (!((seen t).testBit pivot.val) &&
    ((outside m &&& (65535 ^^^ nearCut m)) &&& failureMask t k != 0)).toNat

private def census (m : Major) : Bool :=
  if has m 0 then true else
  let cut := nearCut m
  points.all fun pivot =>
    if cut.testBit pivot.val then
      let q := puncture cut pivot
      let cap := eligibleCap m q
      points.all fun t =>
        if visible q t ≤ cap then true else
        points.all fun k => visible q t ≤ cap + pop (q &&& failureMask t k) +
          offCutCharge m pivot t k
    else true

private def page (a : F) : Bool :=
  (points.filter (fun b => pop4 a.val + pop4 b.val ≤ 4)).all fun b =>
    (points.filter (fun c => pop4 a.val + pop4 b.val + pop4 c.val ≤ 4)).all fun c =>
      (points.filter (fun d => pop4 a.val + pop4 b.val + pop4 c.val + pop4 d.val = 4)).all
        fun d => census ⟨a,b,c,d⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 200000000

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

set_option maxHeartbeats 2000000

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

/-- Unit charges on the punctured cut suffice with one conditional off-cut
charge. There is no charge at the omitted character. -/
theorem visibility_le (m : Major) (h0 : has m 0 = false) (h4 : size m = 4)
    (pivot t k : F) (hp : (nearCut m).testBit pivot.val = true) :
    let q := puncture (nearCut m) pivot
    visible q t ≤ eligibleCap m q + pop (q &&& failureMask t k) +
      offCutCharge m pivot t k := by
  have h := checked m h4
  simp only [census, h0, Bool.false_eq_true, ite_false, List.all_eq_true] at h
  have atPivot := h pivot (all_points pivot)
  simp only [hp, ite_true, List.all_eq_true] at atPivot
  have atTag := atPivot t (all_points t)
  dsimp only
  by_cases bound : visible (puncture (nearCut m) pivot) t ≤
      eligibleCap m (puncture (nearCut m) pivot)
  · omega
  · simp only [bound, ite_false, List.all_eq_true, decide_eq_true_eq] at atTag
    exact atTag k (all_points k)

/-- The eligible cap alone misses a leaf invisible at the deleted character. -/
theorem unit_charge_counterexample :
    let m : Major := ⟨14,4,0,0⟩
    let q := puncture (nearCut m) 4
    visible q 8 = 6 ∧ eligibleCap m q = 5 ∧
      pop (q &&& failureMask 8 6) = 0 ∧ offCutCharge m 4 8 6 = 1 := by decide

end Matmul4x4.Proofs.PuncturedLeafCut
