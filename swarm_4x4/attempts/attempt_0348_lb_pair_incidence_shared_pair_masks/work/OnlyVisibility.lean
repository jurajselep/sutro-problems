import Matmul4x4.Proofs.MajorLeafCensusDefinition
import Matmul4x4.Proofs.MajorLeafWeights

namespace Matmul4x4.Proofs.ExactlyTwoFailureCut

open MajorLeafTables MajorLeafCatalogue MajorLeafWeights MajorLeafCensus
open InversePairingCharacter CharacterRows

abbrev F := Fin 16

set_option maxRecDepth 20000
set_option maxHeartbeats 200000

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

section
variable (excess : ∀ (m : Major), has m 0 = false → size m = 4 → (t : F) →
    eligibleCap m < visible (nearCut m) t →
    visible (nearCut m) t = eligibleCap m + 2 ∧
      ∀ k : F, 2 ≤ cutFailures (nearCut m) t k)
include excess
/-- Two units suffice even when a leaf has more than two cut failures. -/
theorem visibility_le (m : Major) (h0 : has m 0 = false) (h4 : size m = 4) (t k : F) :
    visible (nearCut m) t ≤ eligibleCap m + min 2 (cutFailures (nearCut m) t k) := by
  by_cases over : eligibleCap m < visible (nearCut m) t
  · obtain ⟨eq, misses⟩ := excess m h0 h4 t over
    exact Nat.le_of_eq (eq.trans (congrArg (fun n => eligibleCap m + n)
      (Nat.min_eq_left (misses k)).symm))
  · exact Nat.le_trans (Nat.le_of_not_gt over) (Nat.le_add_right _ _)


end
end Matmul4x4.Proofs.ExactlyTwoFailureCut
