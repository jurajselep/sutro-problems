import Matmul4x4.Proofs.TaggedFailurePairs

open Matmul4x4.Proofs.TaggedFailurePairs
open Matmul4x4.Proofs.MajorLeafCatalogue (Major)

-- On the cut for {1,8,10,12}, the three failure pairs form a triangle
-- on {2,3,4}. A shared split cannot make all three pairs cross.
theorem shared_split_triangle :
    let m : Major := ⟨2, 0, 5, 1⟩
    let q := nearCut m
    q = 27388 ∧ eligibleCap m = 4 ∧
    visible q 14 = 6 ∧ visible q 6 = 6 ∧
    failureMask q 14 6 = 12 ∧ failureMask q 14 2 = 20 ∧
    failureMask q 6 12 = 24 := by decide

theorem shared_split_triangle₂ :
    let m : Major := ⟨12, 8, 8, 0⟩
    let q := nearCut m
    q = 55154 ∧ eligibleCap m = 4 ∧
    visible q 5 = 6 ∧ visible q 3 = 6 ∧ visible q 14 = 6 ∧
    failureMask q 5 2 = 18 ∧ failureMask q 3 10 = 34 ∧
    failureMask q 14 14 = 48 := by decide

theorem shared_split_triangle₃ :
    let m : Major := ⟨0, 7, 2, 0⟩
    let q := nearCut m
    q = 48526 ∧ eligibleCap m = 4 ∧
    visible q 15 = 6 ∧ visible q 1 = 6 ∧ visible q 10 = 6 ∧
    failureMask q 15 4 = 6 ∧ failureMask q 1 12 = 10 ∧
    failureMask q 10 13 = 12 := by decide

theorem triangle_uncolorable : ∀ a b c : Bool,
    ¬ (a ≠ b ∧ a ≠ c ∧ b ≠ c) := by decide

#print axioms shared_split_triangle
#print axioms shared_split_triangle₂
#print axioms shared_split_triangle₃
#print axioms triangle_uncolorable
