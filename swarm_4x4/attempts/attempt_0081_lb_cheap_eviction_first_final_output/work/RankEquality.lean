import Matmul4x4.Proofs.CutwidthM1

/-- Arithmetic equality branch of the two-panel rank calculation.
The semantic implication from unread permanent slots to q > 0 is separate. -/
theorem twoPanel_equality (a b q : Nat) (ha : a ≤ 4) (hb : b ≤ 4)
    (hbudget : q + 2*a + 2*b ≤ 16) (hcover : 16 ≤ q + a*b) :
    (q = 0 ∧ a = 4 ∧ b = 4) ∨ (q = 16 ∧ a = 0 ∧ b = 0) := by
  have hac : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  have hbc : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
  rcases hac with rfl | rfl | rfl | rfl | rfl <;>
    rcases hbc with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceMul] at hcover hbudget <;> omega

#print axioms twoPanel_equality
