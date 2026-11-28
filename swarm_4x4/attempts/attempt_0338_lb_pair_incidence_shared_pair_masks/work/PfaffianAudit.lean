import Matmul4x4.LowerBound

namespace Matmul4x4.Proofs.PrincipalPfaffianProbe

/-- A path-pencil example where the generic 4-vertex Pfaffians are x² and xy.
At x=0 both forms have rank two for y≠0. Away from x=0 the first has full
rank. Evaluating the coefficients over GF(2) distinguishes x² from xy. -/
theorem path_example_values :
    let graph := fun x y =>
      matchingTerms [⟨3, x⟩, ⟨6, y⟩, ⟨12, x⟩]
    let target := fun x y =>
      matchingTerms [⟨3, x⟩, ⟨6, y⟩, ⟨12, y⟩]
    (coefficient (graph 1 0) 15 2, coefficient (target 1 0) 15 2,
     coefficient (graph 1 1) 15 2, coefficient (target 1 1) 15 2) = (1, 0, 1, 1) := by decide

#print axioms archived_order32_has_zero
#print axioms target_block_nonzero
#print axioms path_example_values
#print axioms Matmul4x4.LowerBound.matmul_4x4_lower_bound

end Matmul4x4.Proofs.PrincipalPfaffianProbe
