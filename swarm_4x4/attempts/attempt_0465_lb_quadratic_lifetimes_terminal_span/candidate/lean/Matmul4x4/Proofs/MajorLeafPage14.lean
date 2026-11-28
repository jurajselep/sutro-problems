import Matmul4x4.Proofs.MajorLeafCensusDefinition

namespace Matmul4x4.Proofs.MajorLeafCensus
open MajorLeafTables MajorLeafCatalogue
set_option maxRecDepth 20000
set_option maxHeartbeats 200000000

private theorem page14_0 : ∀ c d : F, census ⟨14,0,c,d⟩ = true := by decide +kernel
private theorem page14_1 : ∀ c d : F, census ⟨14,1,c,d⟩ = true := by decide +kernel
private theorem page14_2 : ∀ c d : F, census ⟨14,2,c,d⟩ = true := by decide +kernel
private theorem page14_3 : ∀ c d : F, census ⟨14,3,c,d⟩ = true := by decide +kernel
private theorem page14_4 : ∀ c d : F, census ⟨14,4,c,d⟩ = true := by decide +kernel
private theorem page14_5 : ∀ c d : F, census ⟨14,5,c,d⟩ = true := by decide +kernel
private theorem page14_6 : ∀ c d : F, census ⟨14,6,c,d⟩ = true := by decide +kernel
private theorem page14_7 : ∀ c d : F, census ⟨14,7,c,d⟩ = true := by decide +kernel
private theorem page14_8 : ∀ c d : F, census ⟨14,8,c,d⟩ = true := by decide +kernel
private theorem page14_9 : ∀ c d : F, census ⟨14,9,c,d⟩ = true := by decide +kernel
private theorem page14_10 : ∀ c d : F, census ⟨14,10,c,d⟩ = true := by decide +kernel
private theorem page14_11 : ∀ c d : F, census ⟨14,11,c,d⟩ = true := by decide +kernel
private theorem page14_12 : ∀ c d : F, census ⟨14,12,c,d⟩ = true := by decide +kernel
private theorem page14_13 : ∀ c d : F, census ⟨14,13,c,d⟩ = true := by decide +kernel
private theorem page14_14 : ∀ c d : F, census ⟨14,14,c,d⟩ = true := by decide +kernel
private theorem page14_15 : ∀ c d : F, census ⟨14,15,c,d⟩ = true := by decide +kernel
theorem page14 : ∀ b c d : F, census ⟨14,b,c,d⟩ = true := all16 _ page14_0 page14_1 page14_2 page14_3 page14_4 page14_5 page14_6 page14_7 page14_8 page14_9 page14_10 page14_11 page14_12 page14_13 page14_14 page14_15

theorem page15 : ∀ b c d : F, census ⟨15,b,c,d⟩ = true := by
  intro b c d
  have odd : ((15 : F).val % 2 != 0) = true := by decide
  simp [census,odd]
end Matmul4x4.Proofs.MajorLeafCensus
