import Matmul4x4.Proofs.MajorLeafCensusDefinition

namespace Matmul4x4.Proofs.MajorLeafCensus
open MajorLeafTables MajorLeafCatalogue
set_option maxRecDepth 20000
set_option maxHeartbeats 200000000

private theorem page0_0 : ∀ c d : F, census ⟨0,0,c,d⟩ = true := by decide +kernel
private theorem page0_1 : ∀ c d : F, census ⟨0,1,c,d⟩ = true := by decide +kernel
private theorem page0_2 : ∀ c d : F, census ⟨0,2,c,d⟩ = true := by decide +kernel
private theorem page0_3 : ∀ c d : F, census ⟨0,3,c,d⟩ = true := by decide +kernel
private theorem page0_4 : ∀ c d : F, census ⟨0,4,c,d⟩ = true := by decide +kernel
private theorem page0_5 : ∀ c d : F, census ⟨0,5,c,d⟩ = true := by decide +kernel
private theorem page0_6 : ∀ c d : F, census ⟨0,6,c,d⟩ = true := by decide +kernel
private theorem page0_7 : ∀ c d : F, census ⟨0,7,c,d⟩ = true := by decide +kernel
private theorem page0_8 : ∀ c d : F, census ⟨0,8,c,d⟩ = true := by decide +kernel
private theorem page0_9 : ∀ c d : F, census ⟨0,9,c,d⟩ = true := by decide +kernel
private theorem page0_10 : ∀ c d : F, census ⟨0,10,c,d⟩ = true := by decide +kernel
private theorem page0_11 : ∀ c d : F, census ⟨0,11,c,d⟩ = true := by decide +kernel
private theorem page0_12 : ∀ c d : F, census ⟨0,12,c,d⟩ = true := by decide +kernel
private theorem page0_13 : ∀ c d : F, census ⟨0,13,c,d⟩ = true := by decide +kernel
private theorem page0_14 : ∀ c d : F, census ⟨0,14,c,d⟩ = true := by decide +kernel
private theorem page0_15 : ∀ c d : F, census ⟨0,15,c,d⟩ = true := by decide +kernel
theorem page0 : ∀ b c d : F, census ⟨0,b,c,d⟩ = true := all16 _ page0_0 page0_1 page0_2 page0_3 page0_4 page0_5 page0_6 page0_7 page0_8 page0_9 page0_10 page0_11 page0_12 page0_13 page0_14 page0_15

theorem page1 : ∀ b c d : F, census ⟨1,b,c,d⟩ = true := by
  intro b c d
  have odd : ((1 : F).val % 2 != 0) = true := by decide
  simp [census,odd]
end Matmul4x4.Proofs.MajorLeafCensus
