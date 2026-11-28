import Matmul4x4.Proofs.MajorLeafCensusDefinition

namespace Matmul4x4.Proofs.MajorLeafCensus
open MajorLeafTables MajorLeafCatalogue
set_option maxRecDepth 20000
set_option maxHeartbeats 200000000

private theorem page8_0 : ∀ c d : F, census ⟨8,0,c,d⟩ = true := by decide +kernel
private theorem page8_1 : ∀ c d : F, census ⟨8,1,c,d⟩ = true := by decide +kernel
private theorem page8_2 : ∀ c d : F, census ⟨8,2,c,d⟩ = true := by decide +kernel
private theorem page8_3 : ∀ c d : F, census ⟨8,3,c,d⟩ = true := by decide +kernel
private theorem page8_4 : ∀ c d : F, census ⟨8,4,c,d⟩ = true := by decide +kernel
private theorem page8_5 : ∀ c d : F, census ⟨8,5,c,d⟩ = true := by decide +kernel
private theorem page8_6 : ∀ c d : F, census ⟨8,6,c,d⟩ = true := by decide +kernel
private theorem page8_7 : ∀ c d : F, census ⟨8,7,c,d⟩ = true := by decide +kernel
private theorem page8_8 : ∀ c d : F, census ⟨8,8,c,d⟩ = true := by decide +kernel
private theorem page8_9 : ∀ c d : F, census ⟨8,9,c,d⟩ = true := by decide +kernel
private theorem page8_10 : ∀ c d : F, census ⟨8,10,c,d⟩ = true := by decide +kernel
private theorem page8_11 : ∀ c d : F, census ⟨8,11,c,d⟩ = true := by decide +kernel
private theorem page8_12 : ∀ c d : F, census ⟨8,12,c,d⟩ = true := by decide +kernel
private theorem page8_13 : ∀ c d : F, census ⟨8,13,c,d⟩ = true := by decide +kernel
private theorem page8_14 : ∀ c d : F, census ⟨8,14,c,d⟩ = true := by decide +kernel
private theorem page8_15 : ∀ c d : F, census ⟨8,15,c,d⟩ = true := by decide +kernel
theorem page8 : ∀ b c d : F, census ⟨8,b,c,d⟩ = true := all16 _ page8_0 page8_1 page8_2 page8_3 page8_4 page8_5 page8_6 page8_7 page8_8 page8_9 page8_10 page8_11 page8_12 page8_13 page8_14 page8_15

theorem page9 : ∀ b c d : F, census ⟨9,b,c,d⟩ = true := by
  intro b c d
  have odd : ((9 : F).val % 2 != 0) = true := by decide
  simp [census,odd]
end Matmul4x4.Proofs.MajorLeafCensus
