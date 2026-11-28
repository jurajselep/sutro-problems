import Matmul4x4.Proofs.MajorLeafCensusDefinition

namespace Matmul4x4.Proofs.MajorLeafCensus
open MajorLeafTables MajorLeafCatalogue
set_option maxRecDepth 20000
set_option maxHeartbeats 200000000

private theorem page12_0 : ∀ c d : F, census ⟨12,0,c,d⟩ = true := by decide +kernel
private theorem page12_1 : ∀ c d : F, census ⟨12,1,c,d⟩ = true := by decide +kernel
private theorem page12_2 : ∀ c d : F, census ⟨12,2,c,d⟩ = true := by decide +kernel
private theorem page12_3 : ∀ c d : F, census ⟨12,3,c,d⟩ = true := by decide +kernel
private theorem page12_4 : ∀ c d : F, census ⟨12,4,c,d⟩ = true := by decide +kernel
private theorem page12_5 : ∀ c d : F, census ⟨12,5,c,d⟩ = true := by decide +kernel
private theorem page12_6 : ∀ c d : F, census ⟨12,6,c,d⟩ = true := by decide +kernel
private theorem page12_7 : ∀ c d : F, census ⟨12,7,c,d⟩ = true := by decide +kernel
private theorem page12_8 : ∀ c d : F, census ⟨12,8,c,d⟩ = true := by decide +kernel
private theorem page12_9 : ∀ c d : F, census ⟨12,9,c,d⟩ = true := by decide +kernel
private theorem page12_10 : ∀ c d : F, census ⟨12,10,c,d⟩ = true := by decide +kernel
private theorem page12_11 : ∀ c d : F, census ⟨12,11,c,d⟩ = true := by decide +kernel
private theorem page12_12 : ∀ c d : F, census ⟨12,12,c,d⟩ = true := by decide +kernel
private theorem page12_13 : ∀ c d : F, census ⟨12,13,c,d⟩ = true := by decide +kernel
private theorem page12_14 : ∀ c d : F, census ⟨12,14,c,d⟩ = true := by decide +kernel
private theorem page12_15 : ∀ c d : F, census ⟨12,15,c,d⟩ = true := by decide +kernel
theorem page12 : ∀ b c d : F, census ⟨12,b,c,d⟩ = true := all16 _ page12_0 page12_1 page12_2 page12_3 page12_4 page12_5 page12_6 page12_7 page12_8 page12_9 page12_10 page12_11 page12_12 page12_13 page12_14 page12_15

theorem page13 : ∀ b c d : F, census ⟨13,b,c,d⟩ = true := by
  intro b c d
  have odd : ((13 : F).val % 2 != 0) = true := by decide
  simp [census,odd]
end Matmul4x4.Proofs.MajorLeafCensus
