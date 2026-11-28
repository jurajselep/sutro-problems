import Matmul4x4.Proofs.MajorLeafCensusDefinition

namespace Matmul4x4.Proofs.MajorLeafCensus
open MajorLeafTables MajorLeafCatalogue
set_option maxRecDepth 20000
set_option maxHeartbeats 200000000

private theorem page2_0 : ∀ c d : F, census ⟨2,0,c,d⟩ = true := by decide +kernel
private theorem page2_1 : ∀ c d : F, census ⟨2,1,c,d⟩ = true := by decide +kernel
private theorem page2_2 : ∀ c d : F, census ⟨2,2,c,d⟩ = true := by decide +kernel
private theorem page2_3 : ∀ c d : F, census ⟨2,3,c,d⟩ = true := by decide +kernel
private theorem page2_4 : ∀ c d : F, census ⟨2,4,c,d⟩ = true := by decide +kernel
private theorem page2_5 : ∀ c d : F, census ⟨2,5,c,d⟩ = true := by decide +kernel
private theorem page2_6 : ∀ c d : F, census ⟨2,6,c,d⟩ = true := by decide +kernel
private theorem page2_7 : ∀ c d : F, census ⟨2,7,c,d⟩ = true := by decide +kernel
private theorem page2_8 : ∀ c d : F, census ⟨2,8,c,d⟩ = true := by decide +kernel
private theorem page2_9 : ∀ c d : F, census ⟨2,9,c,d⟩ = true := by decide +kernel
private theorem page2_10 : ∀ c d : F, census ⟨2,10,c,d⟩ = true := by decide +kernel
private theorem page2_11 : ∀ c d : F, census ⟨2,11,c,d⟩ = true := by decide +kernel
private theorem page2_12 : ∀ c d : F, census ⟨2,12,c,d⟩ = true := by decide +kernel
private theorem page2_13 : ∀ c d : F, census ⟨2,13,c,d⟩ = true := by decide +kernel
private theorem page2_14 : ∀ c d : F, census ⟨2,14,c,d⟩ = true := by decide +kernel
private theorem page2_15 : ∀ c d : F, census ⟨2,15,c,d⟩ = true := by decide +kernel
theorem page2 : ∀ b c d : F, census ⟨2,b,c,d⟩ = true := all16 _ page2_0 page2_1 page2_2 page2_3 page2_4 page2_5 page2_6 page2_7 page2_8 page2_9 page2_10 page2_11 page2_12 page2_13 page2_14 page2_15

theorem page3 : ∀ b c d : F, census ⟨3,b,c,d⟩ = true := by
  intro b c d
  have odd : ((3 : F).val % 2 != 0) = true := by decide
  simp [census,odd]
end Matmul4x4.Proofs.MajorLeafCensus
