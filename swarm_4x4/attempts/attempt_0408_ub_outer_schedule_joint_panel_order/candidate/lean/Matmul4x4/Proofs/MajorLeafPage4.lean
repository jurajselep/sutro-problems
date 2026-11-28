import Matmul4x4.Proofs.MajorLeafCensusDefinition

namespace Matmul4x4.Proofs.MajorLeafCensus
open MajorLeafTables MajorLeafCatalogue
set_option maxRecDepth 20000
set_option maxHeartbeats 200000000

private theorem page4_0 : ∀ c d : F, census ⟨4,0,c,d⟩ = true := by decide +kernel
private theorem page4_1 : ∀ c d : F, census ⟨4,1,c,d⟩ = true := by decide +kernel
private theorem page4_2 : ∀ c d : F, census ⟨4,2,c,d⟩ = true := by decide +kernel
private theorem page4_3 : ∀ c d : F, census ⟨4,3,c,d⟩ = true := by decide +kernel
private theorem page4_4 : ∀ c d : F, census ⟨4,4,c,d⟩ = true := by decide +kernel
private theorem page4_5 : ∀ c d : F, census ⟨4,5,c,d⟩ = true := by decide +kernel
private theorem page4_6 : ∀ c d : F, census ⟨4,6,c,d⟩ = true := by decide +kernel
private theorem page4_7 : ∀ c d : F, census ⟨4,7,c,d⟩ = true := by decide +kernel
private theorem page4_8 : ∀ c d : F, census ⟨4,8,c,d⟩ = true := by decide +kernel
private theorem page4_9 : ∀ c d : F, census ⟨4,9,c,d⟩ = true := by decide +kernel
private theorem page4_10 : ∀ c d : F, census ⟨4,10,c,d⟩ = true := by decide +kernel
private theorem page4_11 : ∀ c d : F, census ⟨4,11,c,d⟩ = true := by decide +kernel
private theorem page4_12 : ∀ c d : F, census ⟨4,12,c,d⟩ = true := by decide +kernel
private theorem page4_13 : ∀ c d : F, census ⟨4,13,c,d⟩ = true := by decide +kernel
private theorem page4_14 : ∀ c d : F, census ⟨4,14,c,d⟩ = true := by decide +kernel
private theorem page4_15 : ∀ c d : F, census ⟨4,15,c,d⟩ = true := by decide +kernel
theorem page4 : ∀ b c d : F, census ⟨4,b,c,d⟩ = true := all16 _ page4_0 page4_1 page4_2 page4_3 page4_4 page4_5 page4_6 page4_7 page4_8 page4_9 page4_10 page4_11 page4_12 page4_13 page4_14 page4_15

theorem page5 : ∀ b c d : F, census ⟨5,b,c,d⟩ = true := by
  intro b c d
  have odd : ((5 : F).val % 2 != 0) = true := by decide
  simp [census,odd]
end Matmul4x4.Proofs.MajorLeafCensus
