import Matmul4x4.Proofs.MajorLeafCensusDefinition

namespace Matmul4x4.Proofs.MajorLeafCensus
open MajorLeafTables MajorLeafCatalogue
set_option maxRecDepth 20000
set_option maxHeartbeats 200000000

private theorem page10_0 : ∀ c d : F, census ⟨10,0,c,d⟩ = true := by decide +kernel
private theorem page10_1 : ∀ c d : F, census ⟨10,1,c,d⟩ = true := by decide +kernel
private theorem page10_2 : ∀ c d : F, census ⟨10,2,c,d⟩ = true := by decide +kernel
private theorem page10_3 : ∀ c d : F, census ⟨10,3,c,d⟩ = true := by decide +kernel
private theorem page10_4 : ∀ c d : F, census ⟨10,4,c,d⟩ = true := by decide +kernel
private theorem page10_5 : ∀ c d : F, census ⟨10,5,c,d⟩ = true := by decide +kernel
private theorem page10_6 : ∀ c d : F, census ⟨10,6,c,d⟩ = true := by decide +kernel
private theorem page10_7 : ∀ c d : F, census ⟨10,7,c,d⟩ = true := by decide +kernel
private theorem page10_8 : ∀ c d : F, census ⟨10,8,c,d⟩ = true := by decide +kernel
private theorem page10_9 : ∀ c d : F, census ⟨10,9,c,d⟩ = true := by decide +kernel
private theorem page10_10 : ∀ c d : F, census ⟨10,10,c,d⟩ = true := by decide +kernel
private theorem page10_11 : ∀ c d : F, census ⟨10,11,c,d⟩ = true := by decide +kernel
private theorem page10_12 : ∀ c d : F, census ⟨10,12,c,d⟩ = true := by decide +kernel
private theorem page10_13 : ∀ c d : F, census ⟨10,13,c,d⟩ = true := by decide +kernel
private theorem page10_14 : ∀ c d : F, census ⟨10,14,c,d⟩ = true := by decide +kernel
private theorem page10_15 : ∀ c d : F, census ⟨10,15,c,d⟩ = true := by decide +kernel
theorem page10 : ∀ b c d : F, census ⟨10,b,c,d⟩ = true := all16 _ page10_0 page10_1 page10_2 page10_3 page10_4 page10_5 page10_6 page10_7 page10_8 page10_9 page10_10 page10_11 page10_12 page10_13 page10_14 page10_15

theorem page11 : ∀ b c d : F, census ⟨11,b,c,d⟩ = true := by
  intro b c d
  have odd : ((11 : F).val % 2 != 0) = true := by decide
  simp [census,odd]
end Matmul4x4.Proofs.MajorLeafCensus
