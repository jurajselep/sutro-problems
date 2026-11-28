import Matmul4x4.Proofs.MajorLeafCensusDefinition

namespace Matmul4x4.Proofs.MajorLeafCensus
open MajorLeafTables MajorLeafCatalogue
set_option maxRecDepth 20000
set_option maxHeartbeats 200000000

private theorem page6_0 : ∀ c d : F, census ⟨6,0,c,d⟩ = true := by decide +kernel
private theorem page6_1 : ∀ c d : F, census ⟨6,1,c,d⟩ = true := by decide +kernel
private theorem page6_2 : ∀ c d : F, census ⟨6,2,c,d⟩ = true := by decide +kernel
private theorem page6_3 : ∀ c d : F, census ⟨6,3,c,d⟩ = true := by decide +kernel
private theorem page6_4 : ∀ c d : F, census ⟨6,4,c,d⟩ = true := by decide +kernel
private theorem page6_5 : ∀ c d : F, census ⟨6,5,c,d⟩ = true := by decide +kernel
private theorem page6_6 : ∀ c d : F, census ⟨6,6,c,d⟩ = true := by decide +kernel
private theorem page6_7 : ∀ c d : F, census ⟨6,7,c,d⟩ = true := by decide +kernel
private theorem page6_8 : ∀ c d : F, census ⟨6,8,c,d⟩ = true := by decide +kernel
private theorem page6_9 : ∀ c d : F, census ⟨6,9,c,d⟩ = true := by decide +kernel
private theorem page6_10 : ∀ c d : F, census ⟨6,10,c,d⟩ = true := by decide +kernel
private theorem page6_11 : ∀ c d : F, census ⟨6,11,c,d⟩ = true := by decide +kernel
private theorem page6_12 : ∀ c d : F, census ⟨6,12,c,d⟩ = true := by decide +kernel
private theorem page6_13 : ∀ c d : F, census ⟨6,13,c,d⟩ = true := by decide +kernel
private theorem page6_14 : ∀ c d : F, census ⟨6,14,c,d⟩ = true := by decide +kernel
private theorem page6_15 : ∀ c d : F, census ⟨6,15,c,d⟩ = true := by decide +kernel
theorem page6 : ∀ b c d : F, census ⟨6,b,c,d⟩ = true := all16 _ page6_0 page6_1 page6_2 page6_3 page6_4 page6_5 page6_6 page6_7 page6_8 page6_9 page6_10 page6_11 page6_12 page6_13 page6_14 page6_15

theorem page7 : ∀ b c d : F, census ⟨7,b,c,d⟩ = true := by
  intro b c d
  have odd : ((7 : F).val % 2 != 0) = true := by decide
  simp [census,odd]
end Matmul4x4.Proofs.MajorLeafCensus
