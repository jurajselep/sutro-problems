import Matmul4x4.Proofs.SmallMajorCounts
namespace Matmul4x4.Proofs.SmallMajorTags
open MajorLeafTables MajorLeafCatalogue
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
private theorem slot12_0 : ∀ c d : F, check ⟨12,0,c,d⟩=true := by decide +kernel
private theorem slot12_1 : ∀ c d : F, check ⟨12,1,c,d⟩=true := by decide +kernel
private theorem slot12_2 : ∀ c d : F, check ⟨12,2,c,d⟩=true := by decide +kernel
private theorem slot12_3 : ∀ c d : F, check ⟨12,3,c,d⟩=true := by decide +kernel
private theorem slot12_4 : ∀ c d : F, check ⟨12,4,c,d⟩=true := by decide +kernel
private theorem slot12_5 : ∀ c d : F, check ⟨12,5,c,d⟩=true := by decide +kernel
private theorem slot12_6 : ∀ c d : F, check ⟨12,6,c,d⟩=true := by decide +kernel
private theorem slot12_7 : ∀ c d : F, check ⟨12,7,c,d⟩=true := by decide +kernel
private theorem slot12_8 : ∀ c d : F, check ⟨12,8,c,d⟩=true := by decide +kernel
private theorem slot12_9 : ∀ c d : F, check ⟨12,9,c,d⟩=true := by decide +kernel
private theorem slot12_10 : ∀ c d : F, check ⟨12,10,c,d⟩=true := by decide +kernel
private theorem slot12_11 : ∀ c d : F, check ⟨12,11,c,d⟩=true := by decide +kernel
private theorem slot12_12 : ∀ c d : F, check ⟨12,12,c,d⟩=true := by decide +kernel
private theorem slot12_13 : ∀ c d : F, check ⟨12,13,c,d⟩=true := by decide +kernel
private theorem slot12_14 : ∀ c d : F, check ⟨12,14,c,d⟩=true := by decide +kernel
private theorem slot12_15 : ∀ c d : F, check ⟨12,15,c,d⟩=true := by decide +kernel
theorem page12 : ∀ b c d : F, check ⟨12,b,c,d⟩=true := MajorLeafCensus.all16 _ slot12_0 slot12_1 slot12_2 slot12_3 slot12_4 slot12_5 slot12_6 slot12_7 slot12_8 slot12_9 slot12_10 slot12_11 slot12_12 slot12_13 slot12_14 slot12_15
theorem page13 : ∀ b c d : F, check ⟨13,b,c,d⟩=true := by intro b c d; rfl
end Matmul4x4.Proofs.SmallMajorTags
