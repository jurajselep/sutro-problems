import Matmul4x4.Proofs.SmallMajorCounts
namespace Matmul4x4.Proofs.SmallMajorTags
open MajorLeafTables MajorLeafCatalogue
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
private theorem slot8_0 : ∀ c d : F, check ⟨8,0,c,d⟩=true := by decide +kernel
private theorem slot8_1 : ∀ c d : F, check ⟨8,1,c,d⟩=true := by decide +kernel
private theorem slot8_2 : ∀ c d : F, check ⟨8,2,c,d⟩=true := by decide +kernel
private theorem slot8_3 : ∀ c d : F, check ⟨8,3,c,d⟩=true := by decide +kernel
private theorem slot8_4 : ∀ c d : F, check ⟨8,4,c,d⟩=true := by decide +kernel
private theorem slot8_5 : ∀ c d : F, check ⟨8,5,c,d⟩=true := by decide +kernel
private theorem slot8_6 : ∀ c d : F, check ⟨8,6,c,d⟩=true := by decide +kernel
private theorem slot8_7 : ∀ c d : F, check ⟨8,7,c,d⟩=true := by decide +kernel
private theorem slot8_8 : ∀ c d : F, check ⟨8,8,c,d⟩=true := by decide +kernel
private theorem slot8_9 : ∀ c d : F, check ⟨8,9,c,d⟩=true := by decide +kernel
private theorem slot8_10 : ∀ c d : F, check ⟨8,10,c,d⟩=true := by decide +kernel
private theorem slot8_11 : ∀ c d : F, check ⟨8,11,c,d⟩=true := by decide +kernel
private theorem slot8_12 : ∀ c d : F, check ⟨8,12,c,d⟩=true := by decide +kernel
private theorem slot8_13 : ∀ c d : F, check ⟨8,13,c,d⟩=true := by decide +kernel
private theorem slot8_14 : ∀ c d : F, check ⟨8,14,c,d⟩=true := by decide +kernel
private theorem slot8_15 : ∀ c d : F, check ⟨8,15,c,d⟩=true := by decide +kernel
theorem page8 : ∀ b c d : F, check ⟨8,b,c,d⟩=true := MajorLeafCensus.all16 _ slot8_0 slot8_1 slot8_2 slot8_3 slot8_4 slot8_5 slot8_6 slot8_7 slot8_8 slot8_9 slot8_10 slot8_11 slot8_12 slot8_13 slot8_14 slot8_15
theorem page9 : ∀ b c d : F, check ⟨9,b,c,d⟩=true := by intro b c d; rfl
end Matmul4x4.Proofs.SmallMajorTags
