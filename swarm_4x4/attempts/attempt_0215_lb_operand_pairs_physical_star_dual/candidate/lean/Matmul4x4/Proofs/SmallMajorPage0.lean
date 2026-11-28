import Matmul4x4.Proofs.SmallMajorCounts
namespace Matmul4x4.Proofs.SmallMajorTags
open MajorLeafTables MajorLeafCatalogue
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
private theorem slot0_0 : ∀ c d : F, check ⟨0,0,c,d⟩=true := by decide +kernel
private theorem slot0_1 : ∀ c d : F, check ⟨0,1,c,d⟩=true := by decide +kernel
private theorem slot0_2 : ∀ c d : F, check ⟨0,2,c,d⟩=true := by decide +kernel
private theorem slot0_3 : ∀ c d : F, check ⟨0,3,c,d⟩=true := by decide +kernel
private theorem slot0_4 : ∀ c d : F, check ⟨0,4,c,d⟩=true := by decide +kernel
private theorem slot0_5 : ∀ c d : F, check ⟨0,5,c,d⟩=true := by decide +kernel
private theorem slot0_6 : ∀ c d : F, check ⟨0,6,c,d⟩=true := by decide +kernel
private theorem slot0_7 : ∀ c d : F, check ⟨0,7,c,d⟩=true := by decide +kernel
private theorem slot0_8 : ∀ c d : F, check ⟨0,8,c,d⟩=true := by decide +kernel
private theorem slot0_9 : ∀ c d : F, check ⟨0,9,c,d⟩=true := by decide +kernel
private theorem slot0_10 : ∀ c d : F, check ⟨0,10,c,d⟩=true := by decide +kernel
private theorem slot0_11 : ∀ c d : F, check ⟨0,11,c,d⟩=true := by decide +kernel
private theorem slot0_12 : ∀ c d : F, check ⟨0,12,c,d⟩=true := by decide +kernel
private theorem slot0_13 : ∀ c d : F, check ⟨0,13,c,d⟩=true := by decide +kernel
private theorem slot0_14 : ∀ c d : F, check ⟨0,14,c,d⟩=true := by decide +kernel
private theorem slot0_15 : ∀ c d : F, check ⟨0,15,c,d⟩=true := by decide +kernel
theorem page0 : ∀ b c d : F, check ⟨0,b,c,d⟩=true := MajorLeafCensus.all16 _ slot0_0 slot0_1 slot0_2 slot0_3 slot0_4 slot0_5 slot0_6 slot0_7 slot0_8 slot0_9 slot0_10 slot0_11 slot0_12 slot0_13 slot0_14 slot0_15
theorem page1 : ∀ b c d : F, check ⟨1,b,c,d⟩=true := by intro b c d; rfl
end Matmul4x4.Proofs.SmallMajorTags
