import Matmul4x4.Proofs.SmallMajorCounts
namespace Matmul4x4.Proofs.SmallMajorTags
open MajorLeafTables MajorLeafCatalogue
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
private theorem slot2_0 : ∀ c d : F, check ⟨2,0,c,d⟩=true := by decide +kernel
private theorem slot2_1 : ∀ c d : F, check ⟨2,1,c,d⟩=true := by decide +kernel
private theorem slot2_2 : ∀ c d : F, check ⟨2,2,c,d⟩=true := by decide +kernel
private theorem slot2_3 : ∀ c d : F, check ⟨2,3,c,d⟩=true := by decide +kernel
private theorem slot2_4 : ∀ c d : F, check ⟨2,4,c,d⟩=true := by decide +kernel
private theorem slot2_5 : ∀ c d : F, check ⟨2,5,c,d⟩=true := by decide +kernel
private theorem slot2_6 : ∀ c d : F, check ⟨2,6,c,d⟩=true := by decide +kernel
private theorem slot2_7 : ∀ c d : F, check ⟨2,7,c,d⟩=true := by decide +kernel
private theorem slot2_8 : ∀ c d : F, check ⟨2,8,c,d⟩=true := by decide +kernel
private theorem slot2_9 : ∀ c d : F, check ⟨2,9,c,d⟩=true := by decide +kernel
private theorem slot2_10 : ∀ c d : F, check ⟨2,10,c,d⟩=true := by decide +kernel
private theorem slot2_11 : ∀ c d : F, check ⟨2,11,c,d⟩=true := by decide +kernel
private theorem slot2_12 : ∀ c d : F, check ⟨2,12,c,d⟩=true := by decide +kernel
private theorem slot2_13 : ∀ c d : F, check ⟨2,13,c,d⟩=true := by decide +kernel
private theorem slot2_14 : ∀ c d : F, check ⟨2,14,c,d⟩=true := by decide +kernel
private theorem slot2_15 : ∀ c d : F, check ⟨2,15,c,d⟩=true := by decide +kernel
theorem page2 : ∀ b c d : F, check ⟨2,b,c,d⟩=true := MajorLeafCensus.all16 _ slot2_0 slot2_1 slot2_2 slot2_3 slot2_4 slot2_5 slot2_6 slot2_7 slot2_8 slot2_9 slot2_10 slot2_11 slot2_12 slot2_13 slot2_14 slot2_15
theorem page3 : ∀ b c d : F, check ⟨3,b,c,d⟩=true := by intro b c d; rfl
end Matmul4x4.Proofs.SmallMajorTags
