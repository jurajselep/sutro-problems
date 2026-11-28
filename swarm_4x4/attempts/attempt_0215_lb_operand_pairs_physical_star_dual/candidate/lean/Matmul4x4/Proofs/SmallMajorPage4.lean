import Matmul4x4.Proofs.SmallMajorCounts
namespace Matmul4x4.Proofs.SmallMajorTags
open MajorLeafTables MajorLeafCatalogue
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
private theorem slot4_0 : ∀ c d : F, check ⟨4,0,c,d⟩=true := by decide +kernel
private theorem slot4_1 : ∀ c d : F, check ⟨4,1,c,d⟩=true := by decide +kernel
private theorem slot4_2 : ∀ c d : F, check ⟨4,2,c,d⟩=true := by decide +kernel
private theorem slot4_3 : ∀ c d : F, check ⟨4,3,c,d⟩=true := by decide +kernel
private theorem slot4_4 : ∀ c d : F, check ⟨4,4,c,d⟩=true := by decide +kernel
private theorem slot4_5 : ∀ c d : F, check ⟨4,5,c,d⟩=true := by decide +kernel
private theorem slot4_6 : ∀ c d : F, check ⟨4,6,c,d⟩=true := by decide +kernel
private theorem slot4_7 : ∀ c d : F, check ⟨4,7,c,d⟩=true := by decide +kernel
private theorem slot4_8 : ∀ c d : F, check ⟨4,8,c,d⟩=true := by decide +kernel
private theorem slot4_9 : ∀ c d : F, check ⟨4,9,c,d⟩=true := by decide +kernel
private theorem slot4_10 : ∀ c d : F, check ⟨4,10,c,d⟩=true := by decide +kernel
private theorem slot4_11 : ∀ c d : F, check ⟨4,11,c,d⟩=true := by decide +kernel
private theorem slot4_12 : ∀ c d : F, check ⟨4,12,c,d⟩=true := by decide +kernel
private theorem slot4_13 : ∀ c d : F, check ⟨4,13,c,d⟩=true := by decide +kernel
private theorem slot4_14 : ∀ c d : F, check ⟨4,14,c,d⟩=true := by decide +kernel
private theorem slot4_15 : ∀ c d : F, check ⟨4,15,c,d⟩=true := by decide +kernel
theorem page4 : ∀ b c d : F, check ⟨4,b,c,d⟩=true := MajorLeafCensus.all16 _ slot4_0 slot4_1 slot4_2 slot4_3 slot4_4 slot4_5 slot4_6 slot4_7 slot4_8 slot4_9 slot4_10 slot4_11 slot4_12 slot4_13 slot4_14 slot4_15
theorem page5 : ∀ b c d : F, check ⟨5,b,c,d⟩=true := by intro b c d; rfl
end Matmul4x4.Proofs.SmallMajorTags
