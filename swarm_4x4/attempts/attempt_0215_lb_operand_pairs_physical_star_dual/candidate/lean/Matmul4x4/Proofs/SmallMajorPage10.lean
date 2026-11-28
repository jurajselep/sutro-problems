import Matmul4x4.Proofs.SmallMajorCounts
namespace Matmul4x4.Proofs.SmallMajorTags
open MajorLeafTables MajorLeafCatalogue
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
private theorem slot10_0 : ∀ c d : F, check ⟨10,0,c,d⟩=true := by decide +kernel
private theorem slot10_1 : ∀ c d : F, check ⟨10,1,c,d⟩=true := by decide +kernel
private theorem slot10_2 : ∀ c d : F, check ⟨10,2,c,d⟩=true := by decide +kernel
private theorem slot10_3 : ∀ c d : F, check ⟨10,3,c,d⟩=true := by decide +kernel
private theorem slot10_4 : ∀ c d : F, check ⟨10,4,c,d⟩=true := by decide +kernel
private theorem slot10_5 : ∀ c d : F, check ⟨10,5,c,d⟩=true := by decide +kernel
private theorem slot10_6 : ∀ c d : F, check ⟨10,6,c,d⟩=true := by decide +kernel
private theorem slot10_7 : ∀ c d : F, check ⟨10,7,c,d⟩=true := by decide +kernel
private theorem slot10_8 : ∀ c d : F, check ⟨10,8,c,d⟩=true := by decide +kernel
private theorem slot10_9 : ∀ c d : F, check ⟨10,9,c,d⟩=true := by decide +kernel
private theorem slot10_10 : ∀ c d : F, check ⟨10,10,c,d⟩=true := by decide +kernel
private theorem slot10_11 : ∀ c d : F, check ⟨10,11,c,d⟩=true := by decide +kernel
private theorem slot10_12 : ∀ c d : F, check ⟨10,12,c,d⟩=true := by decide +kernel
private theorem slot10_13 : ∀ c d : F, check ⟨10,13,c,d⟩=true := by decide +kernel
private theorem slot10_14 : ∀ c d : F, check ⟨10,14,c,d⟩=true := by decide +kernel
private theorem slot10_15 : ∀ c d : F, check ⟨10,15,c,d⟩=true := by decide +kernel
theorem page10 : ∀ b c d : F, check ⟨10,b,c,d⟩=true := MajorLeafCensus.all16 _ slot10_0 slot10_1 slot10_2 slot10_3 slot10_4 slot10_5 slot10_6 slot10_7 slot10_8 slot10_9 slot10_10 slot10_11 slot10_12 slot10_13 slot10_14 slot10_15
theorem page11 : ∀ b c d : F, check ⟨11,b,c,d⟩=true := by intro b c d; rfl
end Matmul4x4.Proofs.SmallMajorTags
