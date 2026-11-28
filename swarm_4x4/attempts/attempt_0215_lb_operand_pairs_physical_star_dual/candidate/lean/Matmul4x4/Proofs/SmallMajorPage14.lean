import Matmul4x4.Proofs.SmallMajorCounts
namespace Matmul4x4.Proofs.SmallMajorTags
open MajorLeafTables MajorLeafCatalogue
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
private theorem slot14_0 : ∀ c d : F, check ⟨14,0,c,d⟩=true := by decide +kernel
private theorem slot14_1 : ∀ c d : F, check ⟨14,1,c,d⟩=true := by decide +kernel
private theorem slot14_2 : ∀ c d : F, check ⟨14,2,c,d⟩=true := by decide +kernel
private theorem slot14_3 : ∀ c d : F, check ⟨14,3,c,d⟩=true := by decide +kernel
private theorem slot14_4 : ∀ c d : F, check ⟨14,4,c,d⟩=true := by decide +kernel
private theorem slot14_5 : ∀ c d : F, check ⟨14,5,c,d⟩=true := by decide +kernel
private theorem slot14_6 : ∀ c d : F, check ⟨14,6,c,d⟩=true := by decide +kernel
private theorem slot14_7 : ∀ c d : F, check ⟨14,7,c,d⟩=true := by decide +kernel
private theorem slot14_8 : ∀ c d : F, check ⟨14,8,c,d⟩=true := by decide +kernel
private theorem slot14_9 : ∀ c d : F, check ⟨14,9,c,d⟩=true := by decide +kernel
private theorem slot14_10 : ∀ c d : F, check ⟨14,10,c,d⟩=true := by decide +kernel
private theorem slot14_11 : ∀ c d : F, check ⟨14,11,c,d⟩=true := by decide +kernel
private theorem slot14_12 : ∀ c d : F, check ⟨14,12,c,d⟩=true := by decide +kernel
private theorem slot14_13 : ∀ c d : F, check ⟨14,13,c,d⟩=true := by decide +kernel
private theorem slot14_14 : ∀ c d : F, check ⟨14,14,c,d⟩=true := by decide +kernel
private theorem slot14_15 : ∀ c d : F, check ⟨14,15,c,d⟩=true := by decide +kernel
theorem page14 : ∀ b c d : F, check ⟨14,b,c,d⟩=true := MajorLeafCensus.all16 _ slot14_0 slot14_1 slot14_2 slot14_3 slot14_4 slot14_5 slot14_6 slot14_7 slot14_8 slot14_9 slot14_10 slot14_11 slot14_12 slot14_13 slot14_14 slot14_15
theorem page15 : ∀ b c d : F, check ⟨15,b,c,d⟩=true := by intro b c d; rfl
end Matmul4x4.Proofs.SmallMajorTags
