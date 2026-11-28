import Matmul4x4.Proofs.SmallMajorCounts
namespace Matmul4x4.Proofs.SmallMajorTags
open MajorLeafTables MajorLeafCatalogue
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
private theorem slot6_0 : ∀ c d : F, check ⟨6,0,c,d⟩=true := by decide +kernel
private theorem slot6_1 : ∀ c d : F, check ⟨6,1,c,d⟩=true := by decide +kernel
private theorem slot6_2 : ∀ c d : F, check ⟨6,2,c,d⟩=true := by decide +kernel
private theorem slot6_3 : ∀ c d : F, check ⟨6,3,c,d⟩=true := by decide +kernel
private theorem slot6_4 : ∀ c d : F, check ⟨6,4,c,d⟩=true := by decide +kernel
private theorem slot6_5 : ∀ c d : F, check ⟨6,5,c,d⟩=true := by decide +kernel
private theorem slot6_6 : ∀ c d : F, check ⟨6,6,c,d⟩=true := by decide +kernel
private theorem slot6_7 : ∀ c d : F, check ⟨6,7,c,d⟩=true := by decide +kernel
private theorem slot6_8 : ∀ c d : F, check ⟨6,8,c,d⟩=true := by decide +kernel
private theorem slot6_9 : ∀ c d : F, check ⟨6,9,c,d⟩=true := by decide +kernel
private theorem slot6_10 : ∀ c d : F, check ⟨6,10,c,d⟩=true := by decide +kernel
private theorem slot6_11 : ∀ c d : F, check ⟨6,11,c,d⟩=true := by decide +kernel
private theorem slot6_12 : ∀ c d : F, check ⟨6,12,c,d⟩=true := by decide +kernel
private theorem slot6_13 : ∀ c d : F, check ⟨6,13,c,d⟩=true := by decide +kernel
private theorem slot6_14 : ∀ c d : F, check ⟨6,14,c,d⟩=true := by decide +kernel
private theorem slot6_15 : ∀ c d : F, check ⟨6,15,c,d⟩=true := by decide +kernel
theorem page6 : ∀ b c d : F, check ⟨6,b,c,d⟩=true := MajorLeafCensus.all16 _ slot6_0 slot6_1 slot6_2 slot6_3 slot6_4 slot6_5 slot6_6 slot6_7 slot6_8 slot6_9 slot6_10 slot6_11 slot6_12 slot6_13 slot6_14 slot6_15
theorem page7 : ∀ b c d : F, check ⟨7,b,c,d⟩=true := by intro b c d; rfl
end Matmul4x4.Proofs.SmallMajorTags
