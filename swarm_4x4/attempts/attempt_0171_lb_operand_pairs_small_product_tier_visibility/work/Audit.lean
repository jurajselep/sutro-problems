import Matmul4x4.LowerBound
open Matmul4x4.Proofs
#print axioms SmallProductTierCovers.small_product_floor
#print axioms SmallProductTierCovers.frozen_comparison
#print axioms SmallProductTierCovers.growth
#print axioms SmallProductTierCovers.stronger
#print axioms SmallProductTierCovers.at_tier
#print axioms SmallProductTierCovers.creation_reserve
#print axioms Matmul4x4.LowerBound.matmul_4x4_lower_bound

example : NearTierCovers.incidence 0 38 = 121 := by decide
example : SmallProductTierCovers.incidence 0 38 = 122 := by decide
example : Matmul4x4.LowerBound.bestLBScore = 447 := rfl
