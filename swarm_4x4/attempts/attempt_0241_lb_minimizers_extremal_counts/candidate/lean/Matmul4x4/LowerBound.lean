import Matmul4x4.Proofs.FiveFamilyGraph
import Matmul4x4.Proofs.FiveFamilyCuts
import Matmul4x4.Proofs.LeafEndpointProfile
import Matmul4x4.Proofs.PhysicalFrontierCuts
import Matmul4x4.Proofs.NestedPivotResidency
import Matmul4x4.Proofs.TaggedCut
import Matmul4x4.Proofs.Cap448Signatures
import Matmul4x4.Proofs.ExactEndpointHall
import Matmul4x4.Proofs.JoinedReadCuts
import Matmul4x4.Proofs.NearTierCovers

namespace Matmul4x4.LowerBound
open Classical Matmul4x4.Spec Matmul4x4.Proofs

def bestLBScore : Nat := 448

/-- Each physical multiplication fixes both operand directions and a single four-bit
output coefficient. No feasible endpoint family can realize all fifteen characters
at weighted read cost below 448. -/
theorem matmul_4x4_lower_bound (p : Program) (hv : ValidMatmul4x4 p) : p.cost ≥ bestLBScore := by
  unfold bestLBScore
  by_cases small : p.cost ≤ 447
  · obtain ⟨rs,ks,c,nd,he,cover,used,hc,family⟩ := FiveFamilyGraph.program_graph p hv small
    obtain ⟨total,frequent,visibility,failures,tight,leaves⟩ :=
      ContractedEndpointBudget.leaf_profile rs ks nd he cover used c hc
    have masks := PhysicalFrontierCuts.physical_cuts rs ks nd he cover used
    dsimp only at masks
    rw [←PhysicalFrontierCuts.same_high rs ks nd,←PhysicalFrontierCuts.same_near rs ks nd] at masks
    apply False.elim
    apply FiveFamilyCuts.impossible _ _ _ _ _ _ _ _ _ family
    refine ⟨total, frequent, visibility, failures, fun eq => (tight eq).2, leaves,
      masks.1, masks.2.1, ?_⟩
    intro four empty zero
    rcases masks.2.2 four with a | b
    · apply Or.inl
      rw [empty,Nat.mul_zero] at failures
      omega
    · exact Or.inr (b zero empty)
  · omega

end Matmul4x4.LowerBound
