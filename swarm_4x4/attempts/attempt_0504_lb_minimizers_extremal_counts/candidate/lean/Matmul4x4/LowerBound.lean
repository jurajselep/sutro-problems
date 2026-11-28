import Matmul4x4.Proofs.Cap448Physical
import Matmul4x4.Proofs.MixedSupplyRows
import Matmul4x4.Proofs.HeadEviction
import Matmul4x4.Proofs.SlicedFinalCuts
import Matmul4x4.Proofs.TwoMajorEndpointCut
import Matmul4x4.Proofs.LeafPairTable
import Matmul4x4.Proofs.FiveFamilyGraph
import Matmul4x4.Proofs.FiveFamilyCuts
import Matmul4x4.Proofs.LeafEndpointProfile
import Matmul4x4.Proofs.PhysicalFrontierCuts

namespace Matmul4x4.LowerBound
open Classical Matmul4x4.Spec Matmul4x4.Proofs TierDecomp

def bestLBScore : Nat := 448

/-- Any read above 25 beyond the ten already reserved by the rank-loss
bound increases the five-family lower bound by one. -/
theorem cost_with_high_reads (p : Program) (hv : ValidMatmul4x4 p) :
    448 + opsReadsAbove 25 p + exitReadsAbove 25 p ≤ p.cost + 10 := by
  apply Classical.byContradiction
  intro tooSmall
  have small : p.cost + 10 ≤ 447 + opsReadsAbove 25 p + exitReadsAbove 25 p := by omega
  obtain ⟨rs,ks,c,nd,he,cover,used,hc,family⟩ := FiveFamilyGraph.program_graph p hv small
  obtain ⟨total,frequent,visibility,failures,tight,leaves⟩ :=
    ContractedEndpointBudget.leaf_profile rs ks nd he cover used c hc
  have masks := PhysicalFrontierCuts.physical_cuts rs ks nd he cover used
  dsimp only at masks
  rw [←PhysicalFrontierCuts.same_high rs ks nd,←PhysicalFrontierCuts.same_near rs ks nd] at masks
  apply FiveFamilyCuts.impossible _ _ _ _ _ _ _ _ _ family
  refine ⟨total, frequent, visibility, failures, fun eq => (tight eq).2, leaves,
    masks.1, masks.2.1, ?_⟩
  intro four empty zero
  rcases masks.2.2 four with a | b
  · apply Or.inl
    rw [empty,Nat.mul_zero] at failures
    omega
  · exact Or.inr (b zero empty)

theorem cost_449_of_extra_read (p : Program) (hv : ValidMatmul4x4 p)
    (extra : 11 ≤ opsReadsAbove 25 p + exitReadsAbove 25 p) : 449 ≤ p.cost := by
  have weighted := cost_with_high_reads p hv
  omega

/-- Each physical multiplication fixes both operand directions and a single
four-bit output coefficient. -/
theorem matmul_4x4_lower_bound (p : Program) (hv : ValidMatmul4x4 p) : p.cost ≥ bestLBScore := by
  unfold bestLBScore
  have floor := RankLossResult.rank_loss_reads p hv 25
  have weighted := cost_with_high_reads p hv
  omega

/-- The high-read budget is tight on every trace that reaches the certified floor. -/
theorem high_reads_at_floor (p : Program) (hv : ValidMatmul4x4 p) (cap : p.cost ≤ 448) :
    opsReadsAbove 25 p + exitReadsAbove 25 p = 10 := by
  have floor := RankLossResult.rank_loss_reads p hv 25
  have weighted := cost_with_high_reads p hv
  omega

end Matmul4x4.LowerBound
