import Matmul4x4.Proofs.MixedSupply
import Matmul4x4.Proofs.SmallProductTierCovers
import Matmul4x4.Proofs.RankLossResult
import Matmul4x4.Proofs.TwoFinalCuts
import Matmul4x4.Proofs.QuadraticReserve
import Matmul4x4.Proofs.FirstSpill
import Matmul4x4.Proofs.CleanBasis
import Matmul4x4.Proofs.OperandMixing
import Matmul4x4.Proofs.ResidentCut
import Matmul4x4.Locked.Spec
import Matmul4x4.Proofs.LoomisWhitney
import Matmul4x4.Proofs.CreationCluster
import Matmul4x4.Proofs.CutwidthM1
import Matmul4x4.Proofs.CheapForms
namespace Matmul4x4.Proofs.Floor449Tiers
open Matmul4x4.Spec Pigeonhole Algebra SpaceTime FourUse TierDecomp

def shallow (p : Program) : Nat :=
  opsReadsAbove 0 p + opsReadsAbove 1 p + opsReadsAbove 4 p +
    exitReadsAbove 4 p + opsReadsAbove 9 p + exitReadsAbove 9 p

theorem shallow_le (p : Program) (hv : ValidMatmul4x4 p) (cap : p.cost ≤ 449) :
    shallow p ≤ 388 := by
  obtain ⟨hlen,_,hnd,_,_,run,col⟩ := unpack_valid p hv
  obtain ⟨nout,out,nd⟩ := noDup_outputs_of_valid col
  have t16 := CutwidthM1.cutwidth_tier16_ge_20 p hlen hnd run col
  have t25 := RankLossResult.rank_loss_reads p hv 25
  have e0 := countGt_ge_sub 0 p.outputs out nd
  have e1 := countGt_ge_sub 1 p.outputs out nd
  have total := cost_ge_tier_sum p (runOps_srcs_pos p.ops run) out
  unfold shallow exitReadsAbove at *
  omega
end Matmul4x4.Proofs.Floor449Tiers
