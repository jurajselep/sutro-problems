import Matmul4x4.Proofs.DeadlineOriginalBudget
import Matmul4x4.Proofs.PuncturedLeafCut
import Matmul4x4.Proofs.ReentryCut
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

/-- Independent quotient dimensions, original-version reads, and exits
    give a weighted lower bound on the same physical trace. -/
theorem cost_with_deadline_windows (p : Program) (hv : ValidMatmul4x4 p)
    {pre a b suffix : List Inst} {m ma mb f : Mem} {c ca cb cf : Nat}
    (split : p.ops = pre ++ (a ++ b) ++ suffix)
    (hp : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c))
    (ha : runOps m c a = some (ma,ca))
    (hb : runOps ma ca b = some (mb,cb))
    (hf : runOps mb cb suffix = some (f,cf))
    {x y : List (Nat → Bool)}
    (wx : DeadlineOriginalBudget.Window 25 p a (b ++ suffix) m ma f x)
    (wy : DeadlineOriginalBudget.Window 25 p b suffix ma mb f y) :
    448 + x.length + y.length + exitReadsAbove 25 p ≤ p.cost + 3 := by
  have budget := DeadlineOriginalBudget.two_windows 25 p hv split hp ha hb hf wx wy
  have weighted := cost_with_high_reads p hv
  obtain ⟨len, pos, nd, _⟩ := unpack_valid p hv
  have originals := Pigeonhole.countGt_ge_sub 25 p.inputs pos nd
  rw [len] at originals
  omega

/-- Each physical multiplication fixes both operand directions and a single
four-bit output coefficient. -/
theorem matmul_4x4_lower_bound (p : Program) (hv : ValidMatmul4x4 p) : p.cost ≥ bestLBScore := by
  unfold bestLBScore
  have floor := EvictionCharge.rank_loss_reads p hv 25
  have weighted := cost_with_high_reads p hv
  omega

end Matmul4x4.LowerBound
