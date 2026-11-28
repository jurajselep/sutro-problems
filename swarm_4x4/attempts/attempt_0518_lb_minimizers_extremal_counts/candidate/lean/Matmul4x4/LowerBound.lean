import Matmul4x4.Proofs.PivotObservation
import Matmul4x4.Proofs.LifetimeCorridor
import Matmul4x4.Proofs.KernelSupportBranch
import Matmul4x4.Proofs.ShortCycleProjection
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

/-- The four surviving endpoint profiles each exhaust the budget above address 16. -/
theorem intermediate_reads_at_floor (p : Program) (hv : ValidMatmul4x4 p)
    (cap : p.cost ≤ 448) : opsReadsAbove 16 p + exitReadsAbove 16 p = 20 := by
  obtain ⟨rs, ks, c, _, _, _, _, _, _, profiles, supply⟩ :=
    Cap448Physical.physical_profiles p hv cap
  have pairs : c = 0 ∧ ((rs.length = 37 ∧ ks.length = 48) ∨
      (rs.length = 38 ∧ ks.length = 46)) := by
    simp only [Cap448Physical.joinedProfiles, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq] at profiles
    rcases profiles with h | h | h | h
    · exact ⟨h.2.1, Or.inl ⟨h.1,h.2.2.1⟩⟩
    · exact ⟨h.2.1, Or.inr ⟨h.1,h.2.2.1⟩⟩
    · exact ⟨h.2.1, Or.inr ⟨h.1,h.2.2.1⟩⟩
    · exact ⟨h.2.1, Or.inr ⟨h.1,h.2.2.1⟩⟩
  have upper := (supply pairs.1 pairs.2).1
  obtain ⟨hin, _, hnd, f, cf, run, col⟩ := unpack_valid p hv
  have lower := CutwidthM1.cutwidth_tier16_ge_20 p hin hnd run col
  omega

/-- A pivot observation can charge the suffix of this very program. -/
theorem cost_449_of_suffix_high_reads (p : Program) (hv : ValidMatmul4x4 p)
    (pre post : List Inst) (hops : p.ops = pre ++ post)
    (high : 11 ≤ Pigeonhole.countGt 25 (CutwidthM1.allSrcs post) + exitReadsAbove 25 p) :
    449 ≤ p.cost := by
  apply cost_449_of_extra_read p hv
  unfold opsReadsAbove
  rw [hops, Pigeonhole.sumList_append, CutwidthM1.sumList_ops_eq_countGt_allSrcs,
    CutwidthM1.sumList_ops_eq_countGt_allSrcs]
  omega

/-- A charged window between two width-35 cuts of this program
forces an eleventh read above address 25. -/
theorem cost_449_of_high_corridor (p : Program) (hv : ValidMatmul4x4 p)
    (pre mid tail : List Inst) (hops : p.ops = pre ++ (mid ++ tail))
    {m n f : Mem} {c cn cf : Nat}
    (runMid : runOps m c mid = some (n,cn)) (runTail : runOps n cn tail = some (f,cf))
    (before : 35 ≤ (CutwidthM1.liveTau (mid ++ tail) p.outputs).length)
    (after : 35 ≤ (CutwidthM1.liveTau tail p.outputs).length)
    (charge : (∃ a ∈ CutwidthM1.allSrcs mid, 25 < a) ∨
      (∃ a ∈ mid.map instDst, 25 < a ∧ a ∈ CutwidthM1.liveAt tail p.outputs)) :
    449 ≤ p.cost := by
  obtain ⟨_, _, _, _, _, _, col⟩ := unpack_valid p hv
  have hout := (collectOutputs_props p.outputs col).2.1
  exact cost_449_of_extra_read p hv
    (LifetimeCorridor.lifetime_charge p pre mid tail 25 10 hops runMid runTail hout before after charge)

/-- A width-35 suffix and two earlier intermediate-tier reads on its
own trace exclude all four remaining profiles. -/
theorem cost_449_of_intermediate_corridor (p : Program) (hv : ValidMatmul4x4 p)
    (pre mid tail : List Inst) (hops : p.ops = pre ++ (mid ++ tail))
    {m f : Mem} {c cf : Nat} (run : runOps m c tail = some (f,cf))
    (width : 35 ≤ (CutwidthM1.liveTau tail p.outputs).length)
    (reads : 2 ≤ Pigeonhole.countGt 16 (CutwidthM1.allSrcs mid)) : 449 ≤ p.cost := by
  by_contra h
  have cap := intermediate_reads_at_floor p hv (by omega)
  obtain ⟨_, _, _, _, _, _, col⟩ := unpack_valid p hv
  have hout := (collectOutputs_props p.outputs col).2.1
  have reserve := LifetimeCorridor.reserve_and_window p pre mid tail 16 hops run hout
  omega

end Matmul4x4.LowerBound
