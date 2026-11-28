import Matmul4x4.Proofs.SharedImageComponents
import Matmul4x4.Proofs.FiniteEventResidency
import Matmul4x4.Proofs.JointOperandWindows
import Matmul4x4.Proofs.ResidualDual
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

open Algebra Pigeonhole CharacterRows CharacterIntersection TaggedAdjacency SharedImageLeaf

/-- A character whose selected adjacency image can be coded in 32 bits. -/
def HasImageCode (rs : List Row) (ks : List LinVec) (f : Fin 16) : Prop :=
  let as := active rs f ks
  let A := adjacency as f rs
  ∃ code : Cube as.length → Cube 32,
    ∀ a b, code (act A a) = code (act A b) → act A a = act A b

/-- The graph in the cap-448 census is the same ordered exact product list
to which the shared image exclusion applies. -/
theorem cap448_image_obstruction (p : Program) (hv : ValidMatmul4x4 p) (cap : p.cost ≤ 448) :
    ∃ (rs : List Row) (ks : List LinVec) (c : Nat),
      rs.map (fun r => (r.u,r.v)) =
        FourUse.collectEssMulWedgesExact (p.inputs.zip (symbolicInputs 4)) p.ops p.outputs ∧
      (∀ f, selected f rs = omegaMat4 (f16Mat f)) ∧
      (rs.length,c,ks.length,ContractedEndpointBudget.B rs ks,ContractedEndpointBudget.Z rs ks,
        (AllLeafFailures.high rs ks).length,(AllLeafFailures.near rs ks).length) ∈
          Cap448Physical.joinedProfiles ∧
      ∃ f : Fin 16, 0 < f.val ∧ ¬ HasImageCode rs ks f := by
  obtain ⟨rs, ks, c, tagOrder, nd, expansion, cover, used, _, profiles⟩ :=
    Cap448Physical.physical_profiles p hv cap
  refine ⟨rs, ks, c, tagOrder, expansion, profiles, ?_⟩
  apply Classical.byContradiction
  intro impossible
  have codes (f : Fin 16) (hf : 0 < f.val) : HasImageCode rs ks f := by
    apply Classical.byContradiction
    intro missing
    exact impossible ⟨f,hf,missing⟩
  apply SharedImageComponents.exclude_rank32_profiles rs ks nd expansion cover used codes
  simp only [Cap448Physical.joinedProfiles, List.mem_cons, List.not_mem_nil, or_false] at profiles
  rcases profiles with h | h | h | h
  · exact Or.inr (Or.inl ⟨congrArg Prod.fst h, congrArg (fun q => q.2.2.1) h⟩)
  all_goals exact Or.inr (Or.inr (Or.inl
    ⟨congrArg Prod.fst h, Or.inl (congrArg (fun q => q.2.2.1) h)⟩))

open FourUse CutwidthM1

/-- The last full pure-read suffix of a floor-cost program has 35 incoming
live addresses. Its prefix consumes none of the ten reads above address 25. -/
theorem cap448_live_cut (p : Program) (hv : ValidMatmul4x4 p) (cap : p.cost ≤ 448) :
    ∃ pre i tail m c next c',
      p.ops = pre ++ i :: tail ∧
      runOps (p.inputs.zip (symbolicInputs 4)) 0 pre = some (m,c) ∧
      stepInst m c i = some (next,c') ∧
      (∀ u, InSpan linXorMod (SuffixTrace.pureReads m (i :: tail)) (unitVec u)) ∧
      (∃ u, ¬ InSpan linXorMod (SuffixTrace.pureReads next tail) (unitVec u)) ∧
      (liveTau (i :: tail) p.outputs).length = 35 ∧ countGt 25 (allSrcs pre) = 0 := by
  obtain ⟨pre,i,tail,m,c,next,c',f,cf,hp,hr,hs,ht,hfull,hmiss,live⟩ :=
    RankLossResult.rank_loss_live p hv
  have suffix : runOps m c (i :: tail) = some (f,cf) := by
    simpa only [runOps,hs] using ht
  obtain ⟨_,_,_,_,_,_,hcol⟩ := unpack_valid p hv
  have positive := (collectOutputs_props p.outputs hcol).2.1
  have charged := suffix_exit_reads_ge 25 p (i :: tail) suffix positive
  have split : opsReadsAbove 25 p =
      countGt 25 (allSrcs pre) + countGt 25 (allSrcs (i :: tail)) := by
    simp only [opsReadsAbove, hp, sumList_append, sumList_ops_eq_countGt_allSrcs]
  have budget := high_reads_at_floor p hv cap
  exact ⟨pre,i,tail,m,c,next,c',hp,hr,hs,hfull,hmiss,by omega,by omega⟩

/-- Both the ordered trace and its tagged product graph are drawn from one program.
The ten expensive reads include all operand occurrences and exits. -/
theorem cap448_trace_and_image (p : Program) (hv : ValidMatmul4x4 p) (cap : p.cost ≤ 448) :
    (∃ terminal finalSet,
      FiniteEventResidency.Trace p.outputs
        (FiniteEventResidency.project (p.inputs.zip (symbolicInputs 4)) []) p.ops
        (FiniteEventResidency.project terminal finalSet) ∧
      ∀ a ∈ p.outputs, a ∈ finalSet ∧
        (FiniteEventResidency.project terminal finalSet).cells a = some 4) ∧
    (∃ pre i tail m c next c',
      p.ops = pre ++ i :: tail ∧
      runOps (p.inputs.zip (symbolicInputs 4)) 0 pre = some (m,c) ∧
      stepInst m c i = some (next,c') ∧
      (∀ u, InSpan linXorMod (SuffixTrace.pureReads m (i :: tail)) (unitVec u)) ∧
      (∃ u, ¬ InSpan linXorMod (SuffixTrace.pureReads next tail) (unitVec u)) ∧
      (liveTau (i :: tail) p.outputs).length = 35 ∧ countGt 25 (allSrcs pre) = 0) ∧
    (∃ (rs : List Row) (ks : List LinVec) (c : Nat),
      rs.map (fun r => (r.u,r.v)) =
        FourUse.collectEssMulWedgesExact (p.inputs.zip (symbolicInputs 4)) p.ops p.outputs ∧
      (∀ f, selected f rs = omegaMat4 (f16Mat f)) ∧
      (rs.length,c,ks.length,ContractedEndpointBudget.B rs ks,ContractedEndpointBudget.Z rs ks,
        (AllLeafFailures.high rs ks).length,(AllLeafFailures.near rs ks).length) ∈
          Cap448Physical.joinedProfiles ∧
      ∃ f : Fin 16, 0 < f.val ∧ ¬ HasImageCode rs ks f) :=
  ⟨FiniteEventResidency.program_trace p hv, cap448_live_cut p hv cap,
    cap448_image_obstruction p hv cap⟩

end Matmul4x4.LowerBound
