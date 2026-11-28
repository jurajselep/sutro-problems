import Matmul4x4.Proofs.FiveFamilyGraph
import Matmul4x4.Proofs.FiveFamilyCuts
import Matmul4x4.Proofs.LeafEndpointProfile
import Matmul4x4.Proofs.PhysicalFrontierCuts
import Matmul4x4.Proofs.SuccessiveRankCuts
import Matmul4x4.Proofs.TwoFinalCuts
import Matmul4x4.Proofs.OperandEventHall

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

/-- Every ordered pair of permanent output writes admits a partition with
    shape-sensitive rank constraints and one additive linear-read budget. -/
theorem matmul_4x4_two_cut_obligations (p : Program) (hv : ValidMatmul4x4 p)
    (S a b : Nat) (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ 16) :
    ∃ pre middle suffix m n c d, p.ops = pre ++ middle ++ suffix ∧
      runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c) ∧
      runOps m c middle = some (n,d) ∧
      (LoomisWhitney.unwrittenOutIdxs p.outputs (middle ++ suffix)).length = a ∧
      (LoomisWhitney.unwrittenOutIdxs p.outputs suffix).length = b ∧
      let t₀ := LoomisWhitney.unwrittenOutIdxs p.outputs (middle ++ suffix)
      let t₁ := TwoFinalCuts.intervalTargets S p.outputs middle suffix
      let t₂ := TwoFinalCuts.intervalTargets S p.outputs suffix []
      let h₁ := (LoomisWhitney.intervalHybrids S m middle).length
      let h₂ := (LoomisWhitney.intervalHybrids S n suffix).length
      let w₀ := TwoFinalCuts.prefixInputs S p.inputs pre
      let w₁ := (LoomisWhitney.intervalLinears S p.inputs pre middle m).length
      let w₂ := (LoomisWhitney.intervalLinears S p.inputs (pre ++ middle) suffix n).length
      TwoFinalCuts.EntryRank t₀ 0 (S + w₀) ∧
        TwoFinalCuts.EntryRank t₁ h₁ (h₁ + w₁) ∧
        TwoFinalCuts.EntryRank t₂ h₂ (h₂ + w₂) ∧
        w₀ + w₁ + w₂ ≤ SpaceTime.traceCount SpaceTime.isQZero S
          (List.zip p.inputs (symbolicInputs 4)) p.ops ∧
        h₁ + h₂ ≤ 2 * S + SpaceTime.traceCount SpaceTime.isQNonZero S
          (List.zip p.inputs (symbolicInputs 4)) p.ops := by
  obtain ⟨hlen, _, hnd, f, cf, hr, hc⟩ := TierDecomp.unpack_valid p hv
  obtain ⟨pre,middle,suffix,he,hfirst,hsecond⟩ :=
    TwoFinalCuts.split_after_permanent_pair p hr hc ha hab hb
  have hr' := hr
  rw [he, List.append_assoc] at hr'
  obtain ⟨m,c,hpre,hrest⟩ := LoomisWhitney.runOps_append pre (middle ++ suffix) hr'
  obtain ⟨n,d,hmid,hsuf⟩ := LoomisWhitney.runOps_append middle suffix hrest
  obtain ⟨h₀,h₁,h₂⟩ := TwoFinalCuts.disjoint_entry_ranks S pre middle suffix hpre hmid hsuf hc
  refine ⟨pre,middle,suffix,m,n,c,d,he,hpre,hmid,hfirst,hsecond,h₀,h₁,h₂,?_,?_⟩
  · rw [he]
    exact TwoFinalCuts.disjoint_entry_linear_budget S pre middle suffix hlen hnd hpre hmid hsuf
  · have hm := LoomisWhitney.intervalHybrids_le S m middle
    have hn := LoomisWhitney.intervalHybrids_le S n suffix
    have hqm := LoomisWhitney.collectSeg2Hyb_len_le S middle m []
    have hqn := LoomisWhitney.collectSeg2Hyb_len_le S suffix n []
    rw [he, List.append_assoc,
      LoomisWhitney.traceCount_append SpaceTime.isQNonZero S pre (middle ++ suffix) hpre hrest,
      LoomisWhitney.traceCount_append SpaceTime.isQNonZero S middle suffix hmid hsuf]
    omega

end Matmul4x4.LowerBound
