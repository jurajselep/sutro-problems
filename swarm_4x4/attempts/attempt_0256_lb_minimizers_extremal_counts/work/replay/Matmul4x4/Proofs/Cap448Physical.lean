import Matmul4x4.Proofs.Cap448FamilyGraph
import Matmul4x4.Proofs.Cap448Profiles
import Matmul4x4.Proofs.LeafEndpointProfile
import Matmul4x4.Proofs.PhysicalFrontierCuts

namespace Matmul4x4.Proofs.Cap448Physical
open Classical Matmul4x4.Spec Algebra Pigeonhole CharacterRows CharacterIntersection TaggedAdjacency

/-- Forty-five projected states cover every valid program of cost at most 448.
Both endpoint multiplicities, all failures and all characters belong to one physical graph. -/
theorem physical_profiles (p : Program) (hv : ValidMatmul4x4 p) (cost : p.cost≤448) :
    ∃ (rs : List Row) (ks : List LinVec) (c : Nat),
      rs.map (fun r => (r.u,r.v)) = FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧ ks.Nodup ∧
      (∀ f, selected f rs=omegaMat4 (f16Mat f)) ∧ (∀ r∈rs, r.u∈ks ∧ r.v∈ks) ∧
      (∀ k∈ks,0<ContractedEndpointBudget.degree rs k) ∧ c≤ContractedEndpointBudget.C rs ks ∧
      (rs.length,c,ks.length,ContractedEndpointBudget.B rs ks,ContractedEndpointBudget.Z rs ks,
        (AllLeafFailures.high rs ks).length,(AllLeafFailures.near rs ks).length) ∈ Cap448Profiles.possibilities := by
  obtain ⟨rs,ks,c,hp,nd,he,cover,used,hc,family⟩ := Cap448FamilyGraph.program_graph p hv cost
  refine ⟨rs,ks,c,hp,nd,he,cover,used,hc,?_⟩
  obtain ⟨total,frequent,visibility,failures,tight,leaves⟩ :=
    ContractedEndpointBudget.leaf_profile rs ks nd he cover used c hc
  have masks := PhysicalFrontierCuts.physical_cuts rs ks nd he cover used
  dsimp only at masks
  rw [←PhysicalFrontierCuts.same_high rs ks nd,←PhysicalFrontierCuts.same_near rs ks nd] at masks
  apply Cap448Profiles.classify _ _ _ _ _ _ _ _ _ family
  refine ⟨total,frequent,visibility,failures,fun eq => (tight eq).2,leaves,masks.1,masks.2.1,?_⟩
  intro four empty zero
  rcases masks.2.2 four with a|b
  · apply Or.inl
    rw [empty,Nat.mul_zero] at failures
    omega
  · exact Or.inr (b zero empty)

end Matmul4x4.Proofs.Cap448Physical
