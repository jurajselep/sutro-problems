import Matmul4x4.Proofs.Cap448FamilyGraph
import Matmul4x4.Proofs.Cap448Profiles
import Matmul4x4.Proofs.LeafEndpointProfile
import Matmul4x4.Proofs.PhysicalFrontierCuts
import Matmul4x4.Proofs.TwoMajorEndpointCut

namespace Matmul4x4.Proofs.Cap448Physical
open Classical Matmul4x4.Spec Algebra Pigeonhole CharacterRows CharacterIntersection TaggedAdjacency

open ContractedEndpointBudget

def joinedProfiles : List Cap448Profiles.Profile :=
  [(37,0,48,0,0,4,0), (38,0,46,0,0,3,1), (38,0,46,0,0,3,2), (38,0,46,0,0,4,0)]

private def admits (q : Cap448Profiles.Profile) : Bool :=
  let (p,c,d,b,_,h,u) := q
  decide (¬ Cap448FamilyProgram.Removed p c d ∧
    (h=2 → 224+c≤6*(2*p-d-b)+b+4*((2+b)*u)))

private theorem replay :
    Cap448Profiles.possibilities.all (fun q => decide (admits q = true → q ∈ joinedProfiles)) = true := by
  decide

/-- Four projected states cover every valid program of cost at most 448.
Both endpoint multiplicities, all failures and all characters belong to one physical graph. -/
theorem shallow_profiles (p : Program) (hv : ValidMatmul4x4 p) (budget : Cap448FamilyProgram.shallow p≤387) :
    ∃ (rs : List Row) (ks : List LinVec) (c : Nat),
      rs.map (fun r => (r.u,r.v)) = FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧ ks.Nodup ∧
      (∀ f, selected f rs=omegaMat4 (f16Mat f)) ∧ (∀ r∈rs, r.u∈ks ∧ r.v∈ks) ∧
      (∀ k∈ks,0<ContractedEndpointBudget.degree rs k) ∧ c≤ContractedEndpointBudget.C rs ks ∧
      (rs.length,c,ks.length,ContractedEndpointBudget.B rs ks,ContractedEndpointBudget.Z rs ks,
        (AllLeafFailures.high rs ks).length,(AllLeafFailures.near rs ks).length) ∈ joinedProfiles ∧
      (p.cost≤448 → c = 0 → Cap448FamilyProgram.ResidualSupply p rs.length ks.length) := by
  obtain ⟨rs,ks,c,hp,nd,he,cover,used,hc,family,kept,supply⟩ := Cap448FamilyGraph.shallow_program_graph p hv budget
  refine ⟨rs,ks,c,hp,nd,he,cover,used,hc,?_,supply⟩
  obtain ⟨total,frequent,visibility,failures,tight,leaves⟩ :=
    ContractedEndpointBudget.leaf_profile rs ks nd he cover used c hc
  have masks := PhysicalFrontierCuts.physical_cuts rs ks nd he cover used
  dsimp only at masks
  rw [←PhysicalFrontierCuts.same_high rs ks nd,←PhysicalFrontierCuts.same_near rs ks nd] at masks
  let q : Cap448Profiles.Profile :=
    (rs.length,c,ks.length,B rs ks,Z rs ks,
      (AllLeafFailures.high rs ks).length,(AllLeafFailures.near rs ks).length)
  have census : q ∈ Cap448Profiles.possibilities := by
    apply Cap448Profiles.classify _ _ _ _ _ _ _ _ _ family
    refine ⟨total,frequent,visibility,failures,fun eq => (tight eq).2,leaves,masks.1,masks.2.1,?_⟩
    intro four empty zero
    rcases masks.2.2 four with a|b
    · apply Or.inl
      rw [empty,Nat.mul_zero] at failures
      omega
    · exact Or.inr (b zero empty)
  apply of_decide_eq_true (List.all_eq_true.mp replay q census)
  change decide _ = true
  apply decide_eq_true
  refine ⟨kept,?_⟩
  intro hh
  have cut := TwoMajorEndpointCut.cut_budget rs ks nd he cover used hh
  have n : 2*rs.length-ks.length-B rs ks = N rs ks := by omega
  rw [n]
  omega

theorem physical_profiles (p : Program) (hv : ValidMatmul4x4 p) (cost : p.cost≤448) :
    ∃ (rs : List Row) (ks : List LinVec) (c : Nat),
      rs.map (fun r => (r.u,r.v)) = FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧ ks.Nodup ∧
      (∀ f, selected f rs=omegaMat4 (f16Mat f)) ∧ (∀ r∈rs, r.u∈ks ∧ r.v∈ks) ∧
      (∀ k∈ks,0<ContractedEndpointBudget.degree rs k) ∧ c≤ContractedEndpointBudget.C rs ks ∧
      (rs.length,c,ks.length,ContractedEndpointBudget.B rs ks,ContractedEndpointBudget.Z rs ks,
        (AllLeafFailures.high rs ks).length,(AllLeafFailures.near rs ks).length) ∈ joinedProfiles ∧
      (c = 0 → Cap448FamilyProgram.ResidualSupply p rs.length ks.length) := by
  obtain ⟨rs,ks,c,hp,nd,he,cover,used,hc,prof,supply⟩ :=
    shallow_profiles p hv (Cap448FamilyProgram.shallow_of_cost p hv cost)
  exact ⟨rs,ks,c,hp,nd,he,cover,used,hc,prof,supply cost⟩

#print axioms physical_profiles

end Matmul4x4.Proofs.Cap448Physical
