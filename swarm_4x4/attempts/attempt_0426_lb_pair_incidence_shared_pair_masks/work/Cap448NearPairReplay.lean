import Matmul4x4.Proofs.Cap448Physical
import Matmul4x4.Proofs.TightNearPair

namespace Matmul4x4.Proofs.Cap448NearPairReplay
open Classical Matmul4x4.Spec Algebra CharacterRows CharacterIntersection
open Cap448Profiles

def rejected : Profile := (40,2,44,4,0,2,2)

def refined := possibilities.filter (· != rejected)

theorem refined_length : refined.length = 44 := by decide

theorem program_profiles (p : Program) (hv : ValidMatmul4x4 p) (cost : p.cost≤448) :
    ∃ (rs : List Row) (ks : List LinVec) (c : Nat),
      rs.map (fun r => (r.u,r.v)) = FourUse.collectEssMulWedgesExact
        (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
      (rs.length,c,ks.length,ContractedEndpointBudget.B rs ks,ContractedEndpointBudget.Z rs ks,
        (AllLeafFailures.high rs ks).length,(AllLeafFailures.near rs ks).length) ∈ refined := by
  obtain ⟨rs,ks,c,hp,nd,he,hk,used,hc,mem⟩ := Cap448Physical.physical_profiles p hv cost
  refine ⟨rs,ks,c,hp,List.mem_filter.mpr ⟨mem,?_⟩⟩
  apply bne_iff_ne.mpr
  intro equal
  have count : rs.length = 40 := congrArg Prod.fst equal
  have freq : c = 2 := congrArg (fun q : Profile => q.2.1) equal
  have dirs : ks.length = 44 := congrArg (fun q : Profile => q.2.2.1) equal
  have majors : (AllLeafFailures.high rs ks).length=2 :=
    congrArg (fun q : Profile => q.2.2.2.2.2.1) equal
  have nears : (AllLeafFailures.near rs ks).length=2 :=
    congrArg (fun q : Profile => q.2.2.2.2.2.2) equal
  exact TightNearPair.impossible rs ks nd he hk used count dirs (freq ▸ hc) majors nears

#print axioms program_profiles
#print axioms refined_length
end Matmul4x4.Proofs.Cap448NearPairReplay
