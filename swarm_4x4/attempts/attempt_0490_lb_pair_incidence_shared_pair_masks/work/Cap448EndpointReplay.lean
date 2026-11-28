import Matmul4x4.Proofs.Cap448Physical
import Matmul4x4.Proofs.TwoMajorEndpointCut

namespace Matmul4x4.Proofs.Cap448EndpointReplay
open Classical Matmul4x4.Spec Pigeonhole Algebra CharacterRows CharacterIntersection
open Cap448Profiles

def reject (q : Profile) : Bool :=
  let (p,c,d,_,_,h,u) := q
  decide (p=40 ∧ c=2 ∧ d=44 ∧ h=2 ∧ u≤1)

def refined := possibilities.filter (fun q => !reject q)

theorem refined_length : refined.length = 43 := by decide

theorem program_profiles (p : Program) (hv : ValidMatmul4x4 p) (cost : p.cost≤448) :
    ∃ (rs : List Row) (ks : List LinVec) (c : Nat),
      rs.map (fun r => (r.u,r.v)) = FourUse.collectEssMulWedgesExact
        (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
      (rs.length,c,ks.length,ContractedEndpointBudget.B rs ks,ContractedEndpointBudget.Z rs ks,
        (AllLeafFailures.high rs ks).length,(AllLeafFailures.near rs ks).length) ∈ refined := by
  obtain ⟨rs,ks,c,hp,nd,he,hk,used,hc,mem⟩ := Cap448Physical.physical_profiles p hv cost
  refine ⟨rs,ks,c,hp,List.mem_filter.mpr ⟨mem,?_⟩⟩
  simp only [reject,Bool.not_eq_true',decide_eq_false_iff_not]
  rintro ⟨products,freq,dirs,majors,nears⟩
  exact TwoMajorEndpointCut.low_near_impossible rs ks nd he hk used products dirs (freq ▸ hc) majors nears

#print axioms program_profiles
#print axioms refined_length
end Matmul4x4.Proofs.Cap448EndpointReplay
