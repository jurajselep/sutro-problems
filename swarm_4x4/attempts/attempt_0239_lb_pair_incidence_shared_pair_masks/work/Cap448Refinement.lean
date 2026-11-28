import Matmul4x4.Proofs.Cap448Physical
import Matmul4x4.Proofs.PhysicalFrontierCuts

namespace Matmul4x4.Proofs.Cap448Refinement
open Classical Matmul4x4.Spec Algebra Pigeonhole CharacterRows CharacterIntersection
open Cap448Profiles

def keep (profile : Profile) : Bool :=
  let (p,_,_,_,_,h,_) := profile
  p != 36 || 5 ≤ h

def refined := possibilities.filter keep

theorem refined_length : refined.length=27 := by decide

private theorem shapes : ∀ q ∈ possibilities, q.1=36 →
    q.2.2.1=51 ∨ (q.2.2.1=52 ∧ 1≤q.2.1) := by
  have cert : possibilities.all (fun q => decide (q.1=36 →
    q.2.2.1=51 ∨ (q.2.2.1=52 ∧ 1≤q.2.1)))=true := by decide
  intro q h
  exact of_decide_eq_true (List.all_eq_true.mp cert q h)

/-- Apply the new physical cut to the cap-448 read-count projection. -/
theorem program_profiles (p : Program) (hv : ValidMatmul4x4 p) (cost : p.cost≤448) :
    ∃ (rs : List Row) (ks : List LinVec) (c : Nat),
      rs.map (fun r => (r.u,r.v)) = FourUse.collectEssMulWedgesExact
        (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
      (rs.length,c,ks.length,ContractedEndpointBudget.B rs ks,ContractedEndpointBudget.Z rs ks,
        (AllLeafFailures.high rs ks).length,(AllLeafFailures.near rs ks).length) ∈ refined := by
  obtain ⟨rs,ks,c,hp,nd,he,hk,used,hc,mem⟩ := Cap448Physical.physical_profiles p hv cost
  refine ⟨rs,ks,c,hp,List.mem_filter.mpr ⟨mem,?_⟩⟩
  by_cases rows : rs.length=36
  · have group := shapes _ mem rows
    have h := PhysicalFrontierCuts.major_groups_at_least_five rs ks nd he hk used rows
      (group.imp id fun ⟨d,f⟩ => ⟨d,Nat.le_trans f hc⟩)
    simp [keep,rows,h]
  · simp [keep,rows]

#print axioms program_profiles
#print axioms refined_length
end Matmul4x4.Proofs.Cap448Refinement
