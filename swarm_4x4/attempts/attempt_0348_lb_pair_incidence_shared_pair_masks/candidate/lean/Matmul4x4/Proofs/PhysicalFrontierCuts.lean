import Matmul4x4.Proofs.PhysicalMajorCuts
import Matmul4x4.Proofs.MajorLeafCuts

namespace Matmul4x4.Proofs.PhysicalFrontierCuts
open Matmul4x4.Spec Pigeonhole Algebra CharacterRows CharacterIntersection TaggedAdjacency
open MajorLeafCatalogue MajorLeafCuts PhysicalMajorCuts
variable [DecidableEq LinVec]

theorem zero_active (rs : List Row) (ks : List LinVec) (nd : ks.Nodup) : active rs 0 ks=[] := by
  rw [active,GlobalEndpointBudget.active_filter ks _ nd]
  apply List.filter_eq_nil_iff.mpr
  intro x _
  have off : ∀ t : Fin 16, charBit 0 t=false := by decide
  simp [off]

theorem same_high (rs : List Row) (ks : List LinVec) (nd : ks.Nodup) :
    AllLeafFailures.high rs ks =
      GlobalEndpointBudget.major (fun f => (active rs f ks).length) := by
  apply List.filter_congr
  intro f _
  by_cases z : f=0
  · subst f; simp [zero_active rs ks nd]
  · have h : 0<f.val := Nat.pos_of_ne_zero (fun e => z (Fin.ext e))
    simp [h]

theorem same_near (rs : List Row) (ks : List LinVec) (nd : ks.Nodup) :
    AllLeafFailures.near rs ks =
      GlobalEndpointBudget.near (fun f => (active rs f ks).length) := by
  apply List.filter_congr
  intro f _
  by_cases z : f=0
  · subst f; simp [zero_active rs ks nd]
  · have h : 0<f.val := Nat.pos_of_ne_zero (fun e => z (Fin.ext e))
    simp [h]

/-- The two-, three-, and four-high restrictions on actual contracted program data.
The four-high disjunction expresses precisely the distinction between an annihilator
and a ten-character weighted cut on the degree-one/two stars. -/
theorem physical_cuts (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (used : ∀ x∈ks, 0<ContractedEndpointBudget.degree rs x) :
    let sz := fun f => (active rs f ks).length
    let H := (GlobalEndpointBudget.major sz).length
    let U := GlobalEndpointBudget.near sz
    let N := ContractedEndpointBudget.N rs ks
    let F := sumList (AllLeafFailures.misses rs ks) U
    (H=2 → 224≤7*N+4*F) ∧ (H=3 → 32≤N+F) ∧
    (H=4 → (32≤N+F) ∨
      (ContractedEndpointBudget.B rs ks=0 → U.length=0 → 320≤4*(ks.length-N)+9*N)) := by
  dsimp only
  rw [←same_high rs ks nd,←same_near rs ks nd]
  let m := actualMajor rs ks
  have size := actual_size rs ks
  have zero := actual_zero rs ks
  constructor
  · intro two
    obtain ⟨q,hq,ann,bound⟩ := two_cut m zero (size.trans two)
    exact two_from_mask rs ks nd he hk q hq ann bound
  constructor
  · intro three
    obtain ⟨f,hf,ann⟩ := three_cut m zero (size.trans three)
    exact one_from_point rs ks nd he hk f hf ann
  · intro four
    rcases four_cut m zero (size.trans four) with ⟨f,hf,ann⟩|⟨_,form⟩
    · exact Or.inl (one_from_point rs ks nd he hk f hf ann)
    · right
      intro hb hu
      exact weighted_budget rs ks nd he hk used hb hu (weighted (tags m)) form.1
        (weighted_nonzero _) (fun t ht => form.2.1 t ((actual_eligible rs ks t).2 ht)) form.2.2

theorem program_cuts (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ rs : List Row, rs.map (fun r => (r.u,r.v)) =
      FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
      (∀ f, selected f rs=omegaMat4 (f16Mat f)) ∧
      ∀ ks : List LinVec, ks.Nodup → (∀ r∈rs, r.u∈ks ∧ r.v∈ks) →
      (∀ x∈ks, 0<ContractedEndpointBudget.degree rs x) →
      let sz := fun f => (active rs f ks).length
      let H := (GlobalEndpointBudget.major sz).length
      let U := GlobalEndpointBudget.near sz
      let N := ContractedEndpointBudget.N rs ks
      let F := sumList (AllLeafFailures.misses rs ks) U
      (H=2 → 224≤7*N+4*F) ∧ (H=3 → 32≤N+F) ∧
      (H=4 → (32≤N+F) ∨
        (ContractedEndpointBudget.B rs ks=0 → U.length=0 → 320≤4*(ks.length-N)+9*N)) := by
  obtain ⟨rs,hp,he,_⟩ := AllLeafFailures.program_double_count p hv
  exact ⟨rs,hp,he,fun ks nd hk used => physical_cuts rs ks nd he hk used⟩

end Matmul4x4.Proofs.PhysicalFrontierCuts
