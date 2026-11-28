import Matmul4x4.Proofs.PhysicalMajorCuts
import Matmul4x4.Proofs.MajorLeafCuts
import Matmul4x4.Proofs.LeafEndpointProfile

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
    by_cases span : Annihilator m
    · obtain ⟨f,hf,ann⟩ := span
      exact Or.inl (one_from_point rs ks nd he hk f hf ann)
    · right
      intro hb hu
      let q := weighted (tags m)
      have empty : (cutChars q).filter (fun f => decide ((active rs f ks).length=33)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro f hf hit
        have pos := weighted_nonzero _ f (List.mem_filter.mp hf).2
        have mem : f ∈ AllLeafFailures.near rs ks :=
          List.mem_filter.mpr ⟨mem_finList f, decide_eq_true ⟨pos,of_decide_eq_true hit⟩⟩
        rw [List.length_eq_zero_iff.mp hu] at mem
        exact List.not_mem_nil mem
      have budget := weighted_near_budget rs ks nd he hk used four span
      change 320≤4*ks.length+5*ContractedEndpointBudget.N rs ks+
        ContractedEndpointBudget.B rs ks+(1+ContractedEndpointBudget.B rs ks)*
          ((cutChars q).filter (fun f => decide ((active rs f ks).length=33))).length at budget
      simp [empty,hb] at budget
      have ndir : ContractedEndpointBudget.N rs ks ≤ ks.length := List.length_filter_le _ _
      omega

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


/-- Two archived cap-448 direction groups have no full-span four-major realization. -/
theorem four_major_groups (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (used : ∀ x∈ks, 0<ContractedEndpointBudget.degree rs x)
    (p : rs.length=36)
    (groups : ks.length=51 ∨ (ks.length=52 ∧ 1≤ContractedEndpointBudget.C rs ks))
    (four : (AllLeafFailures.high rs ks).length=4) : Annihilator (actualMajor rs ks) := by
  classical
  apply Classical.byContradiction
  intro span
  let q := weighted (tags (actualMajor rs ks))
  let B := ContractedEndpointBudget.B rs ks
  let N := ContractedEndpointBudget.N rs ks
  let U := (AllLeafFailures.near rs ks).length
  let near := fun f : Fin 16 => decide (0<f.val ∧ (active rs f ks).length=33)
  let nearCut := (cutChars q).filter (fun f => decide ((active rs f ks).length=33))
  have sub : nearCut.length≤U := by
    have eq : nearCut = (cutChars q).filter near := by
      apply List.filter_congr
      intro f hf
      have pos := weighted_nonzero _ f (List.mem_filter.mp hf).2
      simp [near,pos]
    rw [eq]
    have smaller := (List.filter_sublist (p := fun f : Fin 16 => q.testBit f.val)
      (l := points)).filter near
    simpa only [cutChars,U,AllLeafFailures.near,points_eq_finList] using smaller.length_le
  have cut := weighted_near_budget rs ks nd he hk used four span
  change 320 ≤ 4*ks.length+5*N+B+(1+B)*nearCut.length at cut
  have upper := Nat.mul_le_mul_left (1+B) sub
  have rank : 320 ≤ 4*ks.length+5*N+B+(1+B)*U := by omega
  rcases groups with d|⟨d,hc⟩
  · obtain ⟨endpoints,_,spent,_⟩ := ContractedEndpointBudget.leaf_profile rs ks nd he hk used 0 (Nat.zero_le _)
    change ks.length + N + B = 2*rs.length at endpoints
    change 480+2*(AllLeafFailures.high rs ks).length+U+2*B+0+
      8*ContractedEndpointBudget.Z rs ks ≤ 4*ks.length+8*rs.length at spent
    have cases : B=0 ∨ B=1 ∨ B=2 := by omega
    rcases cases with h|h|h <;> simp only [h,Nat.reduceAdd,Nat.one_mul] at rank <;> omega
  · obtain ⟨endpoints,branch,spent,_⟩ := ContractedEndpointBudget.leaf_profile rs ks nd he hk used 1 hc
    change ks.length + N + B = 2*rs.length at endpoints
    change 2*1≤B at branch
    change 480+2*(AllLeafFailures.high rs ks).length+U+2*B+1+
      8*ContractedEndpointBudget.Z rs ks ≤ 4*ks.length+8*rs.length at spent
    have cases : B=2 ∨ B=3 := by omega
    rcases cases with h|h <;> simp only [h,Nat.reduceAdd] at rank <;> omega

end Matmul4x4.Proofs.PhysicalFrontierCuts
