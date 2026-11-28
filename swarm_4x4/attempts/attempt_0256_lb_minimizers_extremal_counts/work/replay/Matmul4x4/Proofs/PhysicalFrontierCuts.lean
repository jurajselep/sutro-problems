import Matmul4x4.Proofs.PhysicalMajorCuts
import Matmul4x4.Proofs.MajorLeafCuts
import Matmul4x4.Proofs.LeafEndpointProfile

namespace Matmul4x4.Proofs.PhysicalFrontierCuts
open Matmul4x4.Spec Pigeonhole Algebra CharacterRows CharacterIntersection TaggedAdjacency
open MajorLeafCatalogue MajorLeafCuts MajorLeafTables PhysicalMajorCuts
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

private theorem cut_near_le (rs : List Row) (ks : List LinVec) (q : Nat)
    (qpos : ∀ f : Fin 16, q.testBit f.val=true → 0<f.val) :
    ((cutChars q).filter (fun f => decide ((active rs f ks).length=33))).length
      ≤ (AllLeafFailures.near rs ks).length := by
  let near := fun f : Fin 16 => decide (0<f.val ∧ (active rs f ks).length=33)
  have eq : (cutChars q).filter (fun f => decide ((active rs f ks).length=33)) =
      (cutChars q).filter near := by
    apply List.filter_congr
    intro f hf
    have pos := qpos f (List.mem_filter.mp hf).2
    simp [near,pos]
  rw [eq]
  have sub := (List.filter_sublist (p := fun f : Fin 16 => q.testBit f.val)
    (l := points)).filter near
  simpa only [cutChars,AllLeafFailures.near,points_eq_finList] using sub.length_le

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
  let nearCut := (cutChars q).filter (fun f => decide ((active rs f ks).length=33))
  have sub : nearCut.length≤U := cut_near_le rs ks q (weighted_nonzero _)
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

/-- Neither four-major branch can realize these two 36-product groups. -/
theorem four_major_groups_impossible (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (used : ∀ x∈ks, 0<ContractedEndpointBudget.degree rs x)
    (p : rs.length=36)
    (groups : ks.length=51 ∨ (ks.length=52 ∧ 1≤ContractedEndpointBudget.C rs ks))
    (four : (AllLeafFailures.high rs ks).length=4) : False := by
  classical
  obtain ⟨f,hf,dark⟩ := four_major_groups rs ks nd he hk used p groups four
  have demand := one_from_point rs ks nd he hk f hf dark
  let N := ContractedEndpointBudget.N rs ks
  let B := ContractedEndpointBudget.B rs ks
  let U := (AllLeafFailures.near rs ks).length
  let F := sumList (AllLeafFailures.misses rs ks) (AllLeafFailures.near rs ks)
  change 32 ≤ N+F at demand
  rcases groups with d|⟨d,hc⟩
  · obtain ⟨endpoints,_,spent,capacity,_,_⟩ :=
      ContractedEndpointBudget.leaf_profile rs ks nd he hk used 0 (Nat.zero_le _)
    change ks.length+N+B=2*rs.length at endpoints
    change 480+2*(AllLeafFailures.high rs ks).length+U+2*B+0+
      8*ContractedEndpointBudget.Z rs ks ≤ 4*ks.length+8*rs.length at spent
    change F ≤ (2+B)*U at capacity
    have cases : B=0 ∨ B=1 ∨ B=2 := by omega
    rcases cases with h|h|h <;> simp only [h,Nat.reduceAdd] at capacity <;> omega
  · obtain ⟨endpoints,branch,spent,capacity,_,_⟩ :=
      ContractedEndpointBudget.leaf_profile rs ks nd he hk used 1 hc
    change ks.length+N+B=2*rs.length at endpoints
    change 2*1≤B at branch
    change 480+2*(AllLeafFailures.high rs ks).length+U+2*B+1+
      8*ContractedEndpointBudget.Z rs ks ≤ 4*ks.length+8*rs.length at spent
    change F ≤ (2+B)*U at capacity
    have cases : B=2 ∨ B=3 := by omega
    rcases cases with h|h <;> simp only [h,Nat.reduceAdd] at capacity <;> omega

/-- The singleton-annihilator masks admit a disjoint ten-character cut.
The other three-major masks have seven or fifteen annihilators. -/
theorem three_major_group_cut (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (used : ∀ x∈ks, 0<ContractedEndpointBudget.degree rs x)
    (three : (AllLeafFailures.high rs ks).length=3) :
    let N := ContractedEndpointBudget.N rs ks
    let B := ContractedEndpointBudget.B rs ks
    let U := (AllLeafFailures.near rs ks).length
    let F := sumList (AllLeafFailures.misses rs ks) (AllLeafFailures.near rs ks)
    (224 ≤ 7*N+4*F) ∨ (480 ≤ 15*N+8*F) ∨
      (320 ≤ 4*ks.length+5*N+B+(1+B)*U) := by
  classical
  let m := actualMajor rs ks
  let q := orthogonal (tags m)
  have size : MajorLeafCatalogue.size m=3 := (actual_size rs ks).trans three
  have zero : m.q0.val % 2 = 0 := by
    have z := actual_zero rs ks
    change m.q0.val.testBit 0=false at z
    rw [Nat.testBit_zero] at z
    simp only [decide_eq_false_iff_not] at z
    omega
  have cert := MajorLeafCensus.checked m
  simp [MajorLeafCensus.census,zero,size] at cert
  have sizes : pop q=1 ∨ pop q=7 ∨ pop q=15 := by
    rcases cert.1 with (h|h)|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have qnz : pop q ≠ 0 := by rcases sizes with h|h|h <;> omega
  have bound (t : Fin 16) : 2*pop (q &&& seen t) ≤ pop q+1 := by
    have rhs := cert.2
    have z : pop (orthogonal (tags m)) ≠ 0 := qnz
    simp [z] at rhs
    exact rhs t (all_points t)
  have budget (K : Nat) (hits : ∀ t : Fin 16, pop (q &&& seen t) ≤ K) :=
    AnnihilatorLeafBudget.annihilator_budget rs ks (cutChars q) K he hk
      (fun f hf => (orthogonal_spec _ _ (List.mem_filter.mp hf).2).1)
      (fun f hf t ht => (orthogonal_spec _ _ (List.mem_filter.mp hf).2).2 t ((actual_eligible rs ks t).2 ht))
      (fun t _ _ => (cut_hits q t) ▸ hits t)
  rcases sizes with one|seven|fifteen
  · right; right
    obtain ⟨w,n,pos,dark,leaf,pair⟩ := MajorLeafFailureWeights.three_singleton_cut m
      (actual_zero rs ks) size one
    have rank := ten_cut_near_budget rs ks nd he hk used w n pos dark leaf pair
    dsimp only at rank ⊢
    exact Nat.le_trans rank (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (cut_near_le rs ks w pos)) _)
  · left
    simpa only [cut_size,seven,same_nonleaves rs ks nd] using
      budget 4 (fun t => by have h := bound t; omega)
  · right; left
    simpa only [cut_size,fifteen,same_nonleaves rs ks nd] using
      budget 8 (fun t => by have h := bound t; omega)

/-- Apply the cut at the two 36-product endpoint profiles with three major characters. -/
theorem three_major_groups_impossible (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (used : ∀ x∈ks, 0<ContractedEndpointBudget.degree rs x)
    (p : rs.length=36)
    (groups : ks.length=51 ∨ (ks.length=52 ∧ 1≤ContractedEndpointBudget.C rs ks))
    (three : (AllLeafFailures.high rs ks).length=3) : False := by
  classical
  let N := ContractedEndpointBudget.N rs ks
  let B := ContractedEndpointBudget.B rs ks
  let U := (AllLeafFailures.near rs ks).length
  let F := sumList (AllLeafFailures.misses rs ks) (AllLeafFailures.near rs ks)
  have cut := three_major_group_cut rs ks nd he hk used three
  change (224≤7*N+4*F) ∨ (480≤15*N+8*F) ∨
    (320≤4*ks.length+5*N+B+(1+B)*U) at cut
  rcases groups with d|⟨d,hc⟩
  · obtain ⟨endpoints,_,spent,capacity,_,_⟩ :=
      ContractedEndpointBudget.leaf_profile rs ks nd he hk used 0 (Nat.zero_le _)
    change ks.length+N+B=2*rs.length at endpoints
    change 480+2*(AllLeafFailures.high rs ks).length+U+2*B+0+
      8*ContractedEndpointBudget.Z rs ks ≤ 4*ks.length+8*rs.length at spent
    change F ≤ (2+B)*U at capacity
    have cases : B=0 ∨ B=1 ∨ B=2 ∨ B=3 := by omega
    rcases cases with h|h|h|h <;>
      simp only [h,Nat.reduceAdd,Nat.one_mul] at capacity cut <;> omega
  · obtain ⟨endpoints,branch,spent,capacity,_,_⟩ :=
      ContractedEndpointBudget.leaf_profile rs ks nd he hk used 1 hc
    change ks.length+N+B=2*rs.length at endpoints
    change 2*1≤B at branch
    change 480+2*(AllLeafFailures.high rs ks).length+U+2*B+1+
      8*ContractedEndpointBudget.Z rs ks ≤ 4*ks.length+8*rs.length at spent
    change F ≤ (2+B)*U at capacity
    have cases : B=2 ∨ B=3 ∨ B=4 := by omega
    rcases cases with h|h|h <;>
      simp only [h,Nat.reduceAdd] at capacity cut <;> omega

/-- On a 36-product cover in either target group, at least five of the
fifteen nonzero characters must have support of size at least 34. -/
theorem major_groups_at_least_five (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (used : ∀ x∈ks, 0<ContractedEndpointBudget.degree rs x)
    (p : rs.length=36)
    (groups : ks.length=51 ∨ (ks.length=52 ∧ 1≤ContractedEndpointBudget.C rs ks)) :
    5 ≤ (AllLeafFailures.high rs ks).length := by
  classical
  let H := (AllLeafFailures.high rs ks).length
  let N := ContractedEndpointBudget.N rs ks
  let B := ContractedEndpointBudget.B rs ks
  let U := (AllLeafFailures.near rs ks).length
  let Z := ContractedEndpointBudget.Z rs ks
  let F := sumList (AllLeafFailures.misses rs ks) (AllLeafFailures.near rs ks)
  change 5≤H
  apply Classical.byContradiction
  intro nh
  by_cases four : H=4
  · exact four_major_groups_impossible rs ks nd he hk used p groups four
  by_cases three : H=3
  · exact three_major_groups_impossible rs ks nd he hk used p groups three
  have low : H=0 ∨ H=1 ∨ H=2 := by omega
  have cuts := (physical_cuts rs ks nd he hk used).1
  rw [←same_high rs ks nd,←same_near rs ks nd] at cuts
  change H=2 → 224≤7*N+4*F at cuts
  have data (c : Nat) (hc : c≤ContractedEndpointBudget.C rs ks) :
      ks.length+N+B=2*rs.length ∧ 2*c≤B ∧
      480+2*H+U+2*B+c+8*Z≤4*ks.length+8*rs.length ∧ F≤(2+B)*U ∧
      (480+2*H+U+2*B+c+8*Z=4*ks.length+8*rs.length →
        0<U → F+c*(U-1)≤(2+B)*U) ∧
      (ks.length-N-Z)*(2-H)≤F := by
    obtain ⟨e,b,s,f,t,l⟩ := ContractedEndpointBudget.leaf_profile rs ks nd he hk used c hc
    exact ⟨e,b,s,f,fun eq => (t eq).2,l⟩
  rcases groups with d|⟨d,hc⟩
  · obtain ⟨e,_,s,f,_,l⟩ := data 0 (Nat.zero_le _)
    have bs : B=0 ∨ B=1 ∨ B=2 ∨ B=3 ∨ B=4 ∨ B=5 ∨ B=6 := by omega
    rcases low with h|h|h
    · rcases bs with b|b|b|b|b|b|b <;>
        simp only [b,h,Nat.reduceSub,Nat.reduceAdd,Nat.mul_succ,Nat.mul_zero] at f l <;> omega
    · rcases bs with b|b|b|b|b|b|b <;>
        simp only [b,h,Nat.reduceSub,Nat.reduceAdd,Nat.mul_one] at f l <;> omega
    · have rank := cuts h
      rcases bs with b|b|b|b|b|b|b <;> simp only [b,Nat.reduceAdd] at f <;> omega
  · obtain ⟨e,branch,s,f,t,l⟩ := data 1 hc
    have bs : B=2 ∨ B=3 ∨ B=4 ∨ B=5 ∨ B=6 ∨ B=7 := by omega
    rcases low with h|h|h
    · rcases bs with b|b|b|b|b|b <;>
        simp only [b,h,Nat.reduceSub,Nat.reduceAdd,Nat.mul_succ,Nat.mul_zero] at f l <;> omega
    · rcases bs with b|b|b|b|b|b <;>
        simp only [b,h,Nat.reduceSub,Nat.reduceAdd,Nat.mul_one] at f l t
      · by_cases tight : U=9
        · have fine := t (by omega) (by omega)
          omega
        · omega
      · by_cases tight : U=7
        · have fine := t (by omega) (by omega)
          omega
        · omega
      all_goals omega
    · have rank := cuts h
      rcases bs with b|b|b|b|b|b <;> simp only [b,Nat.reduceAdd] at f t
      · by_cases tight : U=7
        · have fine := t (by omega) (by omega)
          omega
        · omega
      all_goals omega

end Matmul4x4.Proofs.PhysicalFrontierCuts
