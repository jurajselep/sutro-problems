import Matmul4x4.Proofs.CommonImageIntersection
import Matmul4x4.Proofs.Cap448Physical

namespace Matmul4x4.Proofs.CommonImageFrontier
open Classical Matmul4x4.Spec Pigeonhole Algebra CharacterRows CharacterIntersection
open TaggedAdjacency InverseLeaf PhysicalMajorCuts MajorLeafCatalogue MajorLeafTables MajorLeafCuts
open MajorLeafWeights GlobalEndpointBudget

private theorem swap {α β : Type} (xs : List α) (ys : List β) (g : α → β → Nat) :
    sumList (fun y => sumList (fun x => g x y) xs) ys =
      sumList (fun x => sumList (g x) ys) xs := by
  induction xs with
  | nil => simp [sumList_const]
  | cons x xs ih => simp only [sumList_cons, sumList_add, ih]

private theorem b2n_nat (b : Bool) : b2n b = b.toNat := by cases b <;> rfl

/-- Count rank demand on the seven annihilating characters. Bivalent
vertices see at most six. Each branch is charged by its excess degree,
and a visible leaf on this cut consumes an actual near failure. -/
theorem two_major_cut (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs = omegaMat4 (f16Mat f))
    (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (used : ∀ x∈ks, 0<ContractedEndpointBudget.degree rs x)
    (major : (AllLeafFailures.high rs ks).length=2) :
    224 ≤ 6*ContractedEndpointBudget.N rs ks + ContractedEndpointBudget.B rs ks +
      4*sumList (AllLeafFailures.misses rs ks) (AllLeafFailures.near rs ks) := by
  obtain ⟨q,hq,dark,cap⟩ := two_cut (actualMajor rs ks) (actual_zero rs ks)
    ((actual_size rs ks).trans major)
  let cut := cutChars q
  let bad := AnnihilatorLeafBudget.incompatible rs ks
  let lit := fun x f => b2n ((tags rs x).any (charBit f))
  let extra := fun x => ContractedEndpointBudget.degree rs x - 2
  let nonleaf := fun x => b2n (decide (2 ≤ ContractedEndpointBudget.degree rs x))
  let charge := fun x => b2n (decide (x∈bad))
  have cutLen : cut.length = 7 := (cut_size q).trans hq
  have on (f : Fin 16) (hf : f ∈ cut) : q.testBit f.val = true := (List.mem_filter.mp hf).2
  have singleton_cap (t : Fin 16) : sumList (fun f => b2n (charBit f t)) cut ≤ 4 := by
    rw [count_indicator,show cut = cutChars q from rfl, cut_hits]
    exact cap t
  have rank (f : Fin 16) (hf : f∈cut) : 32 ≤ sumList (fun x => lit x f) ks := by
    obtain ⟨_,ab,ba⟩ := f16Mat_invertible f (dark f (on f hf)).1
    have r := invertible_mat4_imDim_32 ab ba (active rs f ks) (fun i => by
      rw [←he f]; exact selected_iota f rs _ (active_cover rs f ks cover) i)
    rw [show (fun x => lit x f) = (fun x => b2n ((tags rs x).any (charBit f))) from rfl, count_indicator]
    simpa only [active,active_filter ks _ nd,GlobalEndpointBudget.tags] using r
  have local_charge (x : LinVec) (hx : x∈ks) :
      sumList (lit x) cut ≤ 6*nonleaf x + extra x + 4*charge x := by
    have pos := used x hx
    change 0 < (tags rs x).length at pos
    cases ht : tags rs x with
    | nil => simp [ht] at pos
    | cons a ts =>
      cases ts with
      | nil =>
        have ht0 : ∀ f : Fin 16, charBit f 0 = false := by decide
        have eq : lit x = fun f => b2n (charBit f a) := by
          funext f
          simp [lit,ht]
        rw [eq]
        by_cases hz : a=0
        · simp [hz,ht0,b2n,sumList_const]
        by_cases hbad : x∈bad
        · have h := singleton_cap a
          simp [charge,hbad,b2n] at h ⊢
          omega
        · have az : 0<a.val := Nat.pos_of_ne_zero (fun e => hz (Fin.ext e))
          have hm : a∈tags rs x := ht ▸ List.Mem.head _
          obtain ⟨r,hr,rt,side⟩ := (ContractedEndpointBudget.tag_iff rs x a).mp hm
          have d : AllLeafFailures.degree rs x=1 := by
            rw [←ContractedEndpointBudget.degree_eq]
            simp [ContractedEndpointBudget.degree,ht]
          have leaf := (AllLeafFailures.operational_leaf rs ks x).mpr ⟨hx,d,r,hr,rt ▸ az,side⟩
          have label := (AnnihilatorLeafBudget.label_of_incident rs ks x leaf r hr side).trans rt
          have compatible : a∈AllLeafFailures.compatibleTags (AllLeafFailures.high rs ks) := by
            apply Classical.byContradiction
            intro err
            exact hbad (List.mem_filter.mpr ⟨leaf,decide_eq_true (label ▸ err)⟩)
          have zero : sumList (fun f => b2n (charBit f a)) cut ≤ sumList (fun _ => 0) cut := by
            apply sumList_le
            intro f hf
            simp [(dark f (on f hf)).2 a ((actual_eligible rs ks a).2 compatible),b2n]
          rw [sumList_const,Nat.zero_mul] at zero
          omega
      | cons b tail =>
        cases tail with
        | nil =>
          have eq : lit x = fun f => b2n (charBit f a || charBit f b) := by
            funext f
            simp [lit,ht]
          rw [eq]
          have h := CommonImageIntersection.pair_cut cut singleton_cap a b
          simp [nonleaf,ContractedEndpointBudget.degree,ht,b2n] at h ⊢
          omega
        | cons c ts =>
          have all := sumList_le (lit x) (fun _ => 1) cut (by
            intro f _
            unfold lit b2n
            split <;> decide)
          rw [sumList_const,Nat.one_mul,cutLen] at all
          have ge : 3 ≤ ContractedEndpointBudget.degree rs x := by
            simp [ContractedEndpointBudget.degree,ht]
          simp [nonleaf,extra,show 2 ≤ ContractedEndpointBudget.degree rs x by omega,b2n]
          omega
  have demand := sumList_le (fun _ => 32) (fun f => sumList (fun x => lit x f) ks) cut rank
  rw [sumList_const,cutLen,swap ks cut lit] at demand
  have budget := sumList_le (fun x => sumList (lit x) cut) _ ks local_charge
  have charge_bound : sumList charge ks ≤ sumList (AllLeafFailures.misses rs ks) (AllLeafFailures.near rs ks) := by
    rw [show charge = (fun x => b2n (decide (x∈bad))) from rfl,count_indicator]
    apply Nat.le_trans ((List.filter_sublist.nodup nd).length_le_of_subset _)
      (AllLeafFailures.incompatible_leaf_count rs ks he cover)
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  have scale (k : Nat) (g : LinVec → Nat) (vs : List LinVec) :
      sumList (fun x => k*g x) vs = k*sumList g vs := by
    induction vs with
    | nil => simp
    | cons x xs ih => simp [Nat.mul_add,ih]
  simp only [sumList_add,scale] at budget
  have nonleaf_count : sumList nonleaf ks = ContractedEndpointBudget.N rs ks := count_indicator _ _
  have branch_count : sumList extra ks = ContractedEndpointBudget.B rs ks := rfl
  rw [nonleaf_count,branch_count] at budget
  omega

end Matmul4x4.Proofs.CommonImageFrontier

namespace Matmul4x4.Proofs.CommonImageFrontier
open Classical Matmul4x4.Spec Pigeonhole Algebra CharacterRows TaggedAdjacency
open Cap448Profiles

def passes (r : Profile) : Bool :=
  let (p,c,d,b,z,h,u) := r
  let limit := (2+b)*u
  let spent := 480+2*h+u+2*b+c+8*z
  let budget := if spent=4*d+8*p then limit-c*(u-1) else limit
  decide (h=2 → 224≤6*(2*p-d-b)+b+4*budget)

def refined : List Profile := possibilities.filter passes

theorem refined_length : refined.length = 37 := by decide

theorem excluded_families :
    ∀ r ∈ refined, (r.1,r.2.1,r.2.2.1) ≠ (39,0,43) ∧
      (r.1,r.2.1,r.2.2.1) ≠ (38,1,47) := by
  decide

/-- The previous exhaustive cost projection restricted by the new
common-operand image cut. Every surviving program has a row in refined. -/
theorem physical_refinement (p : Program) (hv : ValidMatmul4x4 p) (cost : p.cost≤448) :
    ∃ (rs : List Row) (ks : List LinVec) (c : Nat),
      rs.map (fun r => (r.u,r.v)) =
        FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
      ks.Nodup ∧ (∀ f, selected f rs=omegaMat4 (f16Mat f)) ∧
      (∀ r∈rs, r.u∈ks ∧ r.v∈ks) ∧
      (rs.length,c,ks.length,ContractedEndpointBudget.B rs ks,ContractedEndpointBudget.Z rs ks,
        (AllLeafFailures.high rs ks).length,(AllLeafFailures.near rs ks).length) ∈ refined := by
  obtain ⟨rs,ks,c,products,nd,he,cover,used,frequent,previous⟩ :=
    Cap448Physical.physical_profiles p hv cost
  refine ⟨rs,ks,c,products,nd,he,cover,List.mem_filter.mpr ⟨previous,?_⟩⟩
  obtain ⟨inc,_,_,nCap,tight,_⟩ := ContractedEndpointBudget.leaf_profile rs ks nd he cover used c frequent
  have n : 2*rs.length-ks.length-ContractedEndpointBudget.B rs ks =
      ContractedEndpointBudget.N rs ks := by omega
  unfold passes
  dsimp only
  rw [n]
  apply decide_eq_true
  intro major
  have cut := two_major_cut rs ks nd he cover used major
  split
  · rename_i eq
    by_cases pos : 0 < (AllLeafFailures.near rs ks).length
    · have b := (tight eq).2 pos
      omega
    · have z : (AllLeafFailures.near rs ks).length = 0 := by omega
      rw [z] at nCap ⊢
      simp only [Nat.mul_zero,Nat.zero_sub] at nCap ⊢
      omega
  · omega

end Matmul4x4.Proofs.CommonImageFrontier

#print axioms Matmul4x4.Proofs.CommonImageIntersection.pairing_on_image
#print axioms Matmul4x4.Proofs.CommonImageIntersection.block_budget
#print axioms Matmul4x4.Proofs.CommonImageIntersection.pair_cut
#print axioms Matmul4x4.Proofs.CommonImageFrontier.two_major_cut
#print axioms Matmul4x4.Proofs.CommonImageFrontier.physical_refinement
#print axioms Matmul4x4.Proofs.CommonImageFrontier.excluded_families
