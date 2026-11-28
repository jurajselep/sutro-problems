import Matmul4x4.Proofs.CommonImageIntersection
import Matmul4x4.Proofs.Cap448Physical

namespace Matmul4x4.Proofs.CommonImageCut39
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

/-- Two major supports and no near support leave at most six contributions
per bivalent vertex on seven invisible-to-leaves characters. -/
theorem two_major_cut (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs = omegaMat4 (f16Mat f))
    (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (used : ∀ x∈ks, 0<ContractedEndpointBudget.degree rs x)
    (hb : ContractedEndpointBudget.B rs ks=0)
    (major : (AllLeafFailures.high rs ks).length=2)
    (noNear : (AllLeafFailures.near rs ks).length=0) :
    224 ≤ 6*ContractedEndpointBudget.N rs ks := by
  obtain ⟨q,hq,dark,cap⟩ := two_cut (actualMajor rs ks) (actual_zero rs ks)
    ((actual_size rs ks).trans major)
  let cut := cutChars q
  have on (f : Fin 16) (hf : f ∈ cut) : q.testBit f.val = true := (List.mem_filter.mp hf).2
  have off (t : Fin 16) (ht : t ∈ singles rs ks) (f : Fin 16) (hf : f ∈ cut) :
      leafAt f t = 0 := by
    obtain hz | ht := singleton_eligible rs ks he cover noNear t ht
    · subst t
      exact (show ∀ f : Fin 16, leafAt f 0 = 0 by decide) f
    · have h := (dark f (on f hf)).2 t ((actual_eligible rs ks t).2 ht)
      simp [leafAt,h]
  have sums (f : Fin 16) (hf : f ∈ cut) :
      sumList (leafAt f) (singles rs ks) = 0 := by
    have ge := sumList_le (leafAt f) (fun _ => 0) (singles rs ks)
      (fun t ht => Nat.le_of_eq (off t ht f hf))
    rw [sumList_const,Nat.zero_mul] at ge
    exact Nat.eq_zero_of_le_zero ge
  have bounds := small_stars rs ks hb used
  have rank (f : Fin 16) (hf : f∈cut) : 32 ≤ sumList (pairAt f) (pairs rs ks) := by
    obtain ⟨_,ab,ba⟩ := f16Mat_invertible f (dark f (on f hf)).1
    have r := invertible_mat4_imDim_32 ab ba (active rs f ks) (fun i => by
      rw [←he f]; exact selected_iota f rs _ (active_cover rs f ks cover) i)
    have j : 32 ≤ sumList (leafAt f) (singles rs ks) + sumList (pairAt f) (pairs rs ks) := by
      rw [←(split_stars rs ks f bounds).2.2, count_indicator]
      simpa only [active,active_filter ks _ nd,GlobalEndpointBudget.tags] using r
    simpa [sums f hf] using j
  have singleton_cap (t : Fin 16) : sumList (fun f => b2n (charBit f t)) cut ≤ 4 := by
    rw [count_indicator]
    rw [show cut = cutChars q from rfl, cut_hits]
    exact cap t
  have demand := sumList_le (fun _ => 32) (fun f => sumList (pairAt f) (pairs rs ks)) cut rank
  rw [sumList_const, swap (pairs rs ks) cut (fun tu f => pairAt f tu)] at demand
  have budget := sumList_le (fun tu => sumList (fun f => pairAt f tu) cut) (fun _ => 6) (pairs rs ks)
    (fun tu _ => by simpa [pairAt, b2n_nat] using CommonImageIntersection.pair_cut cut singleton_cap tu.1 tu.2)
  rw [sumList_const,(split_stars rs ks 0 bounds).2.1] at budget
  have cutLen : cut.length = 7 := (cut_size q).trans hq
  have combined := Nat.le_trans demand budget
  rw [cutLen] at combined
  exact combined

/-- No tagged common-operand realization of the cap-448 profile
with 39 products, 43 directions, zero branch, two major and no near supports. -/
theorem exclude_profile (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs = omegaMat4 (f16Mat f))
    (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (used : ∀ x∈ks, 0<ContractedEndpointBudget.degree rs x)
    (p : rs.length=39) (d : ks.length=43) (hb : ContractedEndpointBudget.B rs ks=0)
    (major : (AllLeafFailures.high rs ks).length=2)
    (noNear : (AllLeafFailures.near rs ks).length=0) : False := by
  have inc := (ContractedEndpointBudget.leaf_profile rs ks nd he cover used 0 (Nat.zero_le _)).1
  have cut := two_major_cut rs ks nd he cover used hb major noNear
  omega

end Matmul4x4.Proofs.CommonImageCut39

#print axioms Matmul4x4.Proofs.CommonImageIntersection.pairing_on_image
#print axioms Matmul4x4.Proofs.CommonImageIntersection.block_budget
#print axioms Matmul4x4.Proofs.CommonImageCut39.exclude_profile
