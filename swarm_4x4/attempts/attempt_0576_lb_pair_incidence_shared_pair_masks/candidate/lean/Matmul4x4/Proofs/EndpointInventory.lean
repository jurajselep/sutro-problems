import Matmul4x4.Proofs.SharedEndpointLabels
import Matmul4x4.Proofs.Cap448Physical

namespace Matmul4x4.Proofs.EndpointInventory
open Matmul4x4.Spec Pigeonhole Algebra CharacterRows CharacterIntersection TaggedAdjacency
open SharedEndpointLabels GlobalEndpointBudget

abbrev Label := Fin 16 × Fin 16

def ofRow (r : Row) : Label := (r.tag, label r.u r.v)
def visible (f : Fin 16) (a : Label) : Bool := charBit f a.1
def matched (f : Fin 16) (a : Label) : Bool :=
  visible f a && charBit (inverseSelector f) a.2
def occupied (f : Fin 16) (xs : List Label) : Bool := xs.any (visible f)

section Physical
variable [DecidableEq LinVec]

/-- This list keeps each end at the specified physical direction. -/
def localLabels (rs : List Row) (x : LinVec) : List Label :=
  ((ends rs).filter (fun e => e.1 == x)).map (fun e => ofRow e.2)

omit [DecidableEq LinVec] in
private theorem parity_filter {α : Type} (xs : List α) (p w : α → Bool) :
    parity (xs.filter p) w = parity xs (fun x => p x && w x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h, ih, false_bxor]

private theorem end_tags (rs : List Row) (x : LinVec) :
    (localLabels rs x).map Prod.fst = tags rs x := by
  simp only [localLabels, ends, tags, star, occurrences, List.map_append, List.filter_append,
    List.map_map, List.filter_map]
  rfl

theorem local_degree (rs : List Row) (x : LinVec) :
    (localLabels rs x).length = ContractedEndpointBudget.degree rs x := by
  unfold ContractedEndpointBudget.degree
  rw [← end_tags, List.length_map]

theorem active_inventory (rs : List Row) (ks : List LinVec) (nd : ks.Nodup) (f : Fin 16) :
    active rs f ks = ks.filter (fun x => occupied f (localLabels rs x)) := by
  rw [active, active_filter ks _ nd]
  apply List.filter_congr
  intro x _
  change (tags rs x).any (charBit f) = _
  rw [← end_tags]
  rw [List.any_map]
  rfl

/-- Each physical local list satisfies the certificate's low-selector condition. -/
theorem local_equation (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (forms : ∀ f, selected f rs = omegaMat4 (f16Mat f))
    (x : LinVec) (hx : x ∈ ks) (f : Fin 16) (hf : 0 < f.val)
    (low : (active rs f ks).length = 32) :
    parity (localLabels rs x) (matched f) = occupied f (localLabels rs x) := by
  cases h : occupied f (localLabels rs x) with
  | true =>
    have ha : x ∈ active rs f ks := by
      rw [active_inventory rs ks nd]; exact List.mem_filter.mpr ⟨hx,h⟩
    rw [localLabels, parity_map, parity_filter]
    exact occupied_parity rs ks cover forms f hf low x ha
  | false =>
    calc
      _ = parity (localLabels rs x) (fun _ => false) := by
        apply parity_congr
        intro a ha
        have off := List.any_eq_false.mp h a ha
        simp [matched, off]
      _ = false := parity_false _

private theorem key_parity (ks : List LinVec) (nd : ks.Nodup) (x : LinVec) (b : Bool) :
    parity ks (fun k => decide (x = k) && b) = (decide (x∈ks) && b) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [parity_cons, ih (List.nodup_cons.mp nd).2]
    by_cases eq : x=k
    · subst x
      simp [(List.nodup_cons.mp nd).1, bxor_false]
    · simp [eq, false_bxor]

theorem inventory_balanced (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks) (w : Label → Bool) :
    parity (ks.map (localLabels rs)) (fun xs => parity xs w) = false := by
  simp only [parity_map, localLabels, parity_filter]
  rw [parity_swap]
  calc
    _ = parity (ends rs) (fun e => w (ofRow e.2)) := by
      apply parity_congr
      intro e he
      have hm : e.1 ∈ ks := by
        rcases List.mem_append.mp he with h | h
        · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
          exact (cover r hr).1
        · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
          exact (cover r hr).2
      change parity ks (fun k => decide (e.1=k) && w (ofRow e.2)) = _
      simpa [hm] using key_parity ks nd e.1 (w (ofRow e.2))
    _ = false := total_end_parity rs (fun r => w (ofRow r))

omit [DecidableEq LinVec] in
private theorem sum_zero {α : Type} (xs : List α) (w : α → Nat)
    (h : sumList w xs = 0) : ∀ x∈xs, w x=0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [sumList_cons, Nat.add_eq_zero_iff] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact ih h.2 x hx

theorem short_local (rs : List Row) (ks : List LinVec)
    (used : ∀ x∈ks, 0 < ContractedEndpointBudget.degree rs x)
    (branch : ContractedEndpointBudget.B rs ks = 0)
    (zero : ContractedEndpointBudget.Z rs ks = 0)
    (x : LinVec) (hx : x∈ks) :
    (∃ a, localLabels rs x = [a] ∧ a.1 ≠ 0) ∨ ∃ a b, localLabels rs x = [a,b] := by
  have degree := local_degree rs x
  have low := used x hx
  have hi : ContractedEndpointBudget.degree rs x - 2 = 0 :=
    sum_zero ks (fun k => ContractedEndpointBudget.degree rs k - 2) branch x hx
  rcases h : localLabels rs x with _ | ⟨a,tail⟩
  · simp [h] at degree
    omega
  rcases tail with _ | ⟨b,tail⟩
  · refine Or.inl ⟨a,rfl,?_⟩
    intro az
    have tag : tags rs x = [0] := by rw [← end_tags, h]; simp [az]
    have hm : x ∈ GlobalEndpointBudget.zeroLeaves ks rs := by
      exact List.mem_filter.mpr ⟨hx,by change (tags rs x == [0]) = true; simp [tag]⟩
    change (GlobalEndpointBudget.zeroLeaves ks rs).length = 0 at zero
    have empty := List.length_eq_zero_iff.mp zero
    rw [empty] at hm
    contradiction
  · have : tail.length=0 := by
      simp [h] at degree
      omega
    exact Or.inr ⟨a,b,by simp [List.length_eq_zero_iff.mp this]⟩

def leaf (xs : List Label) : Bool := xs.length == 1

theorem leaf_count (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (used : ∀ x∈ks, 0 < ContractedEndpointBudget.degree rs x)
    (branch : ContractedEndpointBudget.B rs ks = 0)
    (zero : ContractedEndpointBudget.Z rs ks = 0) :
    ((ks.map (localLabels rs)).filter leaf).length = 2 * (ks.length - rs.length) := by
  have sum := degree_total ks rs nd cover
  have point (x : LinVec) (hx : x∈ks) :
      ContractedEndpointBudget.degree rs x + b2n (leaf (localLabels rs x)) = 2 := by
    rw [← local_degree]
    rcases short_local rs ks used branch zero x hx with ⟨a,h,_⟩ | ⟨a,b,h⟩ <;>
      simp [h, leaf, b2n]
  have total := sumList_le _ _ ks (fun x hx => Nat.le_of_eq (point x hx))
  have back := sumList_le _ _ ks (fun x hx => Nat.le_of_eq (point x hx).symm)
  change sumList (ContractedEndpointBudget.degree rs) ks = _ at sum
  simp only [sumList_add, sumList_const, sum, count_indicator] at total back
  rw [List.filter_map, List.length_map]
  change (ks.filter (fun x => leaf (localLabels rs x))).length = _
  omega

end Physical

def occupancy (stars : List (List Label)) (f : Fin 16) : Nat :=
  (stars.filter (occupied f)).length

/-- Certificate input with the exact label balance, local equations and occupancy constraints. -/
structure Valid (p d : Nat) (high near : List (Fin 16)) (stars : List (List Label)) : Prop where
  directions : stars.length = d
  leaves : (stars.filter leaf).length = 2 * (d-p)
  short : ∀ xs∈stars, (∃ a, xs = [a] ∧ a.1 ≠ 0) ∨ ∃ a b, xs = [a,b]
  balance : ∀ w : Label → Bool, parity stars (fun xs => parity xs w) = false
  low : ∀ f : Fin 16, 0 < f.val → f ∉ high → f ∉ near →
    occupancy stars f = 32 ∧ ∀ xs∈stars, parity xs (matched f) = occupied f xs
  middle : ∀ f∈near, occupancy stars f = 33
  upper : ∀ f∈high, 34 ≤ occupancy stars f
  highNodup : high.Nodup
  nearNodup : near.Nodup
  highPositive : ∀ f∈high, 0 < f.val
  nearPositive : ∀ f∈near, 0 < f.val
  disjoint : ∀ f∈high, f ∉ near

theorem physical_inventory [DecidableEq LinVec] (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (forms : ∀ f, selected f rs = omegaMat4 (f16Mat f))
    (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (used : ∀ x∈ks, 0 < ContractedEndpointBudget.degree rs x)
    (branch : ContractedEndpointBudget.B rs ks = 0)
    (zero : ContractedEndpointBudget.Z rs ks = 0) :
    Valid rs.length ks.length (AllLeafFailures.high rs ks) (AllLeafFailures.near rs ks)
      (ks.map (localLabels rs)) := by
  have occ (f : Fin 16) : occupancy (ks.map (localLabels rs)) f = (active rs f ks).length := by
    rw [occupancy, List.filter_map, List.length_map, active_inventory rs ks nd]
    rfl
  refine ⟨by simp, leaf_count rs ks nd cover used branch zero, ?_,
    inventory_balanced rs ks nd cover, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro xs hx
    obtain ⟨x,hmem,rfl⟩ := List.mem_map.mp hx
    exact short_local rs ks used branch zero x hmem
  · intro f hf high near
    let n := (active rs f ks).length
    have floor : 32 ≤ n := by
      obtain ⟨_,hab,hba⟩ := f16Mat_invertible f hf
      apply invertible_mat4_imDim_32 hab hba
      intro i
      rw [← forms]
      exact InverseLeaf.selected_iota _ _ _ (active_cover rs f ks cover) i
    have hnh : ¬ 34 ≤ n := fun h =>
      high (List.mem_filter.mpr ⟨mem_finList _, decide_eq_true ⟨hf,h⟩⟩)
    have hnn : n ≠ 33 := fun h =>
      near (List.mem_filter.mpr ⟨mem_finList _, decide_eq_true ⟨hf,h⟩⟩)
    have hn : n = 32 := by omega
    refine ⟨(occ f).trans hn,?_⟩
    intro xs hx
    obtain ⟨x,hmem,rfl⟩ := List.mem_map.mp hx
    exact local_equation rs ks nd cover forms x hmem f hf hn
  · intro f hf
    rw [occ]
    exact (of_decide_eq_true (List.mem_filter.mp hf).2).2
  · intro f hf
    rw [occ]
    exact (of_decide_eq_true (List.mem_filter.mp hf).2).2
  · exact List.filter_sublist.nodup (by decide : (finList 16).Nodup)
  · exact List.filter_sublist.nodup (by decide : (finList 16).Nodup)
  · intro f hf
    exact (of_decide_eq_true (List.mem_filter.mp hf).2).1
  · intro f hf
    exact (of_decide_eq_true (List.mem_filter.mp hf).2).1
  · intro f hh hn
    have a : 34 ≤ (active rs f ks).length := (of_decide_eq_true (List.mem_filter.mp hh).2).2
    have b : (active rs f ks).length = 33 := (of_decide_eq_true (List.mem_filter.mp hn).2).2
    omega

open Classical in
/-- Every cap-448 program gives an inventory on the exact analyzed product rows. -/
theorem cap448_inventory (p : Program) (hv : ValidMatmul4x4 p) (cap : p.cost ≤ 448) :
    ∃ (rs : List Row) (ks : List LinVec),
      rs.map (fun r => (r.u,r.v)) =
        FourUse.collectEssMulWedgesExact (p.inputs.zip (symbolicInputs 4)) p.ops p.outputs ∧
      (rs.length,0,ks.length,0,0,(AllLeafFailures.high rs ks).length,
        (AllLeafFailures.near rs ks).length) ∈ Cap448Physical.joinedProfiles ∧
      Valid rs.length ks.length (AllLeafFailures.high rs ks) (AllLeafFailures.near rs ks)
        (ks.map (localLabels rs)) := by
  obtain ⟨rs,ks,c,exactRows,nd,forms,cover,used,_,profile,_⟩ :=
    Cap448Physical.physical_profiles p hv cap
  have z (q : Cap448Profiles.Profile) (hq : q ∈ Cap448Physical.joinedProfiles) :
      q.2.1 = 0 ∧ q.2.2.2.1 = 0 ∧ q.2.2.2.2.1 = 0 := by
    simp only [Cap448Physical.joinedProfiles, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨hc,hb,hz⟩ := z _ profile
  change c=0 at hc
  change ContractedEndpointBudget.B rs ks=0 at hb
  change ContractedEndpointBudget.Z rs ks=0 at hz
  refine ⟨rs,ks,exactRows,?_,physical_inventory rs ks nd forms cover used hb hz⟩
  simpa only [hc,hb,hz] using profile

#print axioms physical_inventory
#print axioms cap448_inventory
end Matmul4x4.Proofs.EndpointInventory
