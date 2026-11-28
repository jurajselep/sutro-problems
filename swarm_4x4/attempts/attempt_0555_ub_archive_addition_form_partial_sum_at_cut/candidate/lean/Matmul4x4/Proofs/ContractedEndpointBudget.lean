import Matmul4x4.Proofs.PhysicalBranchTotals

namespace Matmul4x4.Proofs.ContractedEndpointBudget
open Pigeonhole Algebra CharacterRows CharacterIntersection TaggedAdjacency EndpointStarBudget
open PhysicalCharacterBudget GlobalEndpointBudget

private theorem scale {V : Type} (xs : List V) (k : Nat) (w : V → Nat) :
    sumList (fun x => k*w x) xs = k*sumList w xs := by
  induction xs <;> simp [sumList,Nat.mul_add, *]

private theorem scale_right {V : Type} (xs : List V) (k : Nat) (w : V → Nat) :
    sumList (fun x => w x*k) xs = sumList w xs*k := by
  induction xs <;> simp [sumList,Nat.add_mul, *]

private def extra (d : Nat) := d-2
private def nonleaf (d : Nat) := b2n (decide (2 ≤ d))
private def big (d : Nat) := b2n (decide (4 ≤ d))
private def zero (ts : List F) := b2n (ts == [0])

private theorem numeric (d : Nat) : cap d + 2*extra d + big d ≤ 4+4*d := by
  match d with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | k+4 => simp [cap,big,extra,b2n]; omega

private theorem local_budget (ts : List F) :
    weight ts+8*zero ts+2*extra ts.length+big ts.length ≤ 4+4*ts.length := by
  by_cases iszero : ts=[0]
  · subst ts; decide
  have w := weight_le ts
  have z : zero ts=0 := by simp [zero,b2n,iszero]
  have n := numeric ts.length
  rw [z]
  omega

private theorem locally_full (ts : List F) (large : 4≤ts.length)
    (eq : weight ts+8*zero ts+2*extra ts.length+big ts.length = 4+4*ts.length) :
    ts.length=4 ∧ weight ts=15 := by
  have z : zero ts=0 := by
    have ne : ts≠[0] := fun h => by simp [h] at large
    simp [zero,b2n,ne]
  have d : ts.length=(ts.length-4)+4 := by omega
  have w := weight_le ts
  have ce : cap ts.length=15 := (congrArg cap d).trans (by rfl)
  rw [ce] at w
  simp [z,extra,big,b2n,large] at eq
  omega

private theorem degree_parts (d : Nat) (h : 0<d) : 1+nonleaf d+extra d=d := by
  unfold nonleaf extra b2n
  by_cases he : 2≤d <;> simp [he] <;> omega

private theorem minimum_branch (d : Nat) : 2*big d ≤ extra d := by
  by_cases he : 4≤d <;> simp [big,extra,b2n,he] <;> omega

variable [DecidableEq LinVec]

def degree (rs : List Row) (k : LinVec) := (tags rs k).length
def B (rs : List Row) (ks : List LinVec) := sumList (fun k => extra (degree rs k)) ks
def N (rs : List Row) (ks : List LinVec) := (ks.filter (fun k => decide (2 ≤ degree rs k))).length
def C (rs : List Row) (ks : List LinVec) := (ks.filter (fun k => decide (4 ≤ degree rs k))).length
def Z (rs : List Row) (ks : List LinVec) := (zeroLeaves ks rs).length

private theorem failure_to_stars (ks : List LinVec) (rs : List Row) (nd : ks.Nodup)
    (he : ∀ f, selected f rs = omegaMat4 (f16Mat f)) (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (failed : (f : F) → List (Fin (active rs f ks).length))
    (ndf : ∀ f, (failed f).Nodup) (miss : ∀ f, ∀ i∈failed f, MissedLeaf (active rs f ks) f rs i) :
    let u := near (fun f => (active rs f ks).length)
    sumList (fun f => (failed f).length) u ≤ 2*u.length +
      sumList (fun k => sumList (fun f => ((tags rs k).filter (charBit f)).length-2) u) ks := by
  let u := near (fun f => (active rs f ks).length)
  let b := fun f => sumList (fun k => ((tags rs k).filter (charBit f)).length-2) ks
  have h := sumList_le (fun f => (failed f).length) (fun f => 2+b f) u (by
    intro f hf
    have len : (active rs f ks).length=33 := of_decide_eq_true (List.mem_filter.mp hf).2
    have pos : 0<f.val := by
      by_cases z : f=0
      · subst f
        have clear : active rs 0 ks = [] := by
          rw [active,active_filter ks _ nd]
          apply List.filter_eq_nil_iff.mpr
          intro k _
          have off : ∀ t : F, charBit 0 t = false := by decide
          simp [off]
        rw [clear] at len; contradiction
      · exact Nat.pos_of_ne_zero (fun h => z (Fin.ext h))
    have actual := physical_budget _ len f pos rs (he f) (active_cover rs f ks cover) _ (ndf f) (miss f)
    simpa only [selected_total ks rs nd] using actual)
  rw [sumList_add,sumList_const] at h
  simpa only [b,swap u ks] using h

/-- Contract the exact physical degree profile to the scalars used by the finite
frontier. c can be any certified lower bound on the number of frequent directions. -/
theorem profile_of_capacity (ks : List LinVec) (rs : List Row) (nd : ks.Nodup)
    (he : ∀ f, selected f rs = omegaMat4 (f16Mat f)) (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (used : ∀ k∈ks, 0<degree rs k) (c : Nat) (hc : c≤C rs ks)
    (failCount : Nat)
    (counted : let u := near (fun f => (active rs f ks).length)
      failCount ≤ 2*u.length + sumList (fun k => sumList
        (fun f => ((tags rs k).filter (charBit f)).length-2) u) ks) :
    let size := fun f => (active rs f ks).length
    let H := (major size).length
    let U := (near size).length
    let Fails := failCount
    let spent := 480+2*H+U+2*B rs ks+c+8*Z rs ks
    ks.length+N rs ks+B rs ks=2*rs.length ∧ 2*c≤B rs ks ∧
    spent≤4*ks.length+8*rs.length ∧ Fails≤(2+B rs ks)*U ∧
    (spent=4*ks.length+8*rs.length →
      (∀ k∈ks, 4≤degree rs k → degree rs k=4 ∧ weight (tags rs k)=15) ∧
      (0<U → Fails+c*(U-1)≤(2+B rs ks)*U)) := by
  let size := fun f => (active rs f ks).length
  let u := near size
  let h := (major size).length
  let full := fun k => weight (tags rs k)
  let z := fun k => zero (tags rs k)
  let w := degree rs
  let b := fun k => extra (w k)
  let large := fun k => big (w k)
  let middle := fun k => nonleaf (w k)
  let lo := fun k => full k+8*z k+2*b k+large k
  let hi := fun k => 4+4*w k
  let br := fun k => sumList (fun f => ((tags rs k).filter (charBit f)).length-2) u
  have e1 : sumList w ks=2*rs.length := degree_total ks rs nd cover
  have en : sumList middle ks=N rs ks := count_indicator _ _
  have ec : sumList large ks=C rs ks := count_indicator _ _
  have ez : sumList z ks=Z rs ks := count_indicator _ _
  have eb : sumList b ks=B rs ks := rfl
  have summing {p q : LinVec → Nat} (le : ∀ k∈ks,p k≤q k) := sumList_le p q ks le
  have partition : sumList (fun k => (1+middle k)+b k) ks = sumList w ks := Nat.le_antisymm
    (summing fun k hk => Nat.le_of_eq (degree_parts _ (used k hk)))
    (summing fun k hk => Nat.le_of_eq (degree_parts _ (used k hk)).symm)
  simp only [sumList_add,sumList_const,Nat.one_mul,en,eb,e1] at partition
  have minb := summing (p:=fun k => 2*large k) (q:=b) (fun k _ => minimum_branch (w k))
  rw [scale,ec,eb] at minb
  have inc : sumList size (finList 16) = sumList full ks := incidence_total ks rs nd
  have act (f : F) (hf : 0<f.val) : 32 ≤ size f := by
    obtain ⟨_,hab,hba⟩ := f16Mat_invertible f hf
    apply invertible_mat4_imDim_32 hab hba
    intro i; rw [←he]; exact InverseLeaf.selected_iota _ _ _ (active_cover rs f ks cover) i
  have needed : 480+2*h+u.length≤sumList full ks := Nat.le_trans (active_floor size act) (Nat.le_of_eq inc)
  have point (k : LinVec) (_ : k∈ks) : lo k≤hi k := local_budget (tags rs k)
  have cones := summing point
  have elo : sumList lo ks=sumList full ks + 8*Z rs ks + 2*B rs ks + C rs ks := by
    simp only [lo,sumList_add,scale,ez,eb,ec]
  have ehi : sumList hi ks=4*ks.length+8*rs.length := by
    simp only [hi,sumList_add,sumList_const,scale,e1]; omega
  have failures : failCount ≤ 2*u.length+sumList br ks := counted
  have per (k : LinVec) : br k ≤ b k*u.length := by
    have hh := sumList_le (fun f => ((tags rs k).filter (charBit f)).length-2)
      (fun _ => b k) u (fun f _ => Nat.sub_le_sub_right (List.length_filter_le _ _) 2)
    simpa only [sumList_const] using hh
  have coarse := summing (q:=fun k => b k*u.length) (fun k _ => per k)
  rw [scale_right,eb] at coarse
  change _ ∧ _ ∧ 480+2*h+u.length+2*B rs ks+c+8*Z rs ks ≤ _ ∧
    failCount ≤ (2+B rs ks)*u.length ∧
    (480+2*h+u.length+2*B rs ks+c+8*Z rs ks=_ → _ ∧
      (0<u.length → failCount + c*(u.length-1) ≤ (2+B rs ks)*u.length))
  refine ⟨partition,by omega,by omega,by rw [Nat.add_mul]; omega,?_⟩
  intro equality
  have ranks (k) (hk : k∈ks) (hl : 4≤w k) : w k=4 ∧ full k=15 := locally_full _ hl
    (point_eq ks lo hi point (by omega) k hk)
  refine ⟨ranks,?_⟩
  intro positive
  have fine := summing (p:=fun k => br k+large k*(u.length-1)) (q:=fun k => b k*u.length) (by
    intro k hk
    by_cases hl : 4≤w k
    · obtain ⟨hd,hr⟩ := ranks k hk hl
      have rk := LocalBranch.four_sum (tags rs k) u hd (List.filter_sublist.nodup (by decide))
        (all_visible _ (Nat.le_of_eq hr.symm))
      have b2 : b k=2 := by simp [b,extra,hd]
      have one : large k=1 := by simp [large,big,b2n,hl]
      change br k≤u.length+1 at rk
      rw [b2,one]; omega
    · have off : large k=0 := by simp [large,big,b2n,hl]
      simpa [off] using per k)
  rw [sumList_add,scale_right,scale_right,eb,ec] at fine
  have ch := Nat.mul_le_mul_right (u.length-1) hc
  rw [Nat.add_mul]; omega

theorem profile (ks : List LinVec) (rs : List Row) (nd : ks.Nodup)
    (he : ∀ f, selected f rs = omegaMat4 (f16Mat f)) (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (used : ∀ k∈ks, 0<degree rs k) (c : Nat) (hc : c≤C rs ks)
    (failed : (f : F) → List (Fin (active rs f ks).length))
    (ndf : ∀ f, (failed f).Nodup) (miss : ∀ f, ∀ i∈failed f, MissedLeaf (active rs f ks) f rs i) :
    let size := fun f => (active rs f ks).length
    let H := (major size).length
    let U := (near size).length
    let Fails := sumList (fun f => (failed f).length) (near size)
    let spent := 480+2*H+U+2*B rs ks+c+8*Z rs ks
    ks.length+N rs ks+B rs ks=2*rs.length ∧ 2*c≤B rs ks ∧
    spent≤4*ks.length+8*rs.length ∧ Fails≤(2+B rs ks)*U ∧
    (spent=4*ks.length+8*rs.length →
      (∀ k∈ks, 4≤degree rs k → degree rs k=4 ∧ weight (tags rs k)=15) ∧
      (0<U → Fails+c*(U-1)≤(2+B rs ks)*U)) := by
  exact profile_of_capacity ks rs nd he cover used c hc _
    (failure_to_stars ks rs nd he cover failed ndf miss)

end Matmul4x4.Proofs.ContractedEndpointBudget
