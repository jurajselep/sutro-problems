import Matmul4x4.Proofs.ContractedEndpointBudget
import Matmul4x4.Proofs.AllLeafFailures

namespace Matmul4x4.Proofs.ContractedEndpointBudget
open Pigeonhole Algebra CharacterRows CharacterIntersection TaggedAdjacency EndpointStarBudget
open PhysicalCharacterBudget GlobalEndpointBudget

variable [DecidableEq LinVec]

private theorem active_zero (rs : List Row) (ks : List LinVec) (nd : ks.Nodup) : active rs 0 ks=[] := by
  rw [active,active_filter ks _ nd]
  apply List.filter_eq_nil_iff.mpr
  intro k _
  have off : ∀ t : F, charBit 0 t=false := by decide
  simp [off]

theorem near_eq (rs : List Row) (ks : List LinVec) (nd : ks.Nodup) :
    AllLeafFailures.near rs ks = near (fun f => (active rs f ks).length) := by
  apply List.filter_congr
  intro f _
  by_cases z : f=0
  · subst f; simp [active_zero rs ks nd]
  · have pos := Nat.pos_of_ne_zero (fun h => z (Fin.ext h))
    simp [pos]

theorem high_eq (rs : List Row) (ks : List LinVec) (nd : ks.Nodup) :
    AllLeafFailures.high rs ks = major (fun f => (active rs f ks).length) := by
  apply List.filter_congr
  intro f _
  by_cases z : f=0
  · subst f; simp [active_zero rs ks nd]
  · have pos := Nat.pos_of_ne_zero (fun h => z (Fin.ext h))
    simp [pos]

omit [DecidableEq LinVec] in
private theorem map_sum {V K : Type} (xs : List V) (g : V → K) (w : K → Nat) :
    sumList w (xs.map g)=sumList (fun x => w (g x)) xs := by
  induction xs <;> simp [sumList, *]

theorem degree_eq (rs : List Row) (k : LinVec) : degree rs k=AllLeafFailures.degree rs k := by
  simp only [degree,tags,star,List.length_map]
  rw [←count_indicator (occurrences rs) (fun t => t.1==k)]
  simp only [occurrences,sumList_append,map_sum,AllLeafFailures.degree,←sumList_add]
  congr 1
  funext r
  by_cases hu : r.u=k <;> by_cases hv : r.v=k <;> simp [hu,hv,b2n]

theorem tag_iff (rs : List Row) (k : LinVec) (t : F) :
    t∈tags rs k ↔ ∃ r∈rs, r.tag=t ∧ (r.u=k ∨ r.v=k) := by
  constructor
  · intro h
    obtain ⟨o,ho,eq⟩ := List.mem_map.mp h
    obtain ⟨ho,hk⟩ := List.mem_filter.mp ho
    rcases List.mem_append.mp ho with ho|ho
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ho
      exact ⟨r,hr,eq,Or.inl (beq_iff_eq.mp hk)⟩
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ho
      exact ⟨r,hr,eq,Or.inr (beq_iff_eq.mp hk)⟩
  · rintro ⟨r,hr,rfl,hit⟩
    apply List.mem_map.mpr
    refine ⟨(k,r.tag),List.mem_filter.mpr ⟨?_,by simp⟩,rfl⟩
    rcases hit with h|h
    · apply List.mem_append_left
      exact List.mem_map.mpr ⟨r,hr,by simp [h]⟩
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨r,hr,by simp [h]⟩

theorem leaf_lower (ks : List LinVec) (rs : List Row) (nd : ks.Nodup)
    (used : ∀ k∈ks,0<degree rs k) :
    ks.length-N rs ks-Z rs ks ≤ (AllLeafFailures.leaves rs ks).length := by
  let p := fun k => decide (degree rs k=1 ∧ tags rs k≠[0])
  have subset : ks.filter p ⊆ AllLeafFailures.leaves rs ks := by
    intro k hk
    obtain ⟨hm,hp⟩ := List.mem_filter.mp hk
    obtain ⟨hd,hn⟩ := of_decide_eq_true hp
    have len : (tags rs k).length=1 := hd
    obtain ⟨t,ht⟩ := List.length_eq_one_iff.mp len
    have ne : t≠0 := fun h => hn (h ▸ ht)
    have inside : t∈tags rs k := ht ▸ List.Mem.head _
    obtain ⟨r,hr,eq,inc⟩ := (tag_iff rs k t).mp inside
    exact (AllLeafFailures.operational_leaf rs ks k).mpr ⟨hm,(degree_eq rs k).symm.trans hd,
      r,hr,eq ▸ Nat.pos_of_ne_zero (fun h => ne (Fin.ext h)),inc⟩
  let big := fun k => b2n (decide (2≤degree rs k))
  let z := fun k => b2n (tags rs k==[0])
  have bound := sumList_le (fun _ => 1) (fun k => big k + z k + b2n (p k)) ks (by
    intro k hk
    by_cases hg : 2≤degree rs k
    · simp [big,hg,b2n]; omega
    · have one : degree rs k=1 := by have := used k hk; omega
      by_cases zero : tags rs k=[0] <;> simp [big,z,p,one,zero,b2n])
  have bEq : sumList big ks=N rs ks := count_indicator _ _
  have zEq : sumList z ks=Z rs ks := count_indicator _ _
  have l := (List.filter_sublist.nodup nd).length_le_of_subset subset
  rw [sumList_const,Nat.one_mul,sumList_add,sumList_add,bEq,zEq,count_indicator] at bound
  omega

/-- The complete frontier profile with the actual #187 failure count F on its
canonical lists of high and near characters. -/
theorem leaf_profile (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (cover : ∀ r∈rs,r.u∈ks ∧ r.v∈ks)
    (used : ∀ k∈ks,0<degree rs k) (c : Nat) (hc : c≤C rs ks) :
    let H := (AllLeafFailures.high rs ks).length
    let U := (AllLeafFailures.near rs ks).length
    let Fails := sumList (AllLeafFailures.misses rs ks) (AllLeafFailures.near rs ks)
    let spent := 480+2*H+U+2*B rs ks+c+8*Z rs ks
    ks.length+N rs ks+B rs ks=2*rs.length ∧ 2*c≤B rs ks ∧
    spent≤4*ks.length+8*rs.length ∧ Fails≤(2+B rs ks)*U ∧
    (spent=4*ks.length+8*rs.length →
      (∀ k∈ks,4≤degree rs k → degree rs k=4 ∧ weight (tags rs k)=15) ∧
      (0<U → Fails+c*(U-1)≤(2+B rs ks)*U)) ∧
    (ks.length-N rs ks-Z rs ks)*(2-H)≤Fails := by
  have d := AllLeafFailures.double_count rs ks he cover
  have ll := Nat.le_trans (Nat.mul_le_mul_right _ (leaf_lower ks rs nd used)) d.1
  let u := near (fun f => (active rs f ks).length)
  have count : sumList (AllLeafFailures.misses rs ks) (AllLeafFailures.near rs ks) ≤ 2*u.length+
      sumList (fun k => sumList (fun f => ((tags rs k).filter (charBit f)).length-2) u) ks := by
    apply Nat.le_trans d.2 (Nat.le_of_eq _)
    rw [near_eq rs ks nd]
    change sumList (fun f => 2+sumList
      (fun i => selectedDegree (active rs f ks) f rs i-2) (finList (active rs f ks).length)) u=_
    simp only [selected_total ks rs nd,sumList_add,sumList_const,swap u ks]
  have core := profile_of_capacity ks rs nd he cover used c hc _ count
  obtain ⟨p,b,s,f,r⟩ := core
  dsimp only
  rw [high_eq rs ks nd,near_eq rs ks nd] at ll ⊢
  rw [near_eq rs ks nd] at f r
  exact ⟨p,b,s,f,r,ll⟩

end Matmul4x4.Proofs.ContractedEndpointBudget
