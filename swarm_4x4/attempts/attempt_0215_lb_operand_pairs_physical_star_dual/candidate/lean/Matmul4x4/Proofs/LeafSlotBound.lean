import Matmul4x4.Proofs.StarWalshDual
import Matmul4x4.Proofs.LeafEndpointProfile
namespace Matmul4x4.Proofs.LeafSlotBound
open Pigeonhole Algebra CharacterRows CharacterIntersection EndpointStarBudget GlobalEndpointBudget
open TaggedAdjacency WalshEndpointIdentity ContractedEndpointBudget
variable [DecidableEq LinVec]

def slotLimit (p c d b : Nat) := (4*d+8*p-(448+2*b+c))/8

private theorem count_tag (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f,selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs,r.u∈ks ∧ r.v∈ks)
    (c : Nat) (hc : c≤C rs ks) (t : F) (nz : 0<t.val) :
    ((AllLeafFailures.leaves rs ks).filter (fun x => (AllLeafFailures.label rs x).tag==t)).length
      ≤slotLimit rs.length c ks.length (B rs ks) := by
  classical
  have sub : (AllLeafFailures.leaves rs ks).filter (fun x => (AllLeafFailures.label rs x).tag==t) ⊆
      ks.filter (fun x => tags rs x==[t]) := by
    intro x hx
    obtain ⟨hm,eq⟩ := List.mem_filter.mp hx
    obtain ⟨inside,deg,r,hr,_,side⟩ := (AllLeafFailures.operational_leaf rs ks x).mp hm
    have et : r.tag=t :=
      (AnnihilatorLeafBudget.label_of_incident rs ks x hm r hr side).symm.trans (beq_iff_eq.mp eq)
    have len : (tags rs x).length=1 := (degree_eq rs x).trans deg
    obtain ⟨v,hv⟩ := List.length_eq_one_iff.mp len
    have tm := (tag_iff rs x t).mpr ⟨r,hr,et,side⟩
    rw [hv] at tm
    refine List.mem_filter.mpr ⟨inside,beq_iff_eq.mpr ?_⟩
    simpa [hv] using (show v=t from (List.mem_singleton.mp tm).symm)
  have count := (List.filter_sublist.nodup (AllLeafFailures.leaves_nodup rs ks)).length_le_of_subset sub
  have slots := StarWalshDual.slots rs ks nd he hk t nz
  simp only [leaf,count_indicator] at slots
  unfold slotLimit
  omega

omit [DecidableEq LinVec] in
private theorem element {V : Type} (xs : List V) (x : V) (hx : x∈xs) (w : V→Nat) :
    w x≤sumList w xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl|hm
    · simp
    · exact Nat.le_trans (ih hm) (Nat.le_add_left _ _)

/-- All compatible leaves fit into one bounded bin for each compatible tag.
Every remaining leaf consumes a genuine failure at a near character. -/
theorem covered_leaves (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f,selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs,r.u∈ks ∧ r.v∈ks)
    (c : Nat) (hc : c≤C rs ks) :
    (AllLeafFailures.leaves rs ks).length≤
      (AllLeafFailures.compatibleTags (AllLeafFailures.high rs ks)).length*slotLimit rs.length c ks.length (B rs ks)+
      sumList (AllLeafFailures.misses rs ks) (AllLeafFailures.near rs ks) := by
  classical
  let ls := AllLeafFailures.leaves rs ks
  let labs := AllLeafFailures.compatibleTags (AllLeafFailures.high rs ks)
  let tag := fun x => (AllLeafFailures.label rs x).tag
  let fail := fun x => b2n (decide (tag x∉labs))
  let hits := fun (x : LinVec) (t : F) => b2n (tag x==t)
  have split := sumList_le (fun _ => 1) (fun x => sumList (hits x) labs + fail x) ls (by
    intro x _
    by_cases h : tag x∈labs
    · have m := element labs (tag x) h (hits x)
      have one : hits x (tag x)=1 := by simp [hits,b2n]
      omega
    · simp [fail,h,b2n])
  rw [sumList_const,Nat.one_mul,sumList_add,swap] at split
  have mult (t) (ht : t∈labs) :
      sumList (fun x => hits x t) ls≤slotLimit rs.length c ks.length (B rs ks) := by
    change sumList (fun x => b2n (tag x==t)) ls≤_
    rw [count_indicator]
    exact count_tag rs ks nd he hk c hc t (of_decide_eq_true (List.mem_filter.mp ht).2).1
  have bounds := sumList_le (fun t => sumList (fun x => hits x t) ls)
    (fun _ => slotLimit rs.length c ks.length (B rs ks)) labs mult
  rw [sumList_const,Nat.mul_comm] at bounds
  have bad := AllLeafFailures.incompatible_leaf_count rs ks he hk
  have eq : sumList fail ls=(ls.filter (fun x => decide (tag x∉labs))).length := count_indicator _ _
  omega

end Matmul4x4.Proofs.LeafSlotBound
