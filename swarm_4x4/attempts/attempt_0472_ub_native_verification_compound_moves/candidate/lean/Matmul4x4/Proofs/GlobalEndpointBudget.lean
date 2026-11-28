import Matmul4x4.Proofs.EndpointStarBudget
import Matmul4x4.Proofs.PhysicalCharacterBudget

namespace Matmul4x4.Proofs.GlobalEndpointBudget
open Pigeonhole Algebra CharacterRows CharacterIntersection TaggedAdjacency EndpointStarBudget
open PhysicalCharacterBudget
variable {V : Type} [DecidableEq V]

def star (x : V) (xs : List (V × F)) := (xs.filter (fun t => t.1==x)).map Prod.snd

private theorem star_drop (k x : V) (ne : x ≠ k) (xs : List (V × F)) :
    star x (xs.filter (fun o => !(o.1==k))) = star x xs := by
  unfold star
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro a _
  by_cases he : a.1=x <;> simp [he,ne]

theorem active_filter (ks : List V) (xs : List (V × F)) (nd : ks.Nodup) (f : F) :
    CharacterCount.activeKeys charBit f ks xs = ks.filter (fun k => (star k xs).any (charBit f)) := by
  induction ks generalizing xs with
  | nil => rfl
  | cons k ks ih =>
    have hn := List.nodup_cons.mp nd
    let rest := xs.filter (fun o => !(o.1==k))
    have t := ih rest hn.2
    have eq : ks.filter (fun x => (star x rest).any (charBit f)) =
        ks.filter (fun x => (star x xs).any (charBit f)) := by
      apply List.filter_congr
      intro x hx
      rw [show star x rest=star x xs from star_drop k x (fun e => hn.1 (e ▸ hx)) xs]
    change (if (star k xs).any (charBit f) then k :: CharacterCount.activeKeys charBit f ks rest
      else CharacterCount.activeKeys charBit f ks rest) = _
    rw [t,eq]
    simp only [List.filter_cons]

omit [DecidableEq V] in
theorem count_indicator (xs : List V) (p : V → Bool) :
    sumList (fun x => b2n (p x)) xs = (xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList_cons,ih]
    cases h : p x <;> simp [b2n,h,Nat.add_comm]

private theorem singleton_hit (ks : List V) (x : V) :
    sumList (fun k => b2n (x==k)) ks = ks.count x := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [sumList_cons,ih]
    by_cases h : x=k
    · subst x; simp [b2n,Nat.add_comm]
    · simp [b2n,h,Ne.symm h]

private theorem star_length (x : V) (xs : List (V × F)) :
    (star x xs).length = sumList (fun o => b2n (o.1==x)) xs := by
  simp [star,count_indicator]

theorem endpoint_total (ks : List V) (xs : List (V × F)) (nd : ks.Nodup)
    (cover : ∀ o∈xs, o.1∈ks) : sumList (fun x => (star x xs).length) ks = xs.length := by
  simp only [star_length,swap ks xs,singleton_hit]
  have eq := sumList_le (fun o : V × F => ks.count o.1) (fun _ => 1) xs (fun o ho =>
    Nat.le_of_eq (List.nodup_iff_count_of_mem.mp nd _ (cover o ho)))
  have rev := sumList_le (fun _ => 1) (fun o : V × F => ks.count o.1) xs (fun o ho =>
    Nat.le_of_eq (List.nodup_iff_count_of_mem.mp nd _ (cover o ho)).symm)
  simp only [sumList_const,Nat.one_mul] at eq rev
  omega

variable [DecidableEq LinVec]

def tags (rs : List Row) (x : LinVec) := star x (occurrences rs)

theorem degree_total (ks : List LinVec) (rs : List Row) (nd : ks.Nodup)
    (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks) :
    sumList (fun x => (tags rs x).length) ks = 2*rs.length := by
  have h := endpoint_total ks (occurrences rs) nd (by
    intro o ho
    rcases List.mem_append.mp ho with h|h
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h; exact (cover r hr).1
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h; exact (cover r hr).2)
  simpa [tags,occurrences,Nat.two_mul] using h

theorem incidence_total (ks : List LinVec) (rs : List Row) (nd : ks.Nodup) :
    sumList (fun f => (active rs f ks).length) (finList 16) =
      sumList (fun k => weight (tags rs k)) ks := by
  simp only [active, active_filter ks _ nd, ←count_indicator, weight, tags, swap (finList 16) ks]

def major (size : F → Nat) := (finList 16).filter (fun f => decide (34 ≤ size f))
def near (size : F → Nat) := (finList 16).filter (fun f => decide (size f=33))

omit [DecidableEq LinVec] in
theorem active_floor (size : F → Nat) (full : ∀ f, 0<f.val → 32 ≤ size f) :
    480 + 2*(major size).length + (near size).length ≤ sumList size (finList 16) := by
  let base := fun f : F => if f=0 then 0 else 32
  let high := fun f => b2n (decide (34 ≤ size f))
  let mid := fun f => b2n (decide (size f=33))
  have lower := sumList_le (fun f => (base f+(high f+high f))+mid f) size (finList 16) (by
    intro f _
    by_cases hz : f=0
    · subst f
      by_cases hm : 34 ≤ size 0 <;> by_cases hu : size 0=33 <;> simp [base,high,mid,b2n,hm,hu] <;> omega
    · have lo := full f (Nat.pos_of_ne_zero (fun h => hz (Fin.ext h)))
      by_cases hm : 34 ≤ size f <;> by_cases hu : size f=33 <;> simp [base,high,mid,b2n,hz,hm,hu] <;> omega)
  have hb : sumList base (finList 16)=480 := by decide
  simp only [sumList_add,hb,high,mid,count_indicator] at lower
  change 480 + 2*_ + _ ≤ _
  dsimp [major,near]
  omega

theorem local_saturation (ks : List LinVec) (rs : List Row) (nd : ks.Nodup)
    (he : ∀ f, selected f rs = omegaMat4 (f16Mat f)) (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (tight : let n := fun f => (active rs f ks).length
      sumList (fun k => cap (tags rs k).length) ks ≤ 480 + 2*(major n).length + (near n).length) :
    ∀ k∈ks, weight (tags rs k)=cap (tags rs k).length := by
  let n := fun f => (active rs f ks).length
  have full (f : F) (hf : 0<f.val) : 32 ≤ n f := by
    obtain ⟨_,hab,hba⟩ := f16Mat_invertible f hf
    apply invertible_mat4_imDim_32 hab hba
    intro i; rw [← he]; exact InverseLeaf.selected_iota _ _ _ (active_cover rs f ks cover) i
  have lower := active_floor n full
  have eq := incidence_total ks rs nd
  apply point_eq ks _ _ (fun k _ => weight_le _)
  exact Nat.le_trans tight (Nat.le_trans lower (Nat.le_of_eq eq))

end Matmul4x4.Proofs.GlobalEndpointBudget
