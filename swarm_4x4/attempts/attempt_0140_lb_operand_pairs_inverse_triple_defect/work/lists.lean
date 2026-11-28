import Matmul4x4.Proofs.LeafCharacterInverses
import Matmul4x4.Proofs.InverseLeaf

namespace Matmul4x4.Proofs.InverseTripleSurplus
open Pigeonhole Algebra CharacterRows CharacterIntersection InverseLeaf

abbrev F := Fin 16

private def bad (size : F → Nat) : List F := (finList 16).filter (fun f => decide (32 < size f))

private theorem indicator {α : Type} (xs : List α) (p : α → Bool) :
    sumList (fun x => if p x then 1 else 0) xs = (xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [sumList_cons,ih,h,Nat.add_comm]

theorem active_budget (size : F → Nat) (hp : ∀ f, 0 < f.val → 32 ≤ size f) :
    480 + (bad size).length ≤ sumList size (finList 16) := by
  have h := sumList_le (fun f : F => (if f.val=0 then 0 else 32) +
        (if decide (32 < size f) then 1 else 0)) size (finList 16) (by
    intro f _
    by_cases z : f.val=0
    · by_cases h : 32 < size f <;> simp [z,h] <;> omega
    · have l := hp f (by omega)
      by_cases h : 32 < size f <;> simp [z,h] <;> omega)
  have base : sumList (fun f : F => if f.val=0 then 0 else 32) (finList 16) = 480 := by decide
  rw [sumList_add, base, indicator] at h
  exact h

private theorem pad (xs : List F) (hx : xs.length ≤ 3) :
    ∃ a b c : F, ∀ f ∈ xs, f ∈ [a,b,c] := by
  cases xs with
  | nil => exact ⟨0,0,0,by simp⟩
  | cons a xs =>
    cases xs with
    | nil => exact ⟨a,0,0,by simp⟩
    | cons b xs =>
      cases xs with
      | nil => exact ⟨a,b,0,by simp⟩
      | cons c xs =>
        cases xs with
        | nil => exact ⟨a,b,c,fun _ h =>h⟩
        | cons _ _ => simp at hx

private theorem point_eq_of_sum_le {β : Type} {p q : β → Nat} (xs : List β)
    (hle : ∀ x ∈ xs, p x ≤ q x) (hs : sumList q xs ≤ sumList p xs) :
    ∀ x ∈ xs, p x = q x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := hle a (by simp)
    have ht (x) (hx : x ∈ xs) := hle x (List.Mem.tail _ hx)
    have htail := sumList_le p q xs ht
    simp only [sumList_cons] at hs
    intro x hx
    rcases List.mem_cons.mp hx with h|h
    · subst x; omega
    · exact ih ht (by omega) x h


private theorem exactly_four (xs : List F) (h : xs.length=4) :
    ∃ a b c d, xs=[a,b,c,d] := by
  rcases xs with _|⟨a,xs⟩ <;> simp at h
  rcases xs with _|⟨b,xs⟩ <;> simp at h
  rcases xs with _|⟨c,xs⟩ <;> simp at h
  rcases xs with _|⟨d,xs⟩ <;> simp at h
  subst xs
  exact ⟨a,b,c,d,rfl⟩


theorem verify (size : F→Nat) (hp : ∀ f, 0<f.val→32≤size f) (ht : sumList size (finList 16)=484) (hlen : (bad size).length=4) : True := by
  obtain ⟨a,b,c,d,hset⟩ := exactly_four _ hlen
  let base : F → Nat := fun f => if f.val=0 then 0 else 32
  let obs : F → Nat := fun f => if decide (32<size f) then 1 else 0
  have hs : ∀ f, size f = base f + obs f := by
    have hbase : sumList base (finList 16)=480 := by decide
    have hobs : sumList obs (finList 16)=(bad size).length := indicator _ _
    have sum : sumList (fun x => base x + obs x) (finList 16)=484 := by rw [sumList_add,hbase,hobs,hlen]
    intro f
    symm
    apply point_eq_of_sum_le (finList 16) (fun z _ => ?_) (by omega) f (mem_finList f)
    change (if z.val=0 then 0 else 32) + (if decide (32<size z) then 1 else 0) ≤ size z
    by_cases h : z.val=0
    · rw [if_pos h]
      by_cases h' : 32<size z <;> simp [h'] <;> omega
    · rw [if_neg h]
      have hh := hp z (by omega)
      by_cases h' : 32<size z <;> simp [h'] <;> omega
  have hobs (f : F) : obs f = (bad size).count f := by
    have nn : (finList 16).Nodup := by decide
    have nd : (bad size).Nodup := nn.filter _
    rw [nd.count]
    simp [obs,bad,mem_finList]
  have hdec (f : F) : size f = (if f.val=0 then 0 else 32) +
      (if f=a then 1 else 0) + (if f=b then 1 else 0) +
      (if f=c then 1 else 0) + (if f=d then 1 else 0) := by
    rw [hs,hobs,hset]
    simp only [base,List.count_cons,List.count_nil,beq_iff_eq]
    grind
  trivial

end Matmul4x4.Proofs.InverseTripleSurplus
