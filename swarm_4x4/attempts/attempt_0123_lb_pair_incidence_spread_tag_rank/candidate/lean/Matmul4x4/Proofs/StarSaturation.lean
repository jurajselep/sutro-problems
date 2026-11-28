import Matmul4x4.Proofs.CharacterRows

namespace Matmul4x4.Proofs.StarSaturation
open Pigeonhole CharacterRows

/-- One star contains one tag for each incident product slot, with multiplicities. -/
def visits (f : Fin 16) (s : List (Fin 16)) := b2n (s.any (charBit f))
def coverage (s : List (Fin 16)) := sumList (fun f => visits f s) (finList 16)
def active (stars : List (List (Fin 16))) (f : Fin 16) := sumList (visits f) stars

def proper : List (Fin 16) → Bool
  | [a] => a != 0
  | [a,b] => a != 0 && b != 0 && a != b
  | _ => false

private theorem zero_test : (finList 16).all (fun a => !(charBit 0 a)) = true := by decide
private theorem one_test : (finList 16).all (fun a => decide
    (coverage [a] ≤ 8 ∧ (coverage [a] = 8 → proper [a] = true))) = true := by decide
private theorem two_test : (finList 16).all (fun a => (finList 16).all (fun b => decide
    (coverage [a,b] ≤ 12 ∧ (coverage [a,b] = 12 → proper [a,b] = true)))) = true := by decide

private theorem visit_le (s : List (Fin 16)) : coverage s ≤ 15 := by
  have h := sumList_le (fun f => visits f s) (fun f : Fin 16 => if f.val = 0 then 0 else 1)
    (finList 16) (by
      intro f _
      by_cases he : f.val = 0
      · have heq : f = 0 := Fin.ext he
        subst f
        have hn : s.any (charBit 0) = false := by
          apply Bool.eq_false_iff.mpr
          intro hx
          obtain ⟨a,_,ha⟩ := List.any_eq_true.mp hx
          have h0 := forall_fin_of_all _ zero_test a
          simp [ha] at h0
        simp [visits, hn, b2n]
      · simp only [he, ↓reduceIte, visits, b2n]; split <;> omega)
  have he : sumList (fun f : Fin 16 => if f.val = 0 then 0 else 1) (finList 16) = 15 := by decide
  exact Nat.le_trans h (Nat.le_of_eq he)

private theorem local_bound (s : List (Fin 16)) :
    coverage s ≤ 4 + 4*s.length ∧ (coverage s = 4 + 4*s.length → proper s = true) := by
  match s with
  | [] => decide
  | [a] => exact of_decide_eq_true (forall_fin_of_all _ one_test a)
  | [a,b] => exact of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ two_test a) b)
  | a::b::c::xs =>
    have h := visit_le (a::b::c::xs)
    simp only [List.length_cons]
    exact ⟨by omega, by omega⟩

private theorem sum_swap {α β : Type} (w : α → β → Nat) (as : List α) (bs : List β) :
    sumList (fun a => sumList (w a) bs) as = sumList (fun b => sumList (fun a => w a b) as) bs := by
  induction as with
  | nil => simp [sumList_const]
  | cons a as ih => simp [sumList_add, ih]

private theorem all_tight {α : Type} (xs : List α) (lo hi : α → Nat)
    (h : ∀ x ∈ xs, lo x ≤ hi x) (he : sumList hi xs ≤ sumList lo xs) :
    ∀ x ∈ xs, lo x = hi x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hh := h a (.head _)
    have ht (x) (hx : x ∈ xs) := h x (.tail a hx)
    have hs := sumList_le lo hi xs ht
    simp only [sumList_cons] at he
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · exact ih ht (by omega) x hmem

/-- At D + 2P = 120, the scalar incidence inequalities make every single
character and every individual operand star tight, including repeated slots. -/
theorem saturated (stars : List (List (Fin 16))) (P : Nat)
    (he : stars.length + 2*P = 120) (hend : sumList List.length stars = 2*P)
    (hfull : ∀ f : Fin 16, 0 < f.val → 32 ≤ active stars f) :
    (∀ f : Fin 16, 0 < f.val → active stars f = 32) ∧
    (∀ s ∈ stars, proper s = true) := by
  let low (f : Fin 16) := if f.val = 0 then 0 else 32
  let high (s : List (Fin 16)) := 4+4*s.length
  have hlo (f : Fin 16) (_ : f ∈ finList 16) : low f ≤ active stars f := by
    unfold low; split <;> first | omega | apply hfull _; omega
  have hhi (s) (_ : s ∈ stars) : coverage s ≤ high s := (local_bound s).1
  have l480 : sumList low (finList 16) = 480 := by decide
  have high_val (xs : List (List (Fin 16))) : sumList high xs = 4*xs.length+4*sumList List.length xs := by
    induction xs with
    | nil => rfl
    | cons s xs ih => simp only [sumList_cons, List.length_cons, ih, high]; omega
  have h480 : sumList high stars = 480 := by rw [high_val]; omega
  have trans := sum_swap visits (finList 16) stars
  change sumList (active stars) (finList 16) = sumList coverage stars at trans
  have hl := sumList_le _ _ _ hlo
  have hu := sumList_le _ _ _ hhi
  constructor
  · intro f hf
    have h := all_tight _ _ _ hlo (by omega) f (mem_finList _)
    exact h.symm.trans (if_neg (Nat.ne_of_gt hf))
  · intro s hs
    exact (local_bound s).2 (all_tight _ _ _ hhi (by omega) s hs)

end Matmul4x4.Proofs.StarSaturation
