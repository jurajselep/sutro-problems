import Matmul4x4.Proofs.CharacterRows
import Matmul4x4.Proofs.CharacterCount

namespace Matmul4x4.Proofs.CharacterIntersection

open Pigeonhole Algebra CharacterRows

def parity {α : Type} (xs : List α) (f : α → Bool) : Bool :=
  xs.foldr (fun x a => bxor (f x) a) false

@[simp] theorem parity_nil {α : Type} (f : α → Bool) : parity [] f = false := rfl
@[simp] theorem parity_cons {α : Type} (x : α) (xs : List α) (f : α → Bool) :
    parity (x :: xs) f = bxor (f x) (parity xs f) := rfl

theorem parity_congr {α : Type} (xs : List α) {f g : α → Bool}
    (h : ∀ x ∈ xs, f x = g x) : parity xs f = parity xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [parity_cons, parity_cons, h a (by simp), ih (fun x hx => h x (List.Mem.tail _ hx))]

@[simp] theorem parity_false {α : Type} (xs : List α) :
    parity xs (fun _ => false) = false := by
  induction xs <;> simp [*, bxor]

theorem parity_xor {α : Type} (xs : List α) (f g : α → Bool) :
    parity xs (fun x => bxor (f x) (g x)) = bxor (parity xs f) (parity xs g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [parity_cons, ih]
    cases f a <;> cases g a <;> cases parity xs f <;> cases parity xs g <;> rfl

theorem parity_and {α : Type} (xs : List α) (f : α → Bool) (b : Bool) :
    parity xs (fun x => f x && b) = (parity xs f && b) := by
  cases b <;> simp

theorem parity_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Bool) :
    parity xs (fun x => parity ys (f x)) = parity ys (fun y => parity xs (fun x => f x y)) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [parity_cons, parity_xor, ih]

def applyForm (q : QuadForm) (v : LinVec) : LinVec :=
  fun i => parity (finList 32) (fun j => q i j && v j)

def mulForm (q r : QuadForm) : QuadForm :=
  fun i j => parity (finList 32) (fun k => q i k && r k j)

theorem applyForm_comp (q r : QuadForm) (v : LinVec) :
    applyForm q (applyForm r v) = applyForm (mulForm q r) v := by
  funext i
  unfold applyForm mulForm
  calc
    _ = parity (finList 32) (fun j => parity (finList 32)
        (fun k => (q i j && r j k) && v k)) := by
      apply parity_congr
      intro j _
      rw [Bool.and_comm (q i j), ← parity_and]
      apply parity_congr
      intro k _
      cases q i j <;> cases r j k <;> cases v k <;> rfl
    _ = _ := by rw [parity_swap]; simp only [parity_and]

theorem applyForm_id (v : LinVec) : applyForm (fun i j => i == j) v = v := by
  funext i
  unfold applyForm
  have aux : ∀ (xs : List (Fin 32)), xs.Nodup →
      parity xs (fun j => (i == j) && v j) = (decide (i ∈ xs) && v i) := by
    intro xs hn
    induction xs with
    | nil => rfl
    | cons j xs ih =>
      rw [parity_cons, ih (List.nodup_cons.mp hn).2]
      by_cases h : i = j
      · subst j
        simp [(List.nodup_cons.mp hn).1, bxor_false]
      · simp [beq_false_of_ne h, h, false_bxor]
  rw [aux _ (by decide : (finList 32).Nodup)]
  simp [mem_finList]

theorem applyForm_add (q r : QuadForm) (v : LinVec) :
    applyForm (qAdd q r) v = vAdd (applyForm q v) (applyForm r v) := by
  funext i
  unfold applyForm vAdd qAdd
  rw [← parity_xor]
  apply parity_congr
  intro j _
  cases q i j <;> cases r i j <;> cases v j <;> rfl

theorem applyForm_wedge (u v x : LinVec) :
    applyForm (wedge u v) x =
      vAdd (vScale (parity (finList 32) (fun j => v j && x j)) u)
           (vScale (parity (finList 32) (fun j => u j && x j)) v) := by
  funext i
  unfold applyForm wedge vScale vAdd
  dsimp only
  rw [← parity_and, ← parity_and, ← parity_xor]
  apply parity_congr
  intro j _
  cases u i <;> cases v i <;> cases u j <;> cases v j <;> cases x j <;> rfl

theorem apply_selected_span (f : Fin 16) (rs : List Row) (ks : List LinVec) (x : LinVec)
    (h : ∀ r ∈ rs, charBit f r.tag = true → InSpan linXorMod ks (applyForm (wedge r.u r.v) x)) :
    InSpan linXorMod ks (applyForm (selected f rs) x) := by
  induction rs with
  | nil =>
    have hz : applyForm (selected f []) x = vZero := by funext i; simp [applyForm, selected, qZero, vZero]
    rw [hz]
    exact inSpan_zero linXorMod ks
  | cons r rs ih =>
    by_cases hb : charBit f r.tag = true
    · rw [selected, if_pos hb, applyForm_add]
      exact inSpan_add linXorMod ks (h r (by simp) hb) (ih (fun a ha => h a (by simp [ha])))
    · rw [selected, if_neg hb]
      exact ih (fun a ha => h a (by simp [ha]))


end Matmul4x4.Proofs.CharacterIntersection
