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
  | cons a xs ih => rw [parity_cons, parity_cons, h a (by simp), ih (by aesop)]

@[simp] theorem parity_false {α : Type} (xs : List α) :
    parity xs (fun _ => false) = false := by
  induction xs <;> simp [*]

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
      rw [Bool.and_left_comm (q i j)]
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
        simp [(List.nodup_cons.mp hn).1]
      · simp [h]
  rw [aux _ (noDup_finList 32)]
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

def invChar (f : Fin 16) : Fin 16 :=
  ([0,1,9,14,13,11,7,6,15,2,12,5,10,4,3,8] : List (Fin 16))[f.val]!

def blockForm (A : Fin 4 → Fin 4 → Bool) (i j : Fin 32) : Bool :=
  if hi : i.val < 16 then
    if j.val < 16 then false
    else (i.val % 4 == (j.val - 16) / 4) &&
      A ⟨i.val / 4, by omega⟩ ⟨(j.val - 16) % 4, by omega⟩
  else
    if hj : j.val < 16 then (j.val % 4 == (i.val - 16) / 4) &&
      A ⟨j.val / 4, by omega⟩ ⟨(i.val - 16) % 4, by omega⟩
    else false

def form (f : Fin 16) : QuadForm := blockForm (f16Mat f)

def invForm (f : Fin 16) : QuadForm := blockForm (fun i j => f16Mat (invChar f) j i)

private def blockBit (i j : Fin 32) (idx : Fin 16) : Bool :=
  blockForm (fun a b => (4 * a.val + b.val == idx.val)) i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blockBitsAll :
    (finList 32).all (fun i => (finList 32).all (fun j =>
      (finList 16).all (fun k =>
        cOut ⟨k.val / 4, by omega⟩ ⟨k.val % 4, by omega⟩ i j == blockBit i j k))) = true := by decide

private theorem parity_lookup {n : Nat} (k : Fin n) (A : Fin n → Bool) :
    parity (finList n) (fun t => (t.val == k.val) && A t) = A k := by
  have aux : ∀ (xs : List (Fin n)), xs.Nodup →
      parity xs (fun t => (t.val == k.val) && A t) = (decide (k ∈ xs) && A k) := by
    intro xs hn
    induction xs with
    | nil => rfl
    | cons t xs ih =>
      rw [parity_cons, ih (List.nodup_cons.mp hn).2]
      by_cases h : t = k
      · subst t
        simp [(List.nodup_cons.mp hn).1]
      · have hv : t.val ≠ k.val := fun e => h (Fin.ext e)
        simp [h, hv, eq_comm]
  rw [aux _ (noDup_finList n)]
  simp [mem_finList]

theorem form_eq (f : Fin 16) : form f = omegaMat4 (f16Mat f) := by
  funext i j
  unfold form omegaMat4
  let A := f16Mat f
  let coeff : Fin 16 → Bool := fun k => A ⟨k.val / 4, by omega⟩ ⟨k.val % 4, by omega⟩
  have hp (xs : List (Fin 16)) :
      (xs.foldr (fun idx acc =>
        qAdd (qScale (coeff idx) (cOut ⟨idx.val / 4, by omega⟩
          ⟨idx.val % 4, by omega⟩)) acc) qZero) i j =
        parity xs (fun k => blockBit i j k && coeff k) := by
    induction xs with
    | nil => rfl
    | cons k xs ih =>
      have h := eq_of_beq (forall_fin_of_all _ (forall_fin_of_all _
        (forall_fin_of_all _ blockBitsAll i) j) k)
      simp only [List.foldr_cons, parity_cons, qAdd, qScale, ih]
      rw [h, Bool.and_comm (coeff k)]
  change blockForm A i j = _
  rw [show (finList 16 |>.foldr _ _) i j = _ from hp _]
  have lookup (a b : Fin 4) (same : Bool) :
      parity (finList 16) (fun k => (same && (4 * a.val + b.val == k.val)) && coeff k)
        = (same && A a b) := by
    let k : Fin 16 := ⟨4 * a.val + b.val, by omega⟩
    have hh := parity_lookup k coeff
    have hc : coeff k = A a b := by
      unfold coeff k
      congr 1 <;> apply Fin.ext <;> simp <;> omega
    cases same
    · simp
    · simp only [Bool.true_and]
      rw [← hc, ← hh]
      apply parity_congr
      intro t _
      rw [Bool.beq_comm]
  unfold blockBit blockForm
  split <;> split <;> first | simp | apply Eq.symm; exact lookup _ _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem invRowAll (f : Fin 16) (hf : 0 < f.val) :
    (finList 32).all (fun i => (finList 32).all (fun j =>
      mulForm (form f) (invForm f) i j == (i == j))) = true := by
  have h : f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4 ∨ f = 5 ∨ f = 6 ∨ f = 7 ∨ f = 8 ∨
           f = 9 ∨ f = 10 ∨ f = 11 ∨ f = 12 ∨ f = 13 ∨ f = 14 ∨ f = 15 := by
    omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem apply_inverse (f : Fin 16) (hf : 0 < f.val) (x : LinVec) :
    applyForm (form f) (applyForm (invForm f) x) = x := by
  rw [applyForm_comp]
  have hm : mulForm (form f) (invForm f) = fun i j => i == j := by
    funext i j
    exact eq_of_beq (forall_fin_of_all _ (forall_fin_of_all _ (invRowAll f hf) i) j)
  rw [hm, applyForm_id]

end Matmul4x4.Proofs.CharacterIntersection
