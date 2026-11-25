import Matmul4x4.Locked.Spec
import Matmul4x4.Proofs.Basic
import Matmul4x4.Proofs.Algebra
import Matmul4x4.Proofs.QuadAddBound

namespace Matmul4x4.Proofs.MulBound

open Matmul4x4.Spec
open Matmul4x4.Proofs.Basic
open Matmul4x4.Proofs.Algebra
open Matmul4x4.Proofs.QuadAddBound

/-! ## 1. Spanning `finalMem` from `stepProds otherSteps` Alone -/

def stepProds : List OtherStep → List Poly
  | [] => []
  | .nonMul _ :: rest => stepProds rest
  | .prodMul _ _ _ _ prod :: rest => prod :: stepProds rest

theorem mulProdsAll_subset (acc : List Poly) (sts : List OtherStep) :
    ∀ m, InList m (mulProdsAll acc sts) → InList m (stepProds sts ++ acc) := by
  induction sts generalizing acc with
  | nil =>
    intro m hm; exact hm
  | cons st rest ih =>
    cases st with
    | nonMul _ =>
      intro m hm
      exact ih acc m hm
    | prodMul s1 s2 v1 v2 prod =>
      intro m hm
      have h1 := ih (prod :: acc) m hm
      cases (inList_append_iff m (stepProds rest) (prod :: acc)).mp h1 with
      | inl hl =>
        exact (inList_append_iff m (prod :: stepProds rest) acc).mpr (Or.inl (Or.inr hl))
      | inr hr =>
        cases hr with
        | inl heq =>
          exact (inList_append_iff m (prod :: stepProds rest) acc).mpr (Or.inl (Or.inl heq))
        | inr hacc =>
          exact (inList_append_iff m (prod :: stepProds rest) acc).mpr (Or.inr hacc)

theorem inPool_to_quadSpan_muls {mulProds stack : List Poly}
    (hgs : GoodStack mulProds stack) :
    ∀ x, InPool mulProds stack x → InQuadSpan mulProds x := by
  induction stack with
  | nil =>
    intro x hx
    cases hx with
    | inl hz =>
      refine ⟨mulProds.map (fun _ => false), map_len _ mulProds, fun z z' => ?_⟩
      rw [hz z z']
      have hz0 : ∀ ms : List Poly, evalXorList z z' ms (ms.map (fun _ => false)) = false := by
        intro ms
        induction ms with
        | nil => rfl
        | cons _ rms ihr => dsimp only [List.map, evalXorList]; rw [ihr]; rfl
      exact (hz0 mulProds).symm
    | inr hmw =>
      cases hmw with
      | inl hm =>
        obtain ⟨m, hm_in, hxm⟩ := hm
        exact inQuadSpan_quadEq hxm (inQuadSpan_mem hm_in)
      | inr hw => obtain ⟨_, hf, _⟩ := hw; cases hf
  | cons r older ih =>
    obtain ⟨hgo, u, v, hu, hv, hom_r⟩ := hgs
    have ih_old := ih hgo
    have hr_sp : InQuadSpan mulProds r :=
      inQuadSpan_add (ih_old u hu) (ih_old v hv) hom_r
    intro x hx
    cases hx with
    | inl hz => exact ih_old x (Or.inl hz)
    | inr hmw =>
      cases hmw with
      | inl hm => exact ih_old x (Or.inr (Or.inl hm))
      | inr hw =>
        obtain ⟨w, hw_in, hxw⟩ := hw
        cases hw_in with
        | inl heq =>
          rw [heq] at hxw
          exact inQuadSpan_quadEq hxw hr_sp
        | inr hr_in =>
          exact ih_old x (Or.inr (Or.inr ⟨w, hr_in, hxw⟩))

theorem list_append_nil_poly (xs : List Poly) : xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons a rs ihr => change a :: (rs ++ []) = a :: rs; rw [ihr]

theorem stepProds_isRank2 {sts : List OtherStep}
    (hval : ∀ st, InList st sts → stepValid st) :
    ∀ m, InList m (mulProdsAll [] sts) → IsRank2Fun (fun z z' => omegaPoly z z' m) := by
  have hrec : ∀ sts' : List OtherStep, (∀ st, InList st sts' → stepValid st) →
      ∀ m, InList m (stepProds sts') → IsRank2Fun (fun z z' => omegaPoly z z' m) := by
    intro sts'
    induction sts' with
    | nil => intro _ _ hm; cases hm
    | cons st rest ih =>
      intro hv m hm
      cases st with
      | nonMul _ =>
        exact ih (fun s hs => hv s (Or.inr hs)) m hm
      | prodMul s1 s2 v1 v2 prod =>
        cases hm with
        | inl heq =>
          rw [heq]
          have hst := hv (.prodMul s1 s2 v1 v2 prod) (Or.inl rfl)
          exact ⟨fun z => linEval z v1, fun z => linEval z v2, hst.2.2.2.2.2⟩
        | inr hr =>
          exact ih (fun s hs => hv s (Or.inr hs)) m hr
  intro m hm
  have hsub := mulProdsAll_subset [] sts m hm
  rw [list_append_nil_poly] at hsub
  exact hrec sts hval m hsub

/-! ## 2. Field $\mathbb{F}_{16} \subseteq M_4(\mathbb{F}_2)$ Companion Matrices & Inverses -/

abbrev B4 := Bool × Bool × Bool × Bool

def f16List : List B4 :=
  [(true,  false, false, false),
   (false, true,  false, false),
   (true,  true,  false, false),
   (false, false, true,  false),
   (true,  false, true,  false),
   (false, true,  true,  false),
   (true,  true,  true,  false),
   (false, false, false, true),
   (true,  false, false, true),
   (false, true,  false, true),
   (true,  true,  false, true),
   (false, false, true,  true),
   (true,  false, true,  true),
   (false, true,  true,  true),
   (true,  true,  true,  true)]

def m0 (i j : Nat) : Bool :=
  match i, j with
  | 0, 0 => true | 1, 1 => true | 2, 2 => true | 3, 3 => true
  | _, _ => false

def m1 (i j : Nat) : Bool :=
  match i, j with
  | 0, 3 => true
  | 1, 0 => true | 1, 3 => true
  | 2, 1 => true
  | 3, 2 => true
  | _, _ => false

def m2 (i j : Nat) : Bool :=
  match i, j with
  | 0, 2 => true
  | 1, 2 => true | 1, 3 => true
  | 2, 0 => true | 2, 3 => true
  | 3, 1 => true
  | _, _ => false

def m3 (i j : Nat) : Bool :=
  match i, j with
  | 0, 1 => true
  | 1, 1 => true | 1, 2 => true
  | 2, 2 => true | 2, 3 => true
  | 3, 0 => true | 3, 3 => true
  | _, _ => false

def f16Mat (t : B4) (i j : Nat) : Bool :=
  bxor (bxor (if t.1 then m0 i j else false) (if t.2.1 then m1 i j else false))
       (bxor (if t.2.2.1 then m2 i j else false) (if t.2.2.2 then m3 i j else false))

def f16Inv : B4 → B4
  | (true,  false, false, false) => (true,  false, false, false)
  | (false, true,  false, false) => (true,  false, false, true)
  | (true,  true,  false, false) => (false, true,  true,  true)
  | (false, false, true,  false) => (true,  false, true,  true)
  | (true,  false, true,  false) => (true,  true,  false, true)
  | (false, true,  true,  false) => (true,  true,  true,  false)
  | (true,  true,  true,  false) => (false, true,  true,  false)
  | (false, false, false, true)  => (true,  true,  true,  true)
  | (true,  false, false, true)  => (false, true,  false, false)
  | (false, true,  false, true)  => (false, false, true,  true)
  | (true,  true,  false, true)  => (true,  false, true,  false)
  | (false, false, true,  true)  => (false, true,  false, true)
  | (true,  false, true,  true)  => (false, false, true,  false)
  | (false, true,  true,  true)  => (true,  true,  false, false)
  | (true,  true,  true,  true)  => (false, false, false, true)
  | (false, false, false, false) => (false, false, false, false)

def matMul4 (A B : Nat → Nat → Bool) (i j : Nat) : Bool :=
  bxor (A i 0 && B 0 j)
    (bxor (A i 1 && B 1 j)
      (bxor (A i 2 && B 2 j) (A i 3 && B 3 j)))

def colY (y0 y1 y2 y3 : Bool) (k _ : Nat) : Bool :=
  match k with
  | 0 => y0 | 1 => y1 | 2 => y2 | 3 => y3 | _ => false

def rowX (x0 x1 x2 x3 : Bool) (_ k : Nat) : Bool :=
  match k with
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | _ => false

theorem f16_left_inv_all (y0 y1 y2 y3 : Bool) :
    f16List.all (fun t =>
      (matMul4 (f16Mat (f16Inv t)) (matMul4 (f16Mat t) (colY y0 y1 y2 y3)) 0 0 == y0) &&
      (matMul4 (f16Mat (f16Inv t)) (matMul4 (f16Mat t) (colY y0 y1 y2 y3)) 1 0 == y1) &&
      (matMul4 (f16Mat (f16Inv t)) (matMul4 (f16Mat t) (colY y0 y1 y2 y3)) 2 0 == y2) &&
      (matMul4 (f16Mat (f16Inv t)) (matMul4 (f16Mat t) (colY y0 y1 y2 y3)) 3 0 == y3)) = true := by
  cases y0 <;> cases y1 <;> cases y2 <;> cases y3 <;> rfl

theorem f16_right_inv_all (x0 x1 x2 x3 : Bool) :
    f16List.all (fun t =>
      (matMul4 (matMul4 (rowX x0 x1 x2 x3) (f16Mat t)) (f16Mat (f16Inv t)) 0 0 == x0) &&
      (matMul4 (matMul4 (rowX x0 x1 x2 x3) (f16Mat t)) (f16Mat (f16Inv t)) 0 1 == x1) &&
      (matMul4 (matMul4 (rowX x0 x1 x2 x3) (f16Mat t)) (f16Mat (f16Inv t)) 0 2 == x2) &&
      (matMul4 (matMul4 (rowX x0 x1 x2 x3) (f16Mat t)) (f16Mat (f16Inv t)) 0 3 == x3)) = true := by
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> rfl

theorem bool_eq_of_beq {a b : Bool} (h : (a == b) = true) : a = b := by
  cases a <;> cases b
  · rfl
  · cases h
  · cases h
  · rfl

theorem f16_recover_Y {t : B4} (ht : InList t f16List) (Y : Nat → Nat → Bool) (k j : Nat) (hk : k < 4) :
    matMul4 (f16Mat (f16Inv t)) (matMul4 (f16Mat t) Y) k j = Y k j := by
  have heq4 : matMul4 (f16Mat (f16Inv t)) (matMul4 (f16Mat t) Y) k j =
      matMul4 (f16Mat (f16Inv t)) (matMul4 (f16Mat t) (colY (Y 0 j) (Y 1 j) (Y 2 j) (Y 3 j))) k 0 := by
    unfold matMul4
    rfl
  rw [heq4]
  have hall := list_all_inList (f16_left_inv_all (Y 0 j) (Y 1 j) (Y 2 j) (Y 3 j)) t ht
  have h012 := bool_and_left hall
  have h01 := bool_and_left h012
  have h0 := bool_eq_of_beq (bool_and_left h01)
  have h1 := bool_eq_of_beq (bool_and_right h01)
  have h2 := bool_eq_of_beq (bool_and_right h012)
  have h3 := bool_eq_of_beq (bool_and_right hall)
  match k with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | _ + 4 => omega

theorem f16_recover_X {t : B4} (ht : InList t f16List) (X : Nat → Nat → Bool) (i k : Nat) (hk : k < 4) :
    matMul4 (matMul4 X (f16Mat t)) (f16Mat (f16Inv t)) i k = X i k := by
  have heq4 : matMul4 (matMul4 X (f16Mat t)) (f16Mat (f16Inv t)) i k =
      matMul4 (matMul4 (rowX (X i 0) (X i 1) (X i 2) (X i 3)) (f16Mat t)) (f16Mat (f16Inv t)) 0 k := by
    unfold matMul4
    rfl
  rw [heq4]
  have hall := list_all_inList (f16_right_inv_all (X i 0) (X i 1) (X i 2) (X i 3)) t ht
  have h012 := bool_and_left hall
  have h01 := bool_and_left h012
  have h0 := bool_eq_of_beq (bool_and_left h01)
  have h1 := bool_eq_of_beq (bool_and_right h01)
  have h2 := bool_eq_of_beq (bool_and_right h012)
  have h3 := bool_eq_of_beq (bool_and_right hall)
  match k with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | _ + 4 => omega

/-! ## 3. Probe Vectors `zA`, `zB`, `zOfVec32` & 2x2 Rank Compression -/

def zA (t : B4) (u : Nat) : Bool :=
  if u < 16 then f16Mat t (u / 4) (u % 4) else false

def zB (t : B4) (u : Nat) : Bool :=
  if 16 ≤ u ∧ u < 32 then f16Mat t ((u - 16) / 4) ((u - 16) % 4) else false

def zOfVec32 (v : List Bool) (u : Nat) : Bool :=
  if u < 32 then nthDef false v u else false

def xMatOfVec32 (v : List Bool) (i k : Nat) : Bool :=
  nthDef false v (4 * i + k)

def yMatOfVec32 (v : List Bool) (k j : Nat) : Bool :=
  nthDef false v (16 + 4 * k + j)

theorem omegaPoly_zVec32_zA (t1 : B4) (v : List Bool) {i j : Nat} (hi : i < 4) (hj : j < 4) :
    omegaPoly (zOfVec32 v) (zA t1) (cPoly i j) = matMul4 (f16Mat t1) (yMatOfVec32 v) i j := by
  rw [omegaPoly_cPoly_lt4 hi j]
  have hza_b : ∀ w, 16 ≤ w → zA t1 w = false := by
    intro w hw; unfold zA; rw [if_neg (by omega)]
  have hfalse_r : ∀ b : Bool, (b && false) = false := fun b => by cases b <;> rfl
  rw [hza_b (16 + j) (by omega), hza_b (20 + j) (by omega),
      hza_b (24 + j) (by omega), hza_b (28 + j) (by omega),
      hfalse_r, hfalse_r, hfalse_r, hfalse_r,
      bxor_false_left, bxor_false_left, bxor_false_left, bxor_false_left]
  have hza_a : ∀ k, k < 4 → zA t1 (4 * i + k) = f16Mat t1 i k := by
    intro k hk; unfold zA
    have hlt : 4 * i + k < 16 := by omega
    have hd : (4 * i + k) / 4 = i := by omega
    have hm : (4 * i + k) % 4 = k := by omega
    rw [if_pos hlt, hd, hm]
  have hzb_v : ∀ k, k < 4 → zOfVec32 v (16 + 4 * k + j) = yMatOfVec32 v k j := by
    intro k hk; unfold zOfVec32 yMatOfVec32
    rw [if_pos (by omega)]
  have ha0 : 4 * i = 4 * i + 0 := by omega
  have hb0 : 16 + j = 16 + 4 * 0 + j := by omega
  have hb1 : 20 + j = 16 + 4 * 1 + j := by omega
  have hb2 : 24 + j = 16 + 4 * 2 + j := by omega
  have hb3 : 28 + j = 16 + 4 * 3 + j := by omega
  rw [hb0, hb1, hb2, hb3,
    hzb_v 0 (by omega), hzb_v 1 (by omega), hzb_v 2 (by omega), hzb_v 3 (by omega)]
  rw [ha0, hza_a 0 (by omega)]
  have ha1 := hza_a 1 (by omega)
  have ha2 := hza_a 2 (by omega)
  have ha3 := hza_a 3 (by omega)
  rw [ha1, ha2, ha3]
  unfold matMul4
  rw [and_comm_bool (yMatOfVec32 v 0 j), and_comm_bool (yMatOfVec32 v 1 j),
      and_comm_bool (yMatOfVec32 v 2 j), and_comm_bool (yMatOfVec32 v 3 j)]

theorem omegaPoly_zVec32_zB (t2 : B4) (v : List Bool) {i j : Nat} (hi : i < 4) (hj : j < 4) :
    omegaPoly (zOfVec32 v) (zB t2) (cPoly i j) = matMul4 (xMatOfVec32 v) (f16Mat t2) i j := by
  rw [omegaPoly_cPoly_lt4 hi j]
  have hzb_a : ∀ u, u < 16 → zB t2 u = false := by
    intro u hu; unfold zB; rw [if_neg (by omega)]
  have hfalse_r : ∀ b : Bool, (b && false) = false := fun b => by cases b <;> rfl
  rw [hzb_a (4 * i) (by omega), hzb_a (4 * i + 1) (by omega),
      hzb_a (4 * i + 2) (by omega), hzb_a (4 * i + 3) (by omega),
      hfalse_r, hfalse_r, hfalse_r, hfalse_r,
      bxor_false_right, bxor_false_right, bxor_false_right, bxor_false_right]
  have hzb_b : ∀ k, k < 4 → zB t2 (16 + 4 * k + j) = f16Mat t2 k j := by
    intro k hk; unfold zB
    have hbnd : 16 ≤ 16 + 4 * k + j ∧ 16 + 4 * k + j < 32 := by omega
    have hd : (16 + 4 * k + j - 16) / 4 = k := by omega
    have hm : (16 + 4 * k + j - 16) % 4 = j := by omega
    rw [if_pos hbnd, hd, hm]
  have hza_v : ∀ k, k < 4 → zOfVec32 v (4 * i + k) = xMatOfVec32 v i k := by
    intro k hk; unfold zOfVec32 xMatOfVec32
    rw [if_pos (by omega)]
  have ha0 : 4 * i = 4 * i + 0 := by omega
  have hb0 : 16 + j = 16 + 4 * 0 + j := by omega
  have hb1 : 20 + j = 16 + 4 * 1 + j := by omega
  have hb2 : 24 + j = 16 + 4 * 2 + j := by omega
  have hb3 : 28 + j = 16 + 4 * 3 + j := by omega
  rw [hb0, hb1, hb2, hb3,
    hzb_b 0 (by omega), hzb_b 1 (by omega), hzb_b 2 (by omega), hzb_b 3 (by omega)]
  rw [ha0, hza_v 0 (by omega)]
  have hv1 := hza_v 1 (by omega)
  have hv2 := hza_v 2 (by omega)
  have hv3 := hza_v 3 (by omega)
  rw [hv1, hv2, hv3]
  rfl

def rank2x2 : Bool → Bool → Bool → Bool → Nat
  | false, false, false, false => 0
  | false, false, _,     _     => 1
  | _,     _,     false, false => 1
  | false, true,  false, true  => 1
  | true,  false, true,  false => 1
  | true,  true,  true,  true  => 1
  | _,     _,     _,     _     => 2

def tail1 {α : Type _} : List α → List α
  | [] => []
  | _ :: xs => xs

def encMul (a2 a1 b2 b1 l1 l2 : Bool) : List Bool :=
  let psi1 := bxor (l1 && a2) (a1 && l2)
  let psi2 := bxor (l1 && b2) (b1 && l2)
  if !a2 && !a1 && !b2 && !b1 then []
  else if !a2 && !a1 then [psi2]
  else if !b2 && !b1 then [psi1]
  else if (a2 == b2) && (a1 == b1) then [psi1]
  else [psi1, psi2]

def decMul (a2 a1 b2 b1 : Bool) (bits : List Bool) : (Bool × Bool) × List Bool :=
  if !a2 && !a1 && !b2 && !b1 then ((false, false), bits)
  else if !a2 && !a1 then ((false, nthDef false bits 0), tail1 bits)
  else if !b2 && !b1 then ((nthDef false bits 0, false), tail1 bits)
  else if (a2 == b2) && (a1 == b1) then
    let b := nthDef false bits 0
    ((b, b), tail1 bits)
  else
    ((nthDef false bits 0, nthDef false bits 1), tail1 (tail1 bits))

theorem encMul_len (a2 a1 b2 b1 l1 l2 : Bool) :
    (encMul a2 a1 b2 b1 l1 l2).length = rank2x2 a2 a1 b2 b1 := by
  cases a2 <;> cases a1 <;> cases b2 <;> cases b1 <;> cases l1 <;> cases l2 <;> rfl

theorem decMul_encMul (a2 a1 b2 b1 l1 l2 : Bool) (rest : List Bool) :
    decMul a2 a1 b2 b1 (encMul a2 a1 b2 b1 l1 l2 ++ rest) =
      ((bxor (l1 && a2) (a1 && l2), bxor (l1 && b2) (b1 && l2)), rest) := by
  cases a2 <;> cases a1 <;> cases b2 <;> cases b1 <;> cases l1 <;> cases l2 <;> rfl

def stepRank (t1 t2 : B4) : OtherStep → Nat
  | .nonMul _ => 0
  | .prodMul _ _ v1 v2 _ =>
    rank2x2 (linEval (zA t1) v2) (linEval (zA t1) v1)
            (linEval (zB t2) v2) (linEval (zB t2) v1)

def sumStepRank (t1 t2 : B4) : List OtherStep → Nat
  | [] => 0
  | st :: rest => stepRank t1 t2 st + sumStepRank t1 t2 rest

def encSteps (t1 t2 : B4) (z : Nat → Bool) : List OtherStep → List Bool
  | [] => []
  | .nonMul _ :: rest => encSteps t1 t2 z rest
  | .prodMul _ _ v1 v2 _ :: rest =>
    encMul (linEval (zA t1) v2) (linEval (zA t1) v1)
           (linEval (zB t2) v2) (linEval (zB t2) v1)
           (linEval z v1) (linEval z v2) ++ encSteps t1 t2 z rest

def decSteps (t1 t2 : B4) : List OtherStep → List Bool → (List Bool × List Bool)
  | [], _ => ([], [])
  | .nonMul _ :: rest, bits => decSteps t1 t2 rest bits
  | .prodMul _ _ v1 v2 _ :: rest, bits =>
    let ((p1, p2), rem) := decMul (linEval (zA t1) v2) (linEval (zA t1) v1)
                                  (linEval (zB t2) v2) (linEval (zB t2) v1) bits
    let (ps1, ps2) := decSteps t1 t2 rest rem
    (p1 :: ps1, p2 :: ps2)

theorem list_app_len {α : Type _} (xs ys : List α) :
    (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => simp only [List.nil_append, List.length_nil]; omega
  | cons _ rs ihr => simp only [List.cons_append, List.length_cons]; rw [ihr]; omega

theorem encSteps_len (t1 t2 : B4) (z : Nat → Bool) (sts : List OtherStep) :
    (encSteps t1 t2 z sts).length = sumStepRank t1 t2 sts := by
  induction sts with
  | nil => rfl
  | cons st rest ih =>
    cases st with
    | nonMul _ =>
      change (encSteps t1 t2 z rest).length = 0 + sumStepRank t1 t2 rest
      rw [ih]; omega
    | prodMul s1 s2 v1 v2 prod =>
      dsimp only [encSteps, sumStepRank, stepRank]
      rw [list_app_len, encMul_len, ih]

theorem decSteps_encSteps (t1 t2 : B4) (z : Nat → Bool) (sts : List OtherStep)
    (hval : ∀ st, InList st sts → stepValid st) :
    decSteps t1 t2 sts (encSteps t1 t2 z sts) =
      ((stepProds sts).map (fun p => omegaPoly z (zA t1) p),
       (stepProds sts).map (fun p => omegaPoly z (zB t2) p)) := by
  induction sts with
  | nil => rfl
  | cons st rest ih =>
    cases st with
    | nonMul _ =>
      exact ih (fun s hs => hval s (Or.inr hs))
    | prodMul s1 s2 v1 v2 prod =>
      have hst := hval (.prodMul s1 s2 v1 v2 prod) (Or.inl rfl)
      have hom := hst.2.2.2.2.2
      dsimp only [encSteps, decSteps, stepProds]
      rw [decMul_encMul, ih (fun s hs => hval s (Or.inr hs))]
      dsimp only [List.map]
      rw [hom z (zA t1), hom z (zB t2)]

theorem list32_ext {v : List Bool} (hv : v.length = 32) :
    symVars32.map (fun u => nthDef false v u) = v := by
  cases v with | nil => cases hv | cons b0 v1 =>
  cases v1 with | nil => cases hv | cons b1 v2 =>
  cases v2 with | nil => cases hv | cons b2 v3 =>
  cases v3 with | nil => cases hv | cons b3 v4 =>
  cases v4 with | nil => cases hv | cons b4 v5 =>
  cases v5 with | nil => cases hv | cons b5 v6 =>
  cases v6 with | nil => cases hv | cons b6 v7 =>
  cases v7 with | nil => cases hv | cons b7 v8 =>
  cases v8 with | nil => cases hv | cons b8 v9 =>
  cases v9 with | nil => cases hv | cons b9 v10 =>
  cases v10 with | nil => cases hv | cons b10 v11 =>
  cases v11 with | nil => cases hv | cons b11 v12 =>
  cases v12 with | nil => cases hv | cons b12 v13 =>
  cases v13 with | nil => cases hv | cons b13 v14 =>
  cases v14 with | nil => cases hv | cons b14 v15 =>
  cases v15 with | nil => cases hv | cons b15 v16 =>
  cases v16 with | nil => cases hv | cons b16 v17 =>
  cases v17 with | nil => cases hv | cons b17 v18 =>
  cases v18 with | nil => cases hv | cons b18 v19 =>
  cases v19 with | nil => cases hv | cons b19 v20 =>
  cases v20 with | nil => cases hv | cons b20 v21 =>
  cases v21 with | nil => cases hv | cons b21 v22 =>
  cases v22 with | nil => cases hv | cons b22 v23 =>
  cases v23 with | nil => cases hv | cons b23 v24 =>
  cases v24 with | nil => cases hv | cons b24 v25 =>
  cases v25 with | nil => cases hv | cons b25 v26 =>
  cases v26 with | nil => cases hv | cons b26 v27 =>
  cases v27 with | nil => cases hv | cons b27 v28 =>
  cases v28 with | nil => cases hv | cons b28 v29 =>
  cases v29 with | nil => cases hv | cons b29 v30 =>
  cases v30 with | nil => cases hv | cons b30 v31 =>
  cases v31 with | nil => cases hv | cons b31 v32 =>
  cases v32 with
  | nil => rfl
  | cons _ _ => simp only [List.length_cons] at hv; omega

theorem matMul4_congr_left (F H G : Nat → Nat → Bool) (r c : Nat)
    (h : ∀ k, k < 4 → F r k = H r k) :
    matMul4 F G r c = matMul4 H G r c := by
  unfold matMul4
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]

theorem matMul4_congr_right (G F H : Nat → Nat → Bool) (r c : Nat)
    (h : ∀ k, k < 4 → F k c = H k c) :
    matMul4 G F r c = matMul4 G H r c := by
  unfold matMul4
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]

open Classical in
theorem sumStepRank_ge_32 {t1 t2 : B4}
    (ht1 : InList t1 f16List) (ht2 : InList t2 f16List)
    {sts : List OtherStep}
    (hval : ∀ st, InList st sts → stepValid st)
    (hspan : ∀ i j, i < 4 → j < 4 → InQuadSpan (stepProds sts) (cPoly i j)) :
    32 ≤ sumStepRank t1 t2 sts := by
  let getC : Nat → Nat → List Bool := fun i j =>
    if h : i < 4 ∧ j < 4 then Classical.choose (hspan i j h.1 h.2) else []
  let enc : List Bool → List Bool := fun v =>
    encSteps t1 t2 (zOfVec32 v) sts
  let dec : List Bool → List Bool := fun bits =>
    let (ps1, ps2) := decSteps t1 t2 sts bits
    let matAY : Nat → Nat → Bool := fun i j => dotBool (getC i j) ps1
    let matXB : Nat → Nat → Bool := fun i j => dotBool (getC i j) ps2
    symVars32.map (fun u =>
      if u < 16 then
        matMul4 matXB (f16Mat (f16Inv t2)) (u / 4) (u % 4)
      else
        matMul4 (f16Mat (f16Inv t1)) matAY ((u - 16) / 4) ((u - 16) % 4))
  apply inj_bvec_le 32 (sumStepRank t1 t2 sts) enc dec
  · intro v _
    exact encSteps_len t1 t2 (zOfVec32 v) sts
  · intro v hv
    have hdec := decSteps_encSteps t1 t2 (zOfVec32 v) sts hval
    have hAY : ∀ i j, i < 4 → j < 4 →
        dotBool (getC i j) ((decSteps t1 t2 sts (enc v)).1) =
          matMul4 (f16Mat t1) (yMatOfVec32 v) i j := by
      intro i j hi hj
      dsimp only [enc, getC]
      rw [hdec, dif_pos ⟨hi, hj⟩]
      obtain ⟨_, hce⟩ := Classical.choose_spec (hspan i j hi hj)
      rw [dotBool_evalXorList, ← hce]
      exact omegaPoly_zVec32_zA t1 v hi hj
    have hXB : ∀ i j, i < 4 → j < 4 →
        dotBool (getC i j) ((decSteps t1 t2 sts (enc v)).2) =
          matMul4 (xMatOfVec32 v) (f16Mat t2) i j := by
      intro i j hi hj
      dsimp only [enc, getC]
      rw [hdec, dif_pos ⟨hi, hj⟩]
      obtain ⟨_, hce⟩ := Classical.choose_spec (hspan i j hi hj)
      rw [dotBool_evalXorList, ← hce]
      exact omegaPoly_zVec32_zB t2 v hi hj
    have hu_rec : ∀ u, u < 32 →
        (if u < 16 then
          matMul4 (fun i j => dotBool (getC i j) ((decSteps t1 t2 sts (enc v)).2))
            (f16Mat (f16Inv t2)) (u / 4) (u % 4)
        else
          matMul4 (f16Mat (f16Inv t1))
            (fun i j => dotBool (getC i j) ((decSteps t1 t2 sts (enc v)).1))
            ((u - 16) / 4) ((u - 16) % 4)) = nthDef false v u := by
      intro u hu32
      by_cases hu16 : u < 16
      · rw [if_pos hu16]
        have hi : u / 4 < 4 := by omega
        have hk : u % 4 < 4 := by omega
        have hrow_eq : matMul4 (fun i j => dotBool (getC i j) ((decSteps t1 t2 sts (enc v)).2))
            (f16Mat (f16Inv t2)) (u / 4) (u % 4) =
            matMul4 (matMul4 (xMatOfVec32 v) (f16Mat t2)) (f16Mat (f16Inv t2)) (u / 4) (u % 4) := by
          exact matMul4_congr_left _ _ _ _ _ (fun k hk => hXB (u / 4) k hi hk)
        rw [hrow_eq, f16_recover_X ht2 (xMatOfVec32 v) (u / 4) (u % 4) hk]
        unfold xMatOfVec32
        have heq_u : 4 * (u / 4) + (u % 4) = u := by omega
        rw [heq_u]
      · rw [if_neg hu16]
        have hk : (u - 16) / 4 < 4 := by omega
        have hj : (u - 16) % 4 < 4 := by omega
        have hcol_eq : matMul4 (f16Mat (f16Inv t1))
            (fun i j => dotBool (getC i j) ((decSteps t1 t2 sts (enc v)).1))
            ((u - 16) / 4) ((u - 16) % 4) =
            matMul4 (f16Mat (f16Inv t1)) (matMul4 (f16Mat t1) (yMatOfVec32 v))
              ((u - 16) / 4) ((u - 16) % 4) := by
          exact matMul4_congr_right _ _ _ _ _ (fun k hk => hAY k ((u - 16) % 4) hk hj)
        rw [hcol_eq, f16_recover_Y ht1 (yMatOfVec32 v) ((u - 16) / 4) ((u - 16) % 4) hk]
        unfold yMatOfVec32
        have heq_u : 16 + 4 * ((u - 16) / 4) + ((u - 16) % 4) = u := by omega
        rw [heq_u]
    have hmap_eq : ∀ xs : List Nat, (∀ u, InList u xs → u < 32) →
        xs.map (fun u =>
          if u < 16 then
            matMul4 (fun i j => dotBool (getC i j) ((decSteps t1 t2 sts (enc v)).2))
              (f16Mat (f16Inv t2)) (u / 4) (u % 4)
          else
            matMul4 (f16Mat (f16Inv t1))
              (fun i j => dotBool (getC i j) ((decSteps t1 t2 sts (enc v)).1))
              ((u - 16) / 4) ((u - 16) % 4)) =
        xs.map (fun u => nthDef false v u) := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons a rs ihr =>
        dsimp only [List.map]
        rw [hu_rec a (hxs a (Or.inl rfl)), ihr (fun u hu => hxs u (Or.inr hu))]
    have hs32 : ∀ u, InList u symVars32 → u < 32 := by
      have hall32 : symVars32.all (fun x => decide (x < 32)) = true := rfl
      intro u hu
      have hd := list_all_inList hall32 u hu
      match u with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
      | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => omega
      | _ + 32 => cases hd
    dsimp only [dec]
    rw [hmap_eq symVars32 hs32]
    exact list32_ext hv

/-! ## 4. Factored $\mathbb{F}_{16}^\times \times \mathbb{F}_{16}^\times$ Step-Weight Bounds (`≤ 312`, `≤ 268`, `≤ 240`) -/

def sumList {α : Type _} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumList f xs

def stepWeight (st : OtherStep) : Nat :=
  sumList (fun t1 => sumList (fun t2 => stepRank t1 t2 st) f16List) f16List

def sumStepsWeight : List OtherStep → Nat
  | [] => 0
  | st :: rest => stepWeight st + sumStepsWeight rest

theorem nat_succ_mul (a b : Nat) : (a + 1) * b = a * b + b := by
  induction b with
  | zero => rfl
  | succ b' ihb =>
    change (a + 1) * b' + (a + 1) = (a * b' + a) + (b' + 1)
    rw [ihb]; omega

theorem sumList_ge_const {α : Type _} (f : α → Nat) (c : Nat) (xs : List α)
    (h : ∀ x, InList x xs → c ≤ f x) :
    xs.length * c ≤ sumList f xs := by
  induction xs with
  | nil =>
    simp only [List.length_nil, sumList]
    omega
  | cons x rs ihr =>
    have hx := h x (Or.inl rfl)
    have hrs := ihr (fun y hy => h y (Or.inr hy))
    simp only [List.length_cons, sumList]
    rw [nat_succ_mul rs.length c]
    omega

theorem sumList_add {α : Type _} (f g : α → Nat) (xs : List α) :
    sumList (fun x => f x + g x) xs = sumList f xs + sumList g xs := by
  induction xs with
  | nil => rfl
  | cons x rs ihr =>
    unfold sumList
    rw [ihr]
    omega

theorem sumList_congr {α : Type _} {f g : α → Nat} (xs : List α) (h : ∀ x, f x = g x) :
    sumList f xs = sumList g xs := by
  induction xs with
  | nil => rfl
  | cons a rs ihr => unfold sumList; rw [h a, ihr]

theorem sumList_zero {α : Type _} (xs : List α) : sumList (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons _ rs ihr => unfold sumList; rw [ihr]

theorem sumStepsWeight_eq_double_sum (sts : List OtherStep) :
    sumList (fun t1 => sumList (fun t2 => sumStepRank t1 t2 sts) f16List) f16List =
      sumStepsWeight sts := by
  induction sts with
  | nil => rfl
  | cons st rest ih =>
    have hinner : ∀ t1, sumList (fun t2 => sumStepRank t1 t2 (st :: rest)) f16List =
        sumList (fun t2 => stepRank t1 t2 st) f16List +
        sumList (fun t2 => sumStepRank t1 t2 rest) f16List := by
      intro t1
      exact sumList_add (fun t2 => stepRank t1 t2 st) (fun t2 => sumStepRank t1 t2 rest) f16List
    have houter : sumList (fun t1 => sumList (fun t2 => sumStepRank t1 t2 (st :: rest)) f16List) f16List =
        sumList (fun t1 => sumList (fun t2 => stepRank t1 t2 st) f16List +
          sumList (fun t2 => sumStepRank t1 t2 rest) f16List) f16List := by
      exact sumList_congr f16List hinner
    rw [houter, sumList_add, ih]
    rfl

theorem sumStepsWeight_ge_7200 {sts : List OtherStep}
    (hval : ∀ st, InList st sts → stepValid st)
    (hspan : ∀ i j, i < 4 → j < 4 → InQuadSpan (stepProds sts) (cPoly i j)) :
    7200 ≤ sumStepsWeight sts := by
  rw [← sumStepsWeight_eq_double_sum]
  have hf15 : f16List.length = 15 := rfl
  have h1 : ∀ t1, InList t1 f16List → 480 ≤ sumList (fun t2 => sumStepRank t1 t2 sts) f16List := by
    intro t1 ht1
    have h2 := sumList_ge_const (fun t2 => sumStepRank t1 t2 sts) 32 f16List
      (fun t2 ht2 => sumStepRank_ge_32 ht1 ht2 hval hspan)
    rw [hf15] at h2
    exact h2
  have h3 := sumList_ge_const (fun t1 => sumList (fun t2 => sumStepRank t1 t2 sts) f16List) 480 f16List h1
  rw [hf15] at h3
  exact h3

def linB4 (d0 d1 d2 d3 : Bool) (t : B4) : Bool :=
  bxor (bxor (if t.1 then d0 else false) (if t.2.1 then d1 else false))
       (bxor (if t.2.2.1 then d2 else false) (if t.2.2.2 then d3 else false))

theorem linEval_zA_eq_linB4 (p : Poly) (t : B4) :
    linEval (zA t) p =
      linB4 (linEval (zA (true, false, false, false)) p)
            (linEval (zA (false, true, false, false)) p)
            (linEval (zA (false, false, true, false)) p)
            (linEval (zA (false, false, false, true)) p) t := by
  obtain ⟨b0, b1, b2, b3⟩ := t
  have hz_decomp : zA (b0, b1, b2, b3) = fun u =>
      bxor (bxor (if b0 then zA (true, false, false, false) u else false)
                 (if b1 then zA (false, true, false, false) u else false))
           (bxor (if b2 then zA (false, false, true, false) u else false)
                 (if b3 then zA (false, false, false, true) u else false)) := by
    funext u
    unfold zA f16Mat
    by_cases hu : u < 16
    · rw [if_pos hu, if_pos hu, if_pos hu, if_pos hu, if_pos hu]
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
        cases m0 (u / 4) (u % 4) <;> cases m1 (u / 4) (u % 4) <;>
        cases m2 (u / 4) (u % 4) <;> cases m3 (u / 4) (u % 4) <;> rfl
    · rw [if_neg hu, if_neg hu, if_neg hu, if_neg hu, if_neg hu]
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
  have hcond : ∀ (b : Bool) (z : Nat → Bool),
      linEval (fun u => if b then z u else false) p = if b then linEval z p else false := by
    intro b z
    cases b with
    | false => exact linEval_zero_z p
    | true => rfl
  rw [hz_decomp, linEval_bxor_z, linEval_bxor_z, linEval_bxor_z,
      hcond, hcond, hcond, hcond]
  rfl

theorem linEval_zB_eq_linB4 (p : Poly) (t : B4) :
    linEval (zB t) p =
      linB4 (linEval (zB (true, false, false, false)) p)
            (linEval (zB (false, true, false, false)) p)
            (linEval (zB (false, false, true, false)) p)
            (linEval (zB (false, false, false, true)) p) t := by
  obtain ⟨b0, b1, b2, b3⟩ := t
  have hz_decomp : zB (b0, b1, b2, b3) = fun u =>
      bxor (bxor (if b0 then zB (true, false, false, false) u else false)
                 (if b1 then zB (false, true, false, false) u else false))
           (bxor (if b2 then zB (false, false, true, false) u else false)
                 (if b3 then zB (false, false, false, true) u else false)) := by
    funext u
    unfold zB f16Mat
    by_cases hu : 16 ≤ u ∧ u < 32
    · rw [if_pos hu, if_pos hu, if_pos hu, if_pos hu, if_pos hu]
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
        cases m0 ((u - 16) / 4) ((u - 16) % 4) <;> cases m1 ((u - 16) / 4) ((u - 16) % 4) <;>
        cases m2 ((u - 16) / 4) ((u - 16) % 4) <;> cases m3 ((u - 16) / 4) ((u - 16) % 4) <;> rfl
    · rw [if_neg hu, if_neg hu, if_neg hu, if_neg hu, if_neg hu]
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
  have hcond : ∀ (b : Bool) (z : Nat → Bool),
      linEval (fun u => if b then z u else false) p = if b then linEval z p else false := by
    intro b z
    cases b with
    | false => exact linEval_zero_z p
    | true => rfl
  rw [hz_decomp, linEval_bxor_z, linEval_bxor_z, linEval_bxor_z,
      hcond, hcond, hcond, hcond]
  rfl

abbrev Dist4 := Nat × Nat × Nat × Nat

def countPairsList (f : B4 → Bool × Bool) : List B4 → Dist4
  | [] => (0, 0, 0, 0)
  | t :: ts =>
    let (c00, c01, c10, c11) := countPairsList f ts
    match f t with
    | (false, false) => (c00 + 1, c01, c10, c11)
    | (false, true)  => (c00, c01 + 1, c10, c11)
    | (true,  false) => (c00, c01, c10 + 1, c11)
    | (true,  true)  => (c00, c01, c10, c11 + 1)

def singleScore (a2 a1 : Bool) (cb : Dist4) : Nat :=
  let (b00, b01, b10, b11) := cb
  match a2, a1 with
  | false, false => 0 * b00 + 1 * b01 + 1 * b10 + 1 * b11
  | false, true  => 1 * b00 + 1 * b01 + 2 * b10 + 2 * b11
  | true,  false => 1 * b00 + 2 * b01 + 1 * b10 + 2 * b11
  | true,  true  => 1 * b00 + 2 * b01 + 2 * b10 + 1 * b11

def pairScore (ca cb : Dist4) : Nat :=
  let (a00, a01, a10, a11) := ca
  a00 * singleScore false false cb +
  a01 * singleScore false true  cb +
  a10 * singleScore true  false cb +
  a11 * singleScore true  true  cb

theorem sum_singleScore_eq (a2 a1 : Bool) (fB : B4 → Bool × Bool) (ts : List B4) :
    sumList (fun t2 => rank2x2 a2 a1 (fB t2).1 (fB t2).2) ts =
      singleScore a2 a1 (countPairsList fB ts) := by
  induction ts with
  | nil =>
    cases a2 <;> cases a1 <;> rfl
  | cons t2 rts ih =>
    dsimp only [sumList, countPairsList]
    rw [ih]
    obtain ⟨b00, b01, b10, b11⟩ := countPairsList fB rts
    cases hb : fB t2 with
    | mk b2 b1 =>
      cases a2 <;> cases a1 <;> cases b2 <;> cases b1 <;>
        (dsimp only [rank2x2, singleScore]; omega)

theorem double_sum_eq_pairScore (fA fB : B4 → Bool × Bool) (ts1 ts2 : List B4) :
    sumList (fun t1 => sumList (fun t2 => rank2x2 (fA t1).1 (fA t1).2 (fB t2).1 (fB t2).2) ts2) ts1 =
      pairScore (countPairsList fA ts1) (countPairsList fB ts2) := by
  induction ts1 with
  | nil =>
    dsimp only [sumList, countPairsList, pairScore]
    omega
  | cons t1 rts1 ih =>
    dsimp only [sumList, countPairsList]
    rw [sum_singleScore_eq (fA t1).1 (fA t1).2 fB ts2, ih]
    rcases countPairsList fA rts1 with ⟨a00, a01, a10, a11⟩
    rcases fA t1 with ⟨a2, a1⟩
    cases a2 <;> cases a1 <;> dsimp only [pairScore]
    · rw [nat_succ_mul a00]; omega
    · rw [nat_succ_mul a01]; omega
    · rw [nat_succ_mul a10]; omega
    · rw [nat_succ_mul a11]; omega

def allowedDists : List Dist4 :=
  [(15, 0, 0, 0), (7, 8, 0, 0), (7, 0, 8, 0), (7, 0, 0, 8), (3, 4, 4, 4)]

def pureDists : List Dist4 :=
  [(15, 0, 0, 0), (7, 8, 0, 0), (7, 0, 8, 0), (7, 0, 0, 8)]

def inDistList (d : Dist4) : List Dist4 → Bool
  | [] => false
  | a :: rs => (d == a) || inDistList d rs

def distB4 (p0 p1 p2 p3 q0 q1 q2 q3 : Bool) : Dist4 :=
  countPairsList (fun t => (linB4 p0 p1 p2 p3 t, linB4 q0 q1 q2 q3 t)) f16List

theorem distB4_in_allowed (p0 p1 p2 p3 q0 q1 q2 q3 : Bool) :
    inDistList (distB4 p0 p1 p2 p3 q0 q1 q2 q3) allowedDists = true := by
  cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;>
    cases q0 <;> cases q1 <;> cases q2 <;> cases q3 <;> rfl

theorem distB4_zero_left (q0 q1 q2 q3 : Bool) :
    inDistList (distB4 false false false false q0 q1 q2 q3) pureDists = true := by
  cases q0 <;> cases q1 <;> cases q2 <;> cases q3 <;> rfl

theorem distB4_zero_right (p0 p1 p2 p3 : Bool) :
    inDistList (distB4 p0 p1 p2 p3 false false false false) pureDists = true := by
  cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;> rfl

theorem distB4_zero_both :
    distB4 false false false false false false false false = (15, 0, 0, 0) := rfl

theorem check_pairScore_all_le_312 :
    allowedDists.all (fun ca => allowedDists.all (fun cb => (pairScore ca cb - 312) == 0)) = true := rfl

theorem check_pairScore_pure_left_268 :
    pureDists.all (fun ca => allowedDists.all (fun cb => (pairScore ca cb - 268) == 0)) = true := rfl

theorem check_pairScore_pure_right_268 :
    allowedDists.all (fun ca => pureDists.all (fun cb => (pairScore ca cb - 268) == 0)) = true := rfl

theorem check_pairScore_pure_both_240 :
    pureDists.all (fun ca => pureDists.all (fun cb => (pairScore ca cb - 240) == 0)) = true := rfl

theorem check_pairScore_z0_left_240 :
    allowedDists.all (fun cb => (pairScore (15, 0, 0, 0) cb - 240) == 0) = true := rfl

theorem check_pairScore_z0_right_240 :
    allowedDists.all (fun ca => (pairScore ca (15, 0, 0, 0) - 240) == 0) = true := rfl

theorem dist_eq_of_beq {d1 d2 : Dist4} (h : (d1 == d2) = true) : d1 = d2 := by
  obtain ⟨a1, b1, c1, e1⟩ := d1
  obtain ⟨a2, b2, c2, e2⟩ := d2
  have ha : a1 = a2 := nat_eq_of_beq (bool_and_left h)
  have hr1 := bool_and_right h
  have hb : b1 = b2 := nat_eq_of_beq (bool_and_left hr1)
  have hr2 := bool_and_right hr1
  have hc : c1 = c2 := nat_eq_of_beq (bool_and_left hr2)
  have he : e1 = e2 := nat_eq_of_beq (bool_and_right hr2)
  rw [ha, hb, hc, he]

theorem inDistList_to_inList {d : Dist4} {ds : List Dist4}
    (hc : inDistList d ds = true) : InList d ds := by
  induction ds with
  | nil => cases hc
  | cons a rs ihr =>
    dsimp only [inDistList] at hc
    cases hda : (d == a) with
    | true => exact Or.inl (dist_eq_of_beq hda)
    | false =>
      rw [hda] at hc
      exact Or.inr (ihr hc)

theorem le_of_sub_beq_zero {a b : Nat} (h : ((a - b) == 0) = true) : a ≤ b := by
  have hz : a - b = 0 := nat_eq_of_beq h
  omega

theorem linEval_zA_singleton_ge16 {u : Nat} (hu : 16 ≤ u) (t : B4) :
    linEval (zA t) [([u], 1)] = false := by
  dsimp only [linEval, polyHom, linTerm, zA, intOdd]
  rw [if_neg (by omega), bxor_false_right]; rfl

theorem linEval_zB_singleton_lt16 {u : Nat} (hu : u < 16) (t : B4) :
    linEval (zB t) [([u], 1)] = false := by
  dsimp only [linEval, polyHom, linTerm, zB, intOdd]
  rw [if_neg (by omega), bxor_false_right]; rfl

theorem stepWeight_prodMul_bounds (s1 s2 : Nat) (v1 v2 prod : Poly) :
    stepWeight (.prodMul s1 s2 v1 v2 prod) ≤ 312 ∧
    ((∃ u, v1 = [([u], 1)] ∨ v2 = [([u], 1)]) → stepWeight (.prodMul s1 s2 v1 v2 prod) ≤ 268) ∧
    ((∃ u1 u2, v1 = [([u1], 1)] ∧ v2 = [([u2], 1)]) → stepWeight (.prodMul s1 s2 v1 v2 prod) ≤ 240) := by
  let a2_0 := linEval (zA (true, false, false, false)) v2
  let a2_1 := linEval (zA (false, true, false, false)) v2
  let a2_2 := linEval (zA (false, false, true, false)) v2
  let a2_3 := linEval (zA (false, false, false, true)) v2
  let a1_0 := linEval (zA (true, false, false, false)) v1
  let a1_1 := linEval (zA (false, true, false, false)) v1
  let a1_2 := linEval (zA (false, false, true, false)) v1
  let a1_3 := linEval (zA (false, false, false, true)) v1
  let b2_0 := linEval (zB (true, false, false, false)) v2
  let b2_1 := linEval (zB (false, true, false, false)) v2
  let b2_2 := linEval (zB (false, false, true, false)) v2
  let b2_3 := linEval (zB (false, false, false, true)) v2
  let b1_0 := linEval (zB (true, false, false, false)) v1
  let b1_1 := linEval (zB (false, true, false, false)) v1
  let b1_2 := linEval (zB (false, false, true, false)) v1
  let b1_3 := linEval (zB (false, false, false, true)) v1
  have hsw : stepWeight (.prodMul s1 s2 v1 v2 prod) =
      pairScore (distB4 a2_0 a2_1 a2_2 a2_3 a1_0 a1_1 a1_2 a1_3)
                (distB4 b2_0 b2_1 b2_2 b2_3 b1_0 b1_1 b1_2 b1_3) := by
    unfold stepWeight stepRank distB4
    rw [← double_sum_eq_pairScore]
    apply sumList_congr f16List; intro t1
    apply sumList_congr f16List; intro t2
    rw [← linEval_zA_eq_linB4 v2 t1, ← linEval_zA_eq_linB4 v1 t1,
        ← linEval_zB_eq_linB4 v2 t2, ← linEval_zB_eq_linB4 v1 t2]
  rw [hsw]
  let dA := distB4 a2_0 a2_1 a2_2 a2_3 a1_0 a1_1 a1_2 a1_3
  let dB := distB4 b2_0 b2_1 b2_2 b2_3 b1_0 b1_1 b1_2 b1_3
  have hdA_all : InList dA allowedDists := inDistList_to_inList (distB4_in_allowed _ _ _ _ _ _ _ _)
  have hdB_all : InList dB allowedDists := inDistList_to_inList (distB4_in_allowed _ _ _ _ _ _ _ _)
  refine ⟨?_, ?_, ?_⟩
  · have h1 := list_all_inList check_pairScore_all_le_312 dA hdA_all
    have h2 := list_all_inList h1 dB hdB_all
    exact le_of_sub_beq_zero h2
  · intro ⟨u, huv⟩
    cases huv with
    | inl hv1_u =>
      by_cases hu16 : u < 16
      · have hdB_pure : InList dB pureDists := by
          dsimp only [dB, b1_0, b1_1, b1_2, b1_3]
          rw [hv1_u, linEval_zB_singleton_lt16 hu16, linEval_zB_singleton_lt16 hu16,
              linEval_zB_singleton_lt16 hu16, linEval_zB_singleton_lt16 hu16]
          exact inDistList_to_inList (distB4_zero_right _ _ _ _)
        have h1 := list_all_inList check_pairScore_pure_right_268 dA hdA_all
        exact le_of_sub_beq_zero (list_all_inList h1 dB hdB_pure)
      · have hdA_pure : InList dA pureDists := by
          have huge : 16 ≤ u := by omega
          dsimp only [dA, a1_0, a1_1, a1_2, a1_3]
          rw [hv1_u, linEval_zA_singleton_ge16 huge, linEval_zA_singleton_ge16 huge,
              linEval_zA_singleton_ge16 huge, linEval_zA_singleton_ge16 huge]
          exact inDistList_to_inList (distB4_zero_right _ _ _ _)
        have h1 := list_all_inList check_pairScore_pure_left_268 dA hdA_pure
        exact le_of_sub_beq_zero (list_all_inList h1 dB hdB_all)
    | inr hv2_u =>
      by_cases hu16 : u < 16
      · have hdB_pure : InList dB pureDists := by
          dsimp only [dB, b2_0, b2_1, b2_2, b2_3]
          rw [hv2_u, linEval_zB_singleton_lt16 hu16, linEval_zB_singleton_lt16 hu16,
              linEval_zB_singleton_lt16 hu16, linEval_zB_singleton_lt16 hu16]
          exact inDistList_to_inList (distB4_zero_left _ _ _ _)
        have h1 := list_all_inList check_pairScore_pure_right_268 dA hdA_all
        exact le_of_sub_beq_zero (list_all_inList h1 dB hdB_pure)
      · have hdA_pure : InList dA pureDists := by
          have huge : 16 ≤ u := by omega
          dsimp only [dA, a2_0, a2_1, a2_2, a2_3]
          rw [hv2_u, linEval_zA_singleton_ge16 huge, linEval_zA_singleton_ge16 huge,
              linEval_zA_singleton_ge16 huge, linEval_zA_singleton_ge16 huge]
          exact inDistList_to_inList (distB4_zero_left _ _ _ _)
        have h1 := list_all_inList check_pairScore_pure_left_268 dA hdA_pure
        exact le_of_sub_beq_zero (list_all_inList h1 dB hdB_all)
  · intro ⟨u1, u2, hv1_u, hv2_u⟩
    by_cases hu1 : u1 < 16 <;> by_cases hu2 : u2 < 16
    · have hdB_z0 : dB = (15, 0, 0, 0) := by
        dsimp only [dB, b2_0, b2_1, b2_2, b2_3, b1_0, b1_1, b1_2, b1_3]
        rw [hv1_u, hv2_u,
            linEval_zB_singleton_lt16 hu2, linEval_zB_singleton_lt16 hu2,
            linEval_zB_singleton_lt16 hu2, linEval_zB_singleton_lt16 hu2,
            linEval_zB_singleton_lt16 hu1, linEval_zB_singleton_lt16 hu1,
            linEval_zB_singleton_lt16 hu1, linEval_zB_singleton_lt16 hu1]
        exact distB4_zero_both
      change pairScore dA dB ≤ 240
      rw [hdB_z0]
      exact le_of_sub_beq_zero (list_all_inList check_pairScore_z0_right_240 dA hdA_all)
    · have hdB_pure : InList dB pureDists := by
        dsimp only [dB, b1_0, b1_1, b1_2, b1_3]
        rw [hv1_u, linEval_zB_singleton_lt16 hu1, linEval_zB_singleton_lt16 hu1,
            linEval_zB_singleton_lt16 hu1, linEval_zB_singleton_lt16 hu1]
        exact inDistList_to_inList (distB4_zero_right _ _ _ _)
      have hdA_pure : InList dA pureDists := by
        have huge2 : 16 ≤ u2 := by omega
        dsimp only [dA, a2_0, a2_1, a2_2, a2_3]
        rw [hv2_u, linEval_zA_singleton_ge16 huge2, linEval_zA_singleton_ge16 huge2,
            linEval_zA_singleton_ge16 huge2, linEval_zA_singleton_ge16 huge2]
        exact inDistList_to_inList (distB4_zero_left _ _ _ _)
      have h1 := list_all_inList check_pairScore_pure_both_240 dA hdA_pure
      exact le_of_sub_beq_zero (list_all_inList h1 dB hdB_pure)
    · have hdA_pure : InList dA pureDists := by
        have huge1 : 16 ≤ u1 := by omega
        dsimp only [dA, a1_0, a1_1, a1_2, a1_3]
        rw [hv1_u, linEval_zA_singleton_ge16 huge1, linEval_zA_singleton_ge16 huge1,
            linEval_zA_singleton_ge16 huge1, linEval_zA_singleton_ge16 huge1]
        exact inDistList_to_inList (distB4_zero_right _ _ _ _)
      have hdB_pure : InList dB pureDists := by
        dsimp only [dB, b2_0, b2_1, b2_2, b2_3]
        rw [hv2_u, linEval_zB_singleton_lt16 hu2, linEval_zB_singleton_lt16 hu2,
            linEval_zB_singleton_lt16 hu2, linEval_zB_singleton_lt16 hu2]
        exact inDistList_to_inList (distB4_zero_left _ _ _ _)
      have h1 := list_all_inList check_pairScore_pure_both_240 dA hdA_pure
      exact le_of_sub_beq_zero (list_all_inList h1 dB hdB_pure)
    · have hdA_z0 : dA = (15, 0, 0, 0) := by
        have huge1 : 16 ≤ u1 := by omega
        have huge2 : 16 ≤ u2 := by omega
        dsimp only [dA, a2_0, a2_1, a2_2, a2_3, a1_0, a1_1, a1_2, a1_3]
        rw [hv1_u, hv2_u,
            linEval_zA_singleton_ge16 huge2, linEval_zA_singleton_ge16 huge2,
            linEval_zA_singleton_ge16 huge2, linEval_zA_singleton_ge16 huge2,
            linEval_zA_singleton_ge16 huge1, linEval_zA_singleton_ge16 huge1,
            linEval_zA_singleton_ge16 huge1, linEval_zA_singleton_ge16 huge1]
        exact distB4_zero_both
      change pairScore dA dB ≤ 240
      rw [hdA_z0]
      exact le_of_sub_beq_zero (list_all_inList check_pairScore_z0_left_240 dB hdB_all)

/-! ## 5. Joint Step-Weight + Input First-Read Accounting (`86 ≤ R_0 + R_1` & Higher Tiers) -/

def filterKeep {α : Type _} (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs => if p x then x :: filterKeep p xs else filterKeep p xs

theorem filterKeep_partition_len {α : Type _} (p : α → Bool) (xs : List α) :
    xs.length = (filterKeep p xs).length + (filterKeep (fun x => !(p x)) xs).length := by
  induction xs with
  | nil => rfl
  | cons x rs ihr =>
    let q : α → Bool := fun y => !(p y)
    change (x :: rs).length = (if p x then x :: filterKeep p rs else filterKeep p rs).length +
      (if q x then x :: filterKeep q rs else filterKeep q rs).length
    have hqx : q x = !(p x) := rfl
    cases px : p x with
    | true =>
      rw [px] at hqx; have hqf : q x = false := hqx; rw [if_true_eq, hqf, if_false_eq]
      simp only [List.length_cons]; dsimp only [q] at *; omega
    | false =>
      rw [px] at hqx; have hqt : q x = true := hqx; rw [if_false_eq, hqt, if_true_eq]
      simp only [List.length_cons]; dsimp only [q] at *; omega

theorem filterKeep_partition_countGt (k : Nat) (p : (Nat × Nat) → Bool) (xs : List (Nat × Nat)) :
    countGt k (xs.map Prod.snd) =
      countGt k ((filterKeep p xs).map Prod.snd) +
      countGt k ((filterKeep (fun x => !(p x)) xs).map Prod.snd) := by
  induction xs with
  | nil => rfl
  | cons x rs ihr =>
    let q : (Nat × Nat) → Bool := fun y => !(p y)
    change countGt k ((x :: rs).map Prod.snd) =
      countGt k ((if p x then x :: filterKeep p rs else filterKeep p rs).map Prod.snd) +
      countGt k ((if q x then x :: filterKeep q rs else filterKeep q rs).map Prod.snd)
    have hqx : q x = !(p x) := rfl
    cases px : p x with
    | true =>
      rw [px] at hqx; have hqf : q x = false := hqx; rw [if_true_eq, hqf, if_false_eq]
      dsimp only [List.map, countGt, q] at *; rw [ihr]; omega
    | false =>
      rw [px] at hqx; have hqt : q x = true := hqx; rw [if_false_eq, hqt, if_true_eq]
      dsimp only [List.map, countGt, q] at *; rw [ihr]; omega

theorem inList_filterKeep_iff {α : Type _} (p : α → Bool) (xs : List α) (y : α) :
    InList y (filterKeep p xs) ↔ (InList y xs ∧ p y = true) := by
  induction xs with
  | nil =>
    exact ⟨(fun h => by cases h), (fun ⟨h, _⟩ => by cases h)⟩
  | cons x rs ihr =>
    dsimp only [filterKeep]
    cases px : p x with
    | true =>
      rw [if_true_eq]
      constructor
      · intro h
        cases h with
        | inl heq => rw [heq]; exact ⟨Or.inl rfl, px⟩
        | inr hm =>
          obtain ⟨h1, h2⟩ := (ihr).mp hm
          exact ⟨Or.inr h1, h2⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | inl heq => exact Or.inl heq
        | inr hm => exact Or.inr ((ihr).mpr ⟨hm, h2⟩)
    | false =>
      rw [if_false_eq]
      constructor
      · intro hm
        obtain ⟨h1, h2⟩ := (ihr).mp hm
        exact ⟨Or.inr h1, h2⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | inl heq => rw [heq] at h2; rw [px] at h2; cases h2
        | inr hm => exact (ihr).mpr ⟨hm, h2⟩

theorem nodup_snd_filterKeep (p : (Nat × Nat) → Bool) {xs : List (Nat × Nat)}
    (hnd : NoDupN (xs.map Prod.snd)) :
    NoDupN ((filterKeep p xs).map Prod.snd) := by
  induction xs with
  | nil => trivial
  | cons x rs ihr =>
    obtain ⟨hne_x, hnd_rs⟩ := hnd
    dsimp only [filterKeep]
    cases px : p x with
    | false =>
      rw [if_false_eq]
      exact ihr hnd_rs
    | true =>
      rw [if_true_eq]
      dsimp only [List.map]
      refine ⟨?_, ihr hnd_rs⟩
      intro y hy
      obtain ⟨ua, hua_fk, hy_eq⟩ := (inList_map_iff Prod.snd (filterKeep p rs) y).mp hy
      have hua_rs := ((inList_filterKeep_iff p rs ua).mp hua_fk).1
      rw [← hy_eq]
      exact hne_x ua.2 ((inList_map_iff Prod.snd rs ua.2).mpr ⟨ua, hua_rs, rfl⟩)

theorem contains_nat_to_inList {a : Nat} {rs : List Nat} (hc : rs.contains a = true) :
    InList a rs := by
  unfold List.contains at hc
  induction rs with
  | nil => cases hc
  | cons r rs' ihr =>
    unfold List.elem at hc
    cases har : (a == r) with
    | true => exact Or.inl (nat_eq_of_beq har)
    | false =>
      rw [har] at hc
      exact Or.inr (ihr hc)

theorem countGt_zero_eq_len {rs : List Nat} (hpos : ∀ r, InList r rs → 1 ≤ r) :
    countGt 0 rs = rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs' ihr =>
    have hr1 : 1 ≤ r := hpos r (Or.inl rfl)
    unfold countGt gtNat
    rw [if_pos (by omega : 0 < r), ihr (fun y hy => hpos y (Or.inr hy))]
    simp only [List.length_cons]
    omega

theorem stepWeight_nonMul (rs : List Nat) : stepWeight (.nonMul rs) = 0 := by
  unfold stepWeight
  simp only [stepRank, sumList_zero]

theorem active_accounting_ind (sts : List OtherStep) (active : List (Nat × Nat))
    (hval : ∀ st, InList st sts → stepValid st)
    (hnd_act : NoDupN (active.map Prod.snd))
    (hmatch : ∀ ua, InList ua active → ∃ st, InList st sts ∧ stepMatchesInput ua.1 ua.2 st = true) :
    (∀ ua, InList ua active → InList ua.2 (allOtherReads sts)) ∧
    sumStepsWeight sts + 28 * active.length + 148 * countGt 1 (active.map Prod.snd) ≤
      148 * (countGt 0 (allOtherReads sts) + countGt 1 (allOtherReads sts)) := by
  induction sts generalizing active with
  | nil =>
    cases active with
    | nil =>
      exact ⟨(fun _ h => by cases h),
        (by simp only [sumStepsWeight, List.length_nil, List.map, allOtherReads, countGt]; omega)⟩
    | cons ua _ =>
      obtain ⟨_, hst_nil, _⟩ := hmatch ua (Or.inl rfl)
      cases hst_nil
  | cons st rest ih =>
    let p : (Nat × Nat) → Bool := fun ua => stepMatchesInput ua.1 ua.2 st
    let hit := filterKeep p active
    let miss := filterKeep (fun ua => !(p ua)) active
    have hlen_part := filterKeep_partition_len p active
    have hc1_part := filterKeep_partition_countGt 1 p active
    have hnd_hit : NoDupN (hit.map Prod.snd) := nodup_snd_filterKeep p hnd_act
    have hnd_miss : NoDupN (miss.map Prod.snd) := nodup_snd_filterKeep _ hnd_act
    have hmiss_match : ∀ ua, InList ua miss → ∃ st', InList st' rest ∧ stepMatchesInput ua.1 ua.2 st' = true := by
      intro ua hua
      obtain ⟨hua_act, hnp⟩ := (inList_filterKeep_iff (fun x => !(p x)) active ua).mp hua
      have hp_false : stepMatchesInput ua.1 ua.2 st = false := bool_not_eq_true hnp
      obtain ⟨st', hst', hm'⟩ := hmatch ua hua_act
      cases hst' with
      | inl heq =>
        rw [heq] at hm'
        rw [hp_false] at hm'
        cases hm'
      | inr hr => exact ⟨st', hr, hm'⟩
    obtain ⟨hreads_miss, hbound_miss⟩ := ih miss (fun s hs => hval s (Or.inr hs)) hnd_miss hmiss_match
    have hst_val := hval st (Or.inl rfl)
    have hhit_in_step : ∀ ua, InList ua hit → InList ua.2 (stepReads st) := by
      intro ua hua
      have hm : stepMatchesInput ua.1 ua.2 st = true := ((inList_filterKeep_iff p active ua).mp hua).2
      cases st with
      | nonMul rs =>
        exact contains_nat_to_inList hm
      | prodMul s1 s2 v1 v2 prod =>
        dsimp only [stepMatchesInput] at hm
        cases h1 : ((s1 == ua.2) && isInputPoly ua.1 v1) with
        | true =>
          exact Or.inl (nat_eq_of_beq (bool_and_left h1)).symm
        | false =>
          rw [h1] at hm
          exact Or.inr (Or.inl (nat_eq_of_beq (bool_and_left hm)).symm)
    have hall_reads : ∀ ua, InList ua active → InList ua.2 (allOtherReads (st :: rest)) := by
      intro ua hua
      unfold allOtherReads
      cases hp_ua : p ua with
      | true =>
        have hin_hit : InList ua hit := (inList_filterKeep_iff p active ua).mpr ⟨hua, hp_ua⟩
        exact (inList_append_iff ua.2 (stepReads st) (allOtherReads rest)).mpr (Or.inl (hhit_in_step ua hin_hit))
      | false =>
        have hin_miss : InList ua miss := (inList_filterKeep_iff (fun x => !(p x)) active ua).mpr
          ⟨hua, by rw [hp_ua]; rfl⟩
        exact (inList_append_iff ua.2 (stepReads st) (allOtherReads rest)).mpr (Or.inr (hreads_miss ua hin_miss))
    refine ⟨hall_reads, ?_⟩
    unfold allOtherReads sumStepsWeight
    rw [countGt_append 0, countGt_append 1, hlen_part, hc1_part]
    -- Suffices to prove the per-step inequality on `st` and `hit`!
    have hstep_ineq :
        stepWeight st + 28 * hit.length + 148 * countGt 1 (hit.map Prod.snd) ≤
          148 * (countGt 0 (stepReads st) + countGt 1 (stepReads st)) := by
      cases st with
      | nonMul rs =>
        rw [stepWeight_nonMul]
        dsimp only [stepReads]
        unfold stepValid at hst_val
        have hsub_rs : ∀ a, InList a (hit.map Prod.snd) → InList a rs := by
          intro a ha
          obtain ⟨ua, hua, ha_eq⟩ := (inList_map_iff Prod.snd hit a).mp ha
          rw [← ha_eq]
          exact hhit_in_step ua hua
        have hlen_le : hit.length ≤ rs.length := by
          have hl := length_le_of_subset_nodup hnd_hit hsub_rs
          rw [map_len] at hl
          exact hl
        have hc0_eq : countGt 0 rs = rs.length := countGt_zero_eq_len hst_val
        have hc1_le : countGt 1 (hit.map Prod.snd) ≤ countGt 1 rs :=
          countGt_le_of_subset_nodup 1 hnd_hit hsub_rs
        omega
      | prodMul s1 s2 v1 v2 prod =>
        obtain ⟨hs1, hs2, hsne, _, _, _⟩ := hst_val
        obtain ⟨h312, h268, h240⟩ := stepWeight_prodMul_bounds s1 s2 v1 v2 prod
        dsimp only [stepReads]
        have hc0_2 : countGt 0 [s1, s2] = 2 := by
          simp only [countGt, gtNat]
          rw [if_pos (by omega : 0 < s1), if_pos (by omega : 0 < s2)]
        have hc1_ge1 : 1 ≤ countGt 1 [s1, s2] := by
          simp only [countGt, gtNat]
          by_cases hgt1 : 1 < s1
          · rw [if_pos hgt1]; omega
          · rw [if_neg hgt1, if_pos (by omega : 1 < s2)]; omega
        have hsub_s12 : ∀ a, InList a (hit.map Prod.snd) → InList a [s1, s2] := by
          intro a ha
          obtain ⟨ua, hua, ha_eq⟩ := (inList_map_iff Prod.snd hit a).mp ha
          rw [← ha_eq]
          exact hhit_in_step ua hua
        have hhit_le2 : hit.length ≤ 2 := by
          have hl := length_le_of_subset_nodup hnd_hit hsub_s12
          rw [map_len] at hl
          exact hl
        have match_cases : ∀ ua, InList ua hit →
            (s1 = ua.2 ∧ v1 = [([ua.1], 1)]) ∨ (s2 = ua.2 ∧ v2 = [([ua.1], 1)]) := by
          intro ua hua
          have hm : stepMatchesInput ua.1 ua.2 (.prodMul s1 s2 v1 v2 prod) = true :=
            ((inList_filterKeep_iff p active ua).mp hua).2
          dsimp only [stepMatchesInput] at hm
          cases h1 : ((s1 == ua.2) && isInputPoly ua.1 v1) with
          | true =>
            exact Or.inl ⟨nat_eq_of_beq (bool_and_left h1), eq_inputPoly_of_true (bool_and_right h1)⟩
          | false =>
            rw [h1] at hm
            exact Or.inr ⟨nat_eq_of_beq (bool_and_left hm), eq_inputPoly_of_true (bool_and_right hm)⟩
        cases hhit : hit with
        | nil =>
          rw [hc0_2]
          change stepWeight (OtherStep.prodMul s1 s2 v1 v2 prod) + 28 * 0 + 148 * 0 ≤ 148 * (2 + countGt 1 [s1, s2])
          omega
        | cons ua1 rhit1 =>
          have hua1_in : InList ua1 hit := by rw [hhit]; exact Or.inl rfl
          have hm1 := match_cases ua1 hua1_in
          cases rhit1 with
          | nil =>
            have hw268 : stepWeight (.prodMul s1 s2 v1 v2 prod) ≤ 268 := by
              apply h268
              cases hm1 with
              | inl h => exact ⟨ua1.1, Or.inl h.2⟩
              | inr h => exact ⟨ua1.1, Or.inr h.2⟩
            have hc1_1 : countGt 1 [ua1.2] ≤ 1 := by
              simp only [countGt, gtNat]
              by_cases h : 1 < ua1.2
              · rw [if_pos h]; omega
              · rw [if_neg h]; omega
            simp only [List.length_cons, List.length_nil, List.map]
            omega
          | cons ua2 rhit2 =>
            cases rhit2 with
            | cons _ _ =>
              rw [hhit] at hhit_le2
              simp only [List.length_cons] at hhit_le2
              omega
            | nil =>
              have hua2_in : InList ua2 hit := by rw [hhit]; exact Or.inr (Or.inl rfl)
              have hm2 := match_cases ua2 hua2_in
              rw [hhit] at hnd_hit
              have hne12 : ua2.2 ≠ ua1.2 := hnd_hit.1 ua2.2 (Or.inl rfl)
              cases hm1 with
              | inl hm1_l =>
                cases hm2 with
                | inl hm2_l =>
                  exfalso; exact hne12 (Eq.trans hm2_l.1.symm hm1_l.1)
                | inr hm2_r =>
                  have hw240 : stepWeight (.prodMul s1 s2 v1 v2 prod) ≤ 240 :=
                    h240 ⟨ua1.1, ua2.1, hm1_l.2, hm2_r.2⟩
                  have hc1_eq : countGt 1 [ua1.2, ua2.2] = countGt 1 [s1, s2] := by
                    rw [← hm1_l.1, ← hm2_r.1]
                  simp only [List.length_cons, List.length_nil, List.map]
                  rw [hc1_eq]
                  omega
              | inr hm1_r =>
                cases hm2 with
                | inr hm2_r =>
                  exfalso; exact hne12 (Eq.trans hm2_r.1.symm hm1_r.1)
                | inl hm2_l =>
                  have hw240 : stepWeight (.prodMul s1 s2 v1 v2 prod) ≤ 240 :=
                    h240 ⟨ua2.1, ua1.1, hm2_l.2, hm1_r.2⟩
                  have hc1_eq : countGt 1 [ua1.2, ua2.2] = countGt 1 [s1, s2] := by
                    rw [← hm1_r.1, ← hm2_l.1]
                    simp only [countGt]
                    omega
                  simp only [List.length_cons, List.length_nil, List.map]
                  rw [hc1_eq]
                  omega
    dsimp only [hit, miss] at hstep_ineq hbound_miss
    omega

end Matmul4x4.Proofs.MulBound
