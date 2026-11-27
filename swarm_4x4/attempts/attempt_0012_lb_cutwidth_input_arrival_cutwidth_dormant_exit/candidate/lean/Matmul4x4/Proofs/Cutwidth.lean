/-
  Wave 4 Input-Arrival Cutwidth & Dormant-Output Coupling (`LB ≥ 374`):
  1. Stopping-time theorem `τ(m)`: for any `1 ≤ m ≤ 30`, `p.ops = ops1 ++ ops2` has a cut
     where `unreadSet p.inputs ops1` has cardinality `u ∈ {m, m + 1}` and every `u_0 ∈ U_τ`
     is un-overwritten at `a_{u_0}` while no cell `b ≠ a_{u_0}` in `memTau` involves `u_0`.
  2. Zero-double-counting prefix + suffix + dormant-output split:
       `opsReadsAbove S p + exitReadsAbove S p ≥ ((32 - u) - S) + (liveTau.length - S) + ((16 - S) - untouchedOuts.length)`
     with `untouchedOuts.length ≤ cleanRows(U_τ) * cleanCols(U_τ)`.
  3. Coupled-mask `F_2` Rank-Nullity on `liveRest = liveTau \ U_addrs` (handling arbitrary
     hybrid linear+quadratic cells and `.mul` degree-2 gate / linear annihilation):
       `liveTau.length ≥ u + kfVars(U_τ).length + mfpq(cleanPanels(U_τ))`
     where `mfpq = 16` if `≥ 2` clean panels, `8` if `1` clean panel, `0` otherwise.
  4. Instantiating at `m = 1` (`u ∈ {1, 2}`) gives `R_{>4} ≥ 44, R_{>9} ≥ 34, R_{>16} ≥ 20` (`LB ≥ 373`),
     and at `m = 12` (`u ∈ {12, 13}`) gives `R_{>1} ≥ 57, R_{>4} ≥ 48`, lifting unconditional `LB` to `374`!
-/
import Matmul4x4.Locked.Spec
import Matmul4x4.Proofs.Pigeonhole
import Matmul4x4.Proofs.TierDecomp
import Matmul4x4.Proofs.Algebra
import Matmul4x4.Proofs.SpaceTime
import Matmul4x4.Proofs.FourUse

namespace Matmul4x4.Proofs.Cutwidth

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse

/-! ### Part 0: Computable Finite Contraction & Panel Identities (Before `open Classical`) -/

def aVar (i k : Fin 4) : Fin 32 := ⟨4 * i.val + k.val, by omega⟩
def bVar (k j : Fin 4) : Fin 32 := ⟨16 + 4 * k.val + j.val, by omega⟩

def panelOf (u : Fin 32) : Fin 4 :=
  if _ : u.val < 16 then ⟨u.val % 4, by omega⟩ else ⟨(u.val - 16) / 4, by omega⟩

def keepPanel2 (k0 k1 : Fin 4) (u : Fin 32) : Bool :=
  (panelOf u == k0) || (panelOf u == k1)

def projVec (k0 k1 : Fin 4) (v : LinVec) : LinVec :=
  fun u => keepPanel2 k0 k1 u && v u

def projQuad (k0 k1 : Fin 4) (q : QuadForm) : QuadForm :=
  fun a b => keepPanel2 k0 k1 a && keepPanel2 k0 k1 b && q a b

private theorem symbolicInputs4_nth_all :
    (finList 32).all (fun u =>
      nthDef [] (symbolicInputs 4) u.val == [([u.val], 1)]) = true := by
  decide

theorem symbolicInputs4_nth (u : Fin 32) :
    nthDef [] (symbolicInputs 4) u.val = [([u.val], 1)] :=
  eq_of_beq (forall_fin_of_all _ symbolicInputs4_nth_all u)

private theorem lOfPoly_singleton_all :
    (finList 32).all (fun u =>
      (finList 32).all (fun x =>
        lOfPoly [([u.val], 1)] x == (x == u))) = true := by
  decide

theorem lOfPoly_singleton (u : Fin 32) : lOfPoly [([u.val], 1)] = unitVec u := by
  funext x
  exact eq_of_beq (forall_fin_of_all _ (forall_fin_of_all _ lOfPoly_singleton_all u) x)

theorem qOfPoly_singleton (u : Fin 32) : qOfPoly [([u.val], 1)] = qZero := by
  apply qOfPoly_eq_zero_of_maxDeg_le_one
  simp [maxDeg]

private theorem cOut_aVar_bVar_all :
    (finList 4).all (fun i =>
      (finList 4).all (fun k =>
        (finList 4).all (fun j =>
          cOut i j (aVar i k) (bVar k j) && cOut i j (bVar k j) (aVar i k)))) = true := by
  decide

theorem cOut_aVar_bVar (i k j : Fin 4) :
    cOut i j (aVar i k) (bVar k j) = true ∧ cOut i j (bVar k j) (aVar i k) = true := by
  have h := forall_fin_of_all _ (forall_fin_of_all _ (forall_fin_of_all _ cOut_aVar_bVar_all i) k) j
  simp only [Bool.and_eq_true] at h
  exact h

private theorem iota_cOut_vars_all :
    (finList 4).all (fun i =>
      (finList 4).all (fun k =>
        (finList 4).all (fun j =>
          (finList 32).all (fun c =>
            (iota (cOut i j) (aVar i k) c == unitVec (bVar k j) c) &&
            (iota (cOut i j) (bVar k j) c == unitVec (aVar i k) c))))) = true := by
  decide

theorem iota_cOut_aVar (i k j : Fin 4) :
    iota (cOut i j) (aVar i k) = unitVec (bVar k j) := by
  funext c
  have h := forall_fin_of_all _ (forall_fin_of_all _ (forall_fin_of_all _
    (forall_fin_of_all _ iota_cOut_vars_all i) k) j) c
  simp only [Bool.and_eq_true] at h
  exact eq_of_beq h.1

theorem iota_cOut_bVar (i k j : Fin 4) :
    iota (cOut i j) (bVar k j) = unitVec (aVar i k) := by
  funext c
  have h := forall_fin_of_all _ (forall_fin_of_all _ (forall_fin_of_all _
    (forall_fin_of_all _ iota_cOut_vars_all i) k) j) c
  simp only [Bool.and_eq_true] at h
  exact eq_of_beq h.2

private theorem iota_projQuad_bVar_all :
    (finList 4).all (fun k0 =>
      (finList 4).all (fun k1 =>
        (finList 4).all (fun i =>
          (finList 4).all (fun j =>
            (finList 4).all (fun j0 =>
              (finList 32).all (fun c =>
                iota (projQuad k0 k1 (cOut i j)) (bVar k0 j0) c ==
                  (if j == j0 then unitVec (aVar i k0) c else false))))))) = true := by
  decide

private theorem iota_projQuad_aVar_all :
    (finList 4).all (fun k0 =>
      (finList 4).all (fun k1 =>
        (finList 4).all (fun i =>
          (finList 4).all (fun j =>
            (finList 4).all (fun i0 =>
              (finList 32).all (fun c =>
                iota (projQuad k0 k1 (cOut i j)) (aVar i0 k0) c ==
                  (if i == i0 then unitVec (bVar k0 j) c else false))))))) = true := by
  decide

theorem iota_projQuad_cOut_bVar (k0 k1 i j j0 : Fin 4) :
    iota (projQuad k0 k1 (cOut i j)) (bVar k0 j0) =
      if j == j0 then unitVec (aVar i k0) else vZero := by
  funext c
  have h := eq_of_beq (forall_fin_of_all _ (forall_fin_of_all _ (forall_fin_of_all _
    (forall_fin_of_all _ (forall_fin_of_all _ (forall_fin_of_all _
      iota_projQuad_bVar_all k0) k1) i) j) j0) c)
  by_cases hjj : (j == j0) = true
  · rw [if_pos hjj] at h ⊢; exact h
  · rw [if_neg hjj] at h ⊢; exact h

theorem iota_projQuad_cOut_aVar (k0 k1 i j i0 : Fin 4) :
    iota (projQuad k0 k1 (cOut i j)) (aVar i0 k0) =
      if i == i0 then unitVec (bVar k0 j) else vZero := by
  funext c
  have h := eq_of_beq (forall_fin_of_all _ (forall_fin_of_all _ (forall_fin_of_all _
    (forall_fin_of_all _ (forall_fin_of_all _ (forall_fin_of_all _
      iota_projQuad_aVar_all k0) k1) i) j) i0) c)
  by_cases hii : (i == i0) = true
  · rw [if_pos hii] at h ⊢; exact h
  · rw [if_neg hii] at h ⊢; exact h

theorem projQuad_symm (k0 k1 : Fin 4) (q : QuadForm) :
    projQuad k0 k1 q = projQuad k1 k0 q := by
  funext a b
  unfold projQuad keepPanel2
  rw [Bool.or_comm (panelOf a == k0) (panelOf a == k1),
      Bool.or_comm (panelOf b == k0) (panelOf b == k1)]

theorem projVec_zero (k0 k1 : Fin 4) : projVec k0 k1 vZero = vZero := by
  funext u; simp [projVec, vZero]

theorem projVec_add (k0 k1 : Fin 4) (x y : LinVec) :
    projVec k0 k1 (vAdd x y) = vAdd (projVec k0 k1 x) (projVec k0 k1 y) := by
  funext u; unfold projVec vAdd; exact and_bxor_distrib_left _ _ _

theorem projQuad_zero (k0 k1 : Fin 4) : projQuad k0 k1 qZero = qZero := by
  funext a b; simp [projQuad, qZero]

theorem projQuad_add (k0 k1 : Fin 4) (q1 q2 : QuadForm) :
    projQuad k0 k1 (qAdd q1 q2) = qAdd (projQuad k0 k1 q1) (projQuad k0 k1 q2) := by
  funext a b; unfold projQuad qAdd; exact and_bxor_distrib_left _ _ _

theorem projQuad_wedge (k0 k1 : Fin 4) (u v : LinVec) :
    projQuad k0 k1 (wedge u v) = wedge (projVec k0 k1 u) (projVec k0 k1 v) := by
  funext a b
  unfold projQuad wedge projVec
  cases keepPanel2 k0 k1 a <;> cases keepPanel2 k0 k1 b <;>
    cases u a <;> cases v b <;> cases u b <;> cases v a <;> rfl

def panelVars1 (k : Fin 4) : List (Fin 32) :=
  ((finList 4).map (fun i => aVar i k)) ++ ((finList 4).map (fun j => bVar k j))

def allPanel32 : List (Fin 32) :=
  panelVars1 ⟨0, by omega⟩ ++ panelVars1 ⟨1, by omega⟩ ++
  panelVars1 ⟨2, by omega⟩ ++ panelVars1 ⟨3, by omega⟩

private theorem allPanel32_distinct : allDistinct (allPanel32.map Fin.val) = true := by
  decide

private theorem finList32_distinct : allDistinct ((finList 32).map Fin.val) = true := by
  decide

private theorem finList4_distinct : allDistinct ((finList 4).map Fin.val) = true := by
  decide

private theorem panelVars1_distinct_all :
    (finList 4).all (fun k => allDistinct ((panelVars1 k).map Fin.val)) = true := by
  decide

private theorem allPanel32_props_all :
    (finList 4).all (fun k =>
      (panelVars1 k).all (fun u => panelOf u == k)) = true := by
  decide

theorem panelOf_mem_panelVars1 {k : Fin 4} {u : Fin 32} (hu : u ∈ panelVars1 k) :
    panelOf u = k := by
  have hk := forall_fin_of_all _ allPanel32_props_all k
  rw [List.all_eq_true] at hk
  exact eq_of_beq (hk u hu)

theorem u_mem_allPanel32 (u : Fin 32) : u ∈ allPanel32 := by
  unfold allPanel32 panelVars1
  by_cases hu16 : u.val < 16
  · let i : Fin 4 := ⟨u.val / 4, by omega⟩
    let k : Fin 4 := ⟨u.val % 4, by omega⟩
    have hueq : u = aVar i k := Fin.ext (by dsimp [aVar, i, k]; omega)
    rw [hueq]
    have hi_in : aVar i k ∈ (finList 4).map (fun i' => aVar i' k) :=
      List.mem_map.mpr ⟨i, mem_finList i, rfl⟩
    have hk_in : aVar i k ∈ ((finList 4).map (fun i' => aVar i' k)) ++ ((finList 4).map (fun j' => bVar k j')) :=
      List.mem_append_left _ hi_in
    rcases k with ⟨kv, hkv⟩
    have h4 : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 := by omega
    rcases h4 with rfl | rfl | rfl | rfl
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hk_in))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hk_in))
    · exact List.mem_append_left _ (List.mem_append_right _ hk_in)
    · exact List.mem_append_right _ hk_in
  · let k : Fin 4 := ⟨(u.val - 16) / 4, by omega⟩
    let j : Fin 4 := ⟨(u.val - 16) % 4, by omega⟩
    have hueq : u = bVar k j := Fin.ext (by dsimp [bVar, k, j]; omega)
    rw [hueq]
    have hj_in : bVar k j ∈ (finList 4).map (fun j' => bVar k j') :=
      List.mem_map.mpr ⟨j, mem_finList j, rfl⟩
    have hk_in : bVar k j ∈ ((finList 4).map (fun i' => aVar i' k)) ++ ((finList 4).map (fun j' => bVar k j')) :=
      List.mem_append_right _ hj_in
    rcases k with ⟨kv, hkv⟩
    have h4 : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 := by omega
    rcases h4 with rfl | rfl | rfl | rfl
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hk_in))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hk_in))
    · exact List.mem_append_left _ (List.mem_append_right _ hk_in)
    · exact List.mem_append_right _ hk_in

theorem u_appears_in_cOut (u : Fin 32) :
    ∃ i j : Fin 4, ∃ x : Fin 32, cOut i j u x = true := by
  by_cases hu16 : u.val < 16
  · let i : Fin 4 := ⟨u.val / 4, by omega⟩
    let k : Fin 4 := ⟨u.val % 4, by omega⟩
    let j : Fin 4 := ⟨0, by omega⟩
    have hueq : u = aVar i k := Fin.ext (by dsimp [aVar, i, k]; omega)
    rw [hueq]
    exact ⟨i, j, bVar k j, (cOut_aVar_bVar i k j).1⟩
  · let k : Fin 4 := ⟨(u.val - 16) / 4, by omega⟩
    let j : Fin 4 := ⟨(u.val - 16) % 4, by omega⟩
    let i : Fin 4 := ⟨0, by omega⟩
    have hueq : u = bVar k j := Fin.ext (by dsimp [bVar, k, j]; omega)
    rw [hueq]
    exact ⟨i, j, aVar i k, (cOut_aVar_bVar i k j).2⟩

theorem cOut_mem_cOutList (i j : Fin 4) : cOut i j ∈ cOutList := by
  unfold cOutList
  rw [List.mem_map]
  let idx : Fin 16 := ⟨4 * i.val + j.val, by omega⟩
  refine ⟨idx, mem_finList idx, ?_⟩
  unfold cOutIdx
  have hi : (⟨idx.val / 4, by omega⟩ : Fin 4) = i := Fin.ext (by dsimp [idx]; omega)
  have hj : (⟨idx.val % 4, by omega⟩ : Fin 4) = j := Fin.ext (by dsimp [idx]; omega)
  rw [hi, hj]

/-! ### Part 1: `maskXor` Group Laws, `extendIndep`, and Coset Rank-Nullity over `F_2` -/

open Classical

theorem noDup_of_map {α β : Type} (f : α → β) {xs : List α} (h : NoDup (xs.map f)) :
    NoDup xs := by
  induction xs with
  | nil => trivial
  | cons x tl ih =>
    rcases h with ⟨hnot, htl⟩
    exact ⟨fun hm => hnot (List.mem_map.mpr ⟨x, hm, rfl⟩), ih htl⟩

theorem noDup_allPanel32 : NoDup allPanel32 :=
  noDup_of_map Fin.val (noDup_of_allDistinct allPanel32_distinct)

theorem noDup_finList32 : NoDup (finList 32) :=
  noDup_of_map Fin.val (noDup_of_allDistinct finList32_distinct)

theorem noDup_finList4 : NoDup (finList 4) :=
  noDup_of_map Fin.val (noDup_of_allDistinct finList4_distinct)

theorem noDup_panelVars1 (k : Fin 4) : NoDup (panelVars1 k) :=
  noDup_of_map Fin.val (noDup_of_allDistinct (forall_fin_of_all _ panelVars1_distinct_all k))

theorem pow2_add (a b : Nat) : pow2 (a + b) = pow2 a * pow2 b := by
  induction a with
  | zero => simp [Nat.one_mul]
  | succ a ih =>
    rw [Nat.succ_add, pow2_succ, pow2_succ, ih, Nat.mul_assoc]

theorem div_mod_unique {d q r m : Nat} (hr : r < d) (heq : d * q + r = m) :
    m / d = q ∧ m % d = r := by
  have hd_pos : 0 < d := by omega
  have hdm := Nat.div_add_mod m d
  have hrm : m % d < d := Nat.mod_lt m hd_pos
  have hqeq : m / d = q := by
    by_cases hlt : m / d < q
    · have hle : d * (m / d + 1) ≤ d * q := Nat.mul_le_mul_left d (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hle
      omega
    · by_cases hgt : q < m / d
      · have hle : d * (q + 1) ≤ d * (m / d) := Nat.mul_le_mul_left d (by omega)
        rw [Nat.mul_add, Nat.mul_one] at hle
        omega
      · omega
  rw [hqeq] at hdm
  exact ⟨hqeq, by omega⟩

theorem div_lt_of_lt_mul {a b z : Nat} (ha : 0 < a) (h : z < a * b) : z / a < b := by
  by_cases hlt : z / a < b
  · exact hlt
  · have hle : a * b ≤ a * (z / a) := Nat.mul_le_mul_left a (by omega)
    have hdm := Nat.div_add_mod z a
    omega

theorem maskXor_self (n : Nat) : ∀ m : Nat, maskXor n m m = 0 := by
  induction n with
  | zero => intro _; rfl
  | succ n ih => intro m; simp [maskXor, bxor_self, ih (m / 2)]

theorem maskXor_zero_right (n : Nat) : ∀ m : Nat, m < pow2 n → maskXor n m 0 = m := by
  induction n with
  | zero => intro m hm; simp at hm; omega
  | succ n ih =>
    intro m hm
    rw [pow2_succ] at hm
    have ihr := ih (m / 2) (by omega)
    simp only [maskXor, Nat.zero_div, Nat.zero_mod]
    have h0f : ((0 == 1) = false) := rfl
    rw [h0f, bxor_false, ihr]
    by_cases hm1 : m % 2 = 1
    · have hb : (m % 2 == 1) = true := by simp [hm1]
      rw [if_pos hb]; omega
    · have hm0 : m % 2 = 0 := by omega
      have hb : ¬ ((m % 2 == 1) = true) := by simp [hm0]
      rw [if_neg hb]; omega

theorem maskXor_comm (n : Nat) : ∀ m1 m2 : Nat, maskXor n m1 m2 = maskXor n m2 m1 := by
  induction n with
  | zero => intro _ _; rfl
  | succ n ih => intro m1 m2; simp only [maskXor]; rw [bxor_comm, ih (m1 / 2) (m2 / 2)]

theorem maskXor_assoc (n : Nat) :
    ∀ m1 m2 m3 : Nat, maskXor n (maskXor n m1 m2) m3 = maskXor n m1 (maskXor n m2 m3) := by
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro m1 m2 m3
    simp only [maskXor]
    let b1 := (m1 % 2 == 1)
    let b2 := (m2 % 2 == 1)
    let b3 := (m3 % 2 == 1)
    let r12 := maskXor n (m1 / 2) (m2 / 2)
    let r23 := maskXor n (m2 / 2) (m3 / 2)
    have hmod12 : (((if bxor b1 b2 then 1 else 0) + 2 * r12) % 2 == 1) = bxor b1 b2 := by
      cases bxor b1 b2 <;> simp <;> omega
    have hdiv12 : ((if bxor b1 b2 then 1 else 0) + 2 * r12) / 2 = r12 := by
      cases bxor b1 b2 <;> simp <;> omega
    have hmod23 : (((if bxor b2 b3 then 1 else 0) + 2 * r23) % 2 == 1) = bxor b2 b3 := by
      cases bxor b2 b3 <;> simp <;> omega
    have hdiv23 : ((if bxor b2 b3 then 1 else 0) + 2 * r23) / 2 = r23 := by
      cases bxor b2 b3 <;> simp <;> omega
    change (if bxor (((if bxor b1 b2 then 1 else 0) + 2 * r12) % 2 == 1) b3 then 1 else 0) +
           2 * maskXor n (((if bxor b1 b2 then 1 else 0) + 2 * r12) / 2) (m3 / 2) =
           (if bxor b1 (((if bxor b2 b3 then 1 else 0) + 2 * r23) % 2 == 1) then 1 else 0) +
           2 * maskXor n (m1 / 2) (((if bxor b2 b3 then 1 else 0) + 2 * r23) / 2)
    rw [hmod12, hdiv12, hmod23, hdiv23, bxor_assoc]
    dsimp [r12, r23]
    rw [ih (m1 / 2) (m2 / 2) (m3 / 2)]

theorem eq_of_maskXor_eq_zero (n : Nat) :
    ∀ m1 m2 : Nat, m1 < pow2 n → m2 < pow2 n → maskXor n m1 m2 = 0 → m1 = m2 := by
  intro m1 m2 hm1 hm2 hz
  have h1 := congrArg (fun x => maskXor n x m2) hz
  rw [maskXor_comm n 0 m2, maskXor_zero_right n m2 hm2,
      maskXor_assoc, maskXor_self, maskXor_zero_right n m1 hm1] at h1
  exact h1

theorem maskXor_swap_eq {r a1 b1 a2 b2 : Nat}
    (ha1 : a1 < pow2 r) (hb1 : b1 < pow2 r) (ha2 : a2 < pow2 r) (hb2 : b2 < pow2 r)
    (h : maskXor r a1 b1 = maskXor r a2 b2) :
    maskXor r a1 a2 = maskXor r b1 b2 := by
  have h1 := congrArg (fun x => maskXor r x (maskXor r b1 a2)) h
  have hlhs : maskXor r (maskXor r a1 b1) (maskXor r b1 a2) = maskXor r a1 a2 := by
    rw [maskXor_assoc, ← maskXor_assoc r b1 b1 a2, maskXor_self,
        maskXor_comm r 0 a2, maskXor_zero_right r a2 ha2]
  have hrhs : maskXor r (maskXor r a2 b2) (maskXor r b1 a2) = maskXor r b1 b2 := by
    rw [maskXor_comm r a2 b2, maskXor_comm r b1 a2, maskXor_assoc,
        ← maskXor_assoc r a2 a2 b1, maskXor_self, maskXor_comm r 0 b1,
        maskXor_zero_right r b1 hb1, maskXor_comm r b2 b1]
  rw [hlhs, hrhs] at h1
  exact h1

def xorMasks (r : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | m :: ms, sel =>
    let tail := xorMasks r ms (sel / 2)
    if sel % 2 == 1 then maskXor r m tail else tail

theorem xorMasks_zero (r : Nat) (ms : List Nat) : xorMasks r ms 0 = 0 := by
  induction ms with
  | nil => rfl
  | cons _ ms ih => simp [xorMasks, ih]

theorem xorMasks_lt_pow2 (r : Nat) (ms : List Nat) (sel : Nat) :
    xorMasks r ms sel < pow2 r := by
  induction ms generalizing sel with
  | nil => exact pow2_pos r
  | cons m ms ih =>
    simp only [xorMasks]
    by_cases hb : (sel % 2 == 1) = true
    · rw [if_pos hb]; exact maskXor_lt_pow2 r m _
    · rw [if_neg hb]; exact ih (sel / 2)

theorem xorMasks_maskXor (r : Nat) (ms : List Nat) (hms : ∀ m ∈ ms, m < pow2 r) :
    ∀ s1 s2 : Nat,
      xorMasks r ms (maskXor ms.length s1 s2) =
        maskXor r (xorMasks r ms s1) (xorMasks r ms s2) := by
  induction ms with
  | nil => intro _ _; simp [xorMasks, maskXor_self]
  | cons m ms ih =>
    intro s1 s2
    have ihr := ih (fun x hx => hms x (List.Mem.tail _ hx)) (s1 / 2) (s2 / 2)
    let b1 := (s1 % 2 == 1)
    let b2 := (s2 % 2 == 1)
    let rm := maskXor ms.length (s1 / 2) (s2 / 2)
    let bit := if bxor b1 b2 then 1 else 0
    have hmod : ((bit + 2 * rm) % 2 == 1) = bxor b1 b2 := by
      dsimp [bit]; cases bxor b1 b2 <;> simp <;> omega
    have hdiv : (bit + 2 * rm) / 2 = rm := by
      dsimp [bit]; cases bxor b1 b2 <;> simp <;> omega
    simp only [List.length_cons, maskXor, xorMasks]
    change (if (bit + 2 * rm) % 2 == 1 then maskXor r m (xorMasks r ms ((bit + 2 * rm) / 2))
            else xorMasks r ms ((bit + 2 * rm) / 2)) =
           maskXor r (if b1 then maskXor r m (xorMasks r ms (s1 / 2)) else xorMasks r ms (s1 / 2))
                     (if b2 then maskXor r m (xorMasks r ms (s2 / 2)) else xorMasks r ms (s2 / 2))
    rw [hmod, hdiv]
    dsimp [rm]
    rw [ihr]
    let x := xorMasks r ms (s1 / 2)
    let y := xorMasks r ms (s2 / 2)
    have hxy_lt : maskXor r x y < pow2 r := maskXor_lt_pow2 r x y
    change (if bxor b1 b2 = true then maskXor r m (maskXor r x y) else maskXor r x y) =
           maskXor r (if b1 = true then maskXor r m x else x) (if b2 = true then maskXor r m y else y)
    cases b1 <;> cases b2 <;> simp [bxor]
    · rw [← maskXor_assoc, maskXor_comm r m x, maskXor_assoc]
    · rw [maskXor_assoc]
    · rw [maskXor_assoc r m x (maskXor r m y), ← maskXor_assoc r x m y,
          maskXor_comm r x m, maskXor_assoc r m x y, ← maskXor_assoc r m m (maskXor r x y),
          maskXor_self, maskXor_comm r 0 _, maskXor_zero_right r _ hxy_lt]

theorem comb_xorMasks {V : Type} (M : XorMod V) (gs : List V) (ms : List Nat) (sel : Nat) :
    comb M gs (xorMasks gs.length ms sel) = comb M (ms.map (comb M gs)) sel := by
  induction ms generalizing sel with
  | nil => simp [xorMasks, comb, comb_zero]
  | cons m ms ih =>
    simp only [xorMasks, List.map_cons, comb]
    rw [← ih (sel / 2)]
    by_cases hb : (sel % 2 == 1) = true
    · rw [if_pos hb, if_pos hb, comb_maskXor]
    · rw [if_neg hb, if_neg hb]

theorem inSpan_comb_any {V : Type} (M : XorMod V) (W gs : List V)
    (hsub : ∀ g ∈ gs, InSpan M W g) (sel : Nat) :
    InSpan M W (comb M gs sel) := by
  induction gs generalizing sel with
  | nil => exact inSpan_zero M W
  | cons g gs ih =>
    simp only [comb]
    have hr := ih (fun x hx => hsub x (List.Mem.tail _ hx)) (sel / 2)
    by_cases hb : (sel % 2 == 1) = true
    · rw [if_pos hb]; exact inSpan_add M W (hsub g (List.Mem.head _)) hr
    · rw [if_neg hb]; exact hr

theorem comb_append {V : Type} (M : XorMod V) (xs ys : List V) (m : Nat) :
    comb M (xs ++ ys) m =
      M.add (comb M xs (m % pow2 xs.length)) (comb M ys (m / pow2 xs.length)) := by
  induction xs generalizing m with
  | nil =>
    simp [comb, pow2_zero, M.zero_add]
  | cons x xs ih =>
    let P := pow2 xs.length
    have hP_pos : 0 < P := pow2_pos xs.length
    let q := (m / 2) / P
    let rem := (m / 2) % P
    have hrem_lt : rem < P := Nat.mod_lt (m / 2) hP_pos
    have hdm1 := Nat.div_add_mod (m / 2) P
    have hdm2 := Nat.div_add_mod m 2
    have h2rem_lt : 2 * rem + m % 2 < 2 * P := by omega
    have heq_m : (2 * P) * q + (2 * rem + m % 2) = m := by
      have : (2 * P) * q = 2 * (P * q) := Nat.mul_assoc 2 P q
      rw [this]; dsimp [q, rem] at *; omega
    obtain ⟨hdiv_eq, hmod_eq⟩ := div_mod_unique h2rem_lt heq_m
    have hm_len : pow2 (x :: xs).length = 2 * P := rfl
    rw [hm_len, hdiv_eq, hmod_eq]
    have hbit : ((2 * rem + m % 2) % 2 == 1) = (m % 2 == 1) := by
      have : (2 * rem + m % 2) % 2 = m % 2 := by omega
      rw [this]
    have hhalf : (2 * rem + m % 2) / 2 = rem := by omega
    simp only [List.cons_append, comb]
    rw [ih (m / 2)]
    dsimp [P, q, rem] at hbit hhalf ⊢
    rw [hbit, hhalf]
    by_cases hb : (m % 2 == 1) = true
    · rw [if_pos hb, if_pos hb, M.add_assoc]
    · rw [if_neg hb, if_neg hb]

theorem comb_linear_map {V1 V2 : Type} (M1 : XorMod V1) (M2 : XorMod V2)
    (f : V1 → V2) (hf0 : f M1.zero = M2.zero)
    (hfa : ∀ x y, f (M1.add x y) = M2.add (f x) (f y))
    (gs : List V1) (m : Nat) :
    f (comb M1 gs m) = comb M2 (gs.map f) m := by
  induction gs generalizing m with
  | nil => exact hf0
  | cons g gs ih =>
    simp only [comb, List.map_cons]
    by_cases hb : (m % 2 == 1) = true
    · rw [if_pos hb, if_pos hb, hfa, ih (m / 2)]
    · rw [if_neg hb, if_neg hb, ih (m / 2)]

theorem inSpan_linear_map {V1 V2 : Type} (M1 : XorMod V1) (M2 : XorMod V2)
    (f : V1 → V2) (hf0 : f M1.zero = M2.zero)
    (hfa : ∀ x y, f (M1.add x y) = M2.add (f x) (f y))
    (gs : List V1) {v : V1} (h : InSpan M1 gs v) :
    InSpan M2 (gs.map f) (f v) := by
  obtain ⟨m, hlt, rfl⟩ := h
  exact ⟨m, by simpa using hlt, (comb_linear_map M1 M2 f hf0 hfa gs m).symm⟩

def LinIndep {V : Type} (M : XorMod V) (bs : List V) : Prop :=
  ∀ m, m < pow2 bs.length → m > 0 → comb M bs m ≠ M.zero

def LinIndepMod {V : Type} (M : XorMod V) (W : List V) (cs : List V) : Prop :=
  ∀ m, m < pow2 cs.length → m > 0 → ¬ InSpan M W (comb M cs m)

theorem comb_inj_of_linIndep {V : Type} (M : XorMod V) {bs : List V}
    (hli : LinIndep M bs) {m1 m2 : Nat}
    (hm1 : m1 < pow2 bs.length) (hm2 : m2 < pow2 bs.length)
    (heq : comb M bs m1 = comb M bs m2) : m1 = m2 := by
  let dm := maskXor bs.length m1 m2
  have hdm_lt : dm < pow2 bs.length := maskXor_lt_pow2 bs.length m1 m2
  have hcz : comb M bs dm = M.zero := by rw [comb_maskXor, heq, M.add_self]
  by_cases hpos : dm > 0
  · exact False.elim (hli dm hdm_lt hpos hcz)
  · exact eq_of_maskXor_eq_zero bs.length m1 m2 hm1 hm2 (by omega)

theorem linIndep_le_span_length {V : Type} (M : XorMod V) {as bs : List V}
    (hli : LinIndep M as) (hsp : ∀ a ∈ as, InSpan M bs a) :
    as.length ≤ bs.length := by
  have hall : ∀ x, x < pow2 as.length → ∃ y, y < pow2 bs.length ∧ comb M bs y = comb M as x :=
    fun x hx => inSpan_mono M as hsp ⟨x, hx, rfl⟩
  let f : Nat → Nat := fun x =>
    if hx : x < pow2 as.length then Classical.choose (hall x hx) else 0
  apply le_of_pow2_le
  apply inj_le (pow2 bs.length) (pow2 as.length) f
  · intro x hx
    dsimp [f]; rw [dif_pos hx]
    exact (Classical.choose_spec (hall x hx)).1
  · intro x1 x2 hx1 hx2 hfeq
    dsimp [f] at hfeq
    rw [dif_pos hx1, dif_pos hx2] at hfeq
    have hc1 := (Classical.choose_spec (hall x1 hx1)).2
    have hc2 := (Classical.choose_spec (hall x2 hx2)).2
    rw [hfeq] at hc1; rw [hc1] at hc2
    exact comb_inj_of_linIndep M hli hx1 hx2 hc2.symm

/-- Coset Rank-Nullity over `F_2`: handles arbitrary hybrid `(l_j, q_j)` cells in `liveRest`. -/
theorem coset_rank_nullity {r : Nat} (l_init : List LinVec) (q_init : List QuadForm)
    (hl_len : l_init.length = r) (hq_len : q_init.length = r)
    (W : List QuadForm) (bs : List LinVec) (cs : List QuadForm)
    (hbs_li : LinIndep linXorMod bs)
    (hbs_wit : ∀ b ∈ bs, ∃ m, m < pow2 r ∧
      comb linXorMod l_init m = b ∧ InSpan quadXorMod W (comb quadXorMod q_init m))
    (hcs_li : LinIndepMod quadXorMod W cs)
    (hcs_wit : ∀ c ∈ cs, ∃ μ, μ < pow2 r ∧
      InSpan quadXorMod W (qAdd c (comb quadXorMod q_init μ))) :
    bs.length + cs.length ≤ r := by
  let k := bs.length
  let c := cs.length
  let mOf : LinVec → Nat := fun b =>
    if hb : b ∈ bs then Classical.choose (hbs_wit b hb) else 0
  let μOf : QuadForm → Nat := fun q =>
    if hq : q ∈ cs then Classical.choose (hcs_wit q hq) else 0
  let mList := bs.map mOf
  let μList := cs.map μOf
  have hm_len : mList.length = k := List.length_map
  have hμ_len : μList.length = c := List.length_map
  have hm_lt : ∀ m ∈ mList, m < pow2 r := by
    intro m hm; rw [List.mem_map] at hm; obtain ⟨b, hb, rfl⟩ := hm
    dsimp [mOf]; rw [dif_pos hb]; exact (Classical.choose_spec (hbs_wit b hb)).1
  have hm_qsub : ∀ q ∈ mList.map (comb quadXorMod q_init), InSpan quadXorMod W q := by
    intro q hq; rw [List.mem_map] at hq; obtain ⟨m, hm, rfl⟩ := hq
    rw [List.mem_map] at hm; obtain ⟨b, hb, rfl⟩ := hm
    dsimp [mOf]; rw [dif_pos hb]; exact (Classical.choose_spec (hbs_wit b hb)).2.2
  have hm_map_l : mList.map (comb linXorMod l_init) = bs := by
    rw [List.map_map]
    suffices ∀ xs : List LinVec, (∀ b ∈ xs, b ∈ bs) →
        xs.map (comb linXorMod l_init ∘ mOf) = xs from this bs (fun _ h => h)
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons x tl ih =>
      have hx : x ∈ bs := hxs x (List.Mem.head _)
      simp only [List.map_cons, Function.comp_apply]
      have hxeq : comb linXorMod l_init (mOf x) = x := by
        dsimp [mOf]; rw [dif_pos hx]; exact (Classical.choose_spec (hbs_wit x hx)).2.1
      rw [hxeq, ih (fun y hy => hxs y (List.Mem.tail _ hy))]
  have hμ_lt : ∀ μ ∈ μList, μ < pow2 r := by
    intro μ hμ; rw [List.mem_map] at hμ; obtain ⟨q, hq, rfl⟩ := hμ
    dsimp [μOf]; rw [dif_pos hq]; exact (Classical.choose_spec (hcs_wit q hq)).1
  have hm_qspan : ∀ x : Nat, InSpan quadXorMod W (comb quadXorMod q_init (xorMasks r mList x)) := by
    intro x
    rw [← hq_len, comb_xorMasks quadXorMod q_init mList x]
    exact inSpan_comb_any quadXorMod W _ hm_qsub x
  have hμ_qspan : ∀ y : Nat,
      InSpan quadXorMod W (qAdd (comb quadXorMod cs y) (comb quadXorMod q_init (xorMasks r μList y))) := by
    intro y
    rw [← hq_len, comb_xorMasks quadXorMod q_init μList y, hq_len]
    suffices ∀ (qs : List QuadForm) (s : Nat), (∀ q ∈ qs, q ∈ cs) →
        InSpan quadXorMod W (qAdd (comb quadXorMod qs s) (comb quadXorMod (qs.map (comb quadXorMod q_init ∘ μOf)) s)) by
      have h := this cs y (fun _ h => h)
      rwa [← List.map_map] at h
    intro qs s hqs
    induction qs generalizing s with
    | nil =>
      simp only [comb, List.map_nil, quadXorMod.add_zero]
      exact inSpan_zero quadXorMod W
    | cons q0 qtl ih =>
      simp only [comb, List.map_cons]
      have hr := ih (s / 2) (fun q hq => hqs q (List.Mem.tail _ hq))
      by_cases hb : (s % 2 == 1) = true
      · rw [if_pos hb, if_pos hb]
        have hq0_in : q0 ∈ cs := hqs q0 (List.Mem.head _)
        have hq0_sp : InSpan quadXorMod W (qAdd q0 (comb quadXorMod q_init (μOf q0))) := by
          dsimp [μOf]; rw [dif_pos hq0_in]
          exact (Classical.choose_spec (hcs_wit q0 hq0_in)).2
        have hrearr : ∀ a b x y : QuadForm, qAdd (qAdd a x) (qAdd b y) = qAdd (qAdd a b) (qAdd x y) := by
          intro a b x y; funext i j; dsimp [qAdd]
          cases a i j <;> cases b i j <;> cases x i j <;> cases y i j <;> rfl
        change InSpan quadXorMod W (qAdd (qAdd q0 _) (qAdd (comb quadXorMod q_init (μOf q0)) _))
        rw [hrearr]
        exact inSpan_add quadXorMod W hq0_sp hr
      · rw [if_neg hb, if_neg hb]; exact hr
  apply le_of_pow2_le
  let g : Nat → Nat := fun z =>
    maskXor r (xorMasks r mList (z % pow2 k)) (xorMasks r μList (z / pow2 k))
  apply inj_le (pow2 r) (pow2 (k + c)) g
  · intro z _; exact maskXor_lt_pow2 r _ _
  · intro z1 z2 hz1 hz2 hgeq
    rw [pow2_add] at hz1 hz2
    have hpk_pos : 0 < pow2 k := pow2_pos k
    let x1 := z1 % pow2 k; let y1 := z1 / pow2 k
    let x2 := z2 % pow2 k; let y2 := z2 / pow2 k
    have hx1 : x1 < pow2 k := Nat.mod_lt z1 hpk_pos
    have hx2 : x2 < pow2 k := Nat.mod_lt z2 hpk_pos
    have hy1 : y1 < pow2 c := div_lt_of_lt_mul hpk_pos hz1
    have hy2 : y2 < pow2 c := div_lt_of_lt_mul hpk_pos hz2
    have hswap := maskXor_swap_eq
      (xorMasks_lt_pow2 r mList x1) (xorMasks_lt_pow2 r μList y1)
      (xorMasks_lt_pow2 r mList x2) (xorMasks_lt_pow2 r μList y2) hgeq
    rw [← hm_len] at hx1 hx2
    rw [← hμ_len] at hy1 hy2
    let dx := maskXor mList.length x1 x2
    let dy := maskXor μList.length y1 y2
    have hdx_eq : xorMasks r mList dx = maskXor r (xorMasks r mList x1) (xorMasks r mList x2) :=
      xorMasks_maskXor r mList hm_lt x1 x2
    have hdy_eq : xorMasks r μList dy = maskXor r (xorMasks r μList y1) (xorMasks r μList y2) :=
      xorMasks_maskXor r μList hμ_lt y1 y2
    rw [← hdx_eq, ← hdy_eq] at hswap
    have hq_dy_in : InSpan quadXorMod W (comb quadXorMod q_init (xorMasks r μList dy)) := by
      rw [← hswap]; exact hm_qspan dx
    have hcs_dy_in : InSpan quadXorMod W (comb quadXorMod cs dy) := by
      have hsum := inSpan_add quadXorMod W (hμ_qspan dy) hq_dy_in
      change InSpan quadXorMod W (qAdd (qAdd (comb quadXorMod cs dy) _) _) at hsum
      rwa [quadXorMod.add_assoc, quadXorMod.add_self, quadXorMod.add_zero] at hsum
    have hdy_lt : dy < pow2 c := by rw [← hμ_len]; exact maskXor_lt_pow2 _ y1 y2
    have hdy0 : dy = 0 := by
      by_cases hp : dy > 0
      · exact False.elim (hcs_li dy hdy_lt hp hcs_dy_in)
      · omega
    have hy_eq : y1 = y2 := eq_of_maskXor_eq_zero μList.length y1 y2 hy1 hy2 hdy0
    rw [hdy0, xorMasks_zero] at hswap
    have hbs_dx0 : comb linXorMod bs dx = vZero := by
      have h1 : comb linXorMod l_init (xorMasks r mList dx) = vZero := by
        rw [hswap]; exact comb_zero linXorMod l_init
      rw [← hl_len, comb_xorMasks linXorMod l_init mList dx, hm_map_l] at h1
      exact h1
    have hdx_lt : dx < pow2 k := by rw [← hm_len]; exact maskXor_lt_pow2 _ x1 x2
    have hdx0 : dx = 0 := by
      by_cases hp : dx > 0
      · exact False.elim (hbs_li dx hdx_lt hp hbs_dx0)
      · omega
    have hx_eq : x1 = x2 := eq_of_maskXor_eq_zero mList.length x1 x2 hx1 hx2 hdx0
    have hd1 := Nat.div_add_mod z1 (pow2 k)
    have hd2 := Nat.div_add_mod z2 (pow2 k)
    change pow2 k * y1 + x1 = z1 at hd1
    change pow2 k * y2 + x2 = z2 at hd2
    rw [hx_eq, hy_eq] at hd1
    omega

noncomputable def extendIndep {V : Type} (M : XorMod V) (gs : List V) : List V → List V
  | [] => []
  | x :: xs =>
    if decide (InSpan M gs x) then extendIndep M gs xs
    else x :: extendIndep M (x :: gs) xs

theorem extendIndep_sub {V : Type} (M : XorMod V) (gs xs : List V) :
    ∀ v ∈ extendIndep M gs xs, v ∈ xs := by
  induction xs generalizing gs with
  | nil => intro _ h; cases h
  | cons x xs ih =>
    intro v hv; simp only [extendIndep] at hv
    by_cases hc : (decide (InSpan M gs x) = true)
    · rw [if_pos hc] at hv; exact List.Mem.tail _ (ih gs v hv)
    · rw [if_neg hc] at hv
      cases hv with
      | head => exact List.Mem.head _
      | tail _ htl => exact List.Mem.tail _ (ih (x :: gs) v htl)

theorem extendIndep_span {V : Type} (M : XorMod V) (gs xs : List V) :
    ∀ x ∈ xs, InSpan M (extendIndep M gs xs ++ gs) x := by
  induction xs generalizing gs with
  | nil => intro _ h; cases h
  | cons x xs ih =>
    intro y hy; simp only [extendIndep]
    by_cases hc : (decide (InSpan M gs x) = true)
    · rw [if_pos hc]
      cases hy with
      | head =>
        exact inSpan_mono M gs
          (fun g hg => inSpan_mem M _ (List.mem_append_right _ hg))
          (of_decide_eq_true hc)
      | tail _ htl => exact ih gs y htl
    · rw [if_neg hc]
      cases hy with
      | head => exact inSpan_mem M _ (List.Mem.head _)
      | tail _ htl =>
        exact inSpan_mono M (extendIndep M (x :: gs) xs ++ (x :: gs))
          (fun g hg => by
            rcases List.mem_append.mp hg with h1 | h2
            · exact inSpan_mem M _ (List.Mem.tail _ (List.mem_append_left _ h1))
            · cases h2 with
              | head => exact inSpan_mem M _ (List.Mem.head _)
              | tail _ h3 => exact inSpan_mem M _ (List.Mem.tail _ (List.mem_append_right _ h3)))
          (ih (x :: gs) y htl)

theorem extendIndep_linIndepMod {V : Type} (M : XorMod V) (gs xs : List V) :
    LinIndepMod M gs (extendIndep M gs xs) := by
  induction xs generalizing gs with
  | nil => intro m hm hp; simp at hm; omega
  | cons x xs ih =>
    simp only [extendIndep]
    by_cases hc : (decide (InSpan M gs x) = true)
    · rw [if_pos hc]; exact ih gs
    · rw [if_neg hc]
      have hnot : ¬ InSpan M gs x := of_decide_eq_false (by cases hd : decide (InSpan M gs x); rfl; exact False.elim (hc hd))
      let tail := extendIndep M (x :: gs) xs
      have iht : LinIndepMod M (x :: gs) tail := ih (x :: gs)
      intro m hm hp hsp
      simp only [List.length_cons, pow2_succ] at hm
      simp only [comb] at hsp
      by_cases hb : (m % 2 == 1) = true
      · rw [if_pos hb] at hsp
        by_cases hmz : m / 2 = 0
        · rw [hmz, comb_zero, M.add_zero] at hsp
          exact hnot hsp
        · have hx_in : InSpan M (x :: gs) x := inSpan_mem M (x :: gs) (List.Mem.head _)
          have hsp_lifted : InSpan M (x :: gs) (M.add x (comb M tail (m / 2))) :=
            inSpan_mono M gs (fun g hg => inSpan_mem M (x :: gs) (List.Mem.tail _ hg)) hsp
          have hrem_in : InSpan M (x :: gs) (comb M tail (m / 2)) := by
            have hsum := inSpan_add M (x :: gs) hx_in hsp_lifted
            rwa [← M.add_assoc, M.add_self, M.zero_add] at hsum
          exact iht (m / 2) (by omega) (by omega) hrem_in
      · rw [if_neg hb] at hsp
        have hm0 : m % 2 = 0 := by
          by_cases h1 : m % 2 = 1; { exact False.elim (hb (by simp [h1])) }; omega
        have hsp_lifted : InSpan M (x :: gs) (comb M tail (m / 2)) :=
          inSpan_mono M gs (fun g hg => inSpan_mem M (x :: gs) (List.Mem.tail _ hg)) hsp
        exact iht (m / 2) (by omega) (by omega) hsp_lifted

theorem extendIndep_nil_linIndep {V : Type} (M : XorMod V) (xs : List V) :
    LinIndep M (extendIndep M [] xs) := by
  have hmod := extendIndep_linIndepMod M [] xs
  intro m hm hp heq
  exact hmod m hm hp ⟨0, pow2_pos 0, heq.symm⟩

theorem linIndep_unitVecs {us : List (Fin 32)} (hnd : NoDup us) :
    LinIndep linXorMod (us.map unitVec) := by
  induction us with
  | nil => intro m hm hp; simp at hm; omega
  | cons u us ih =>
    rcases hnd with ⟨hunot, hnd_tl⟩
    intro m hm hp heq
    simp only [List.map_cons, List.length_cons, pow2_succ] at hm
    simp only [List.map_cons, comb] at heq
    have hrest_u : (comb linXorMod (us.map unitVec) (m / 2)) u = false := by
      apply eval_comb_false_of_all_false linXorMod (us.map unitVec) (fun v => v u)
        rfl (fun _ _ => rfl)
      intro v hv
      rw [List.mem_map] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      have hne : u ≠ w := fun he => hunot (by subst he; exact hw)
      exact beq_false_of_ne' hne
    by_cases hb : (m % 2 == 1) = true
    · rw [if_pos hb] at heq
      have hval := congrFun heq u
      change bxor (unitVec u u) ((comb linXorMod (us.map unitVec) (m / 2)) u) = false at hval
      have huu : unitVec u u = true := beq_true_of_eq' rfl
      rw [huu, hrest_u] at hval
      cases hval
    · rw [if_neg hb] at heq
      have hm0 : m % 2 = 0 := by
        by_cases h1 : m % 2 = 1; { exact False.elim (hb (by simp [h1])) }; omega
      exact ih hnd_tl (m / 2) (by simp; omega) (by omega) heq

def liftFilterMaskMap {α : Type} (p : α → Bool) : List α → Nat → Nat
  | [], _ => 0
  | x :: xs, m =>
    if p x then (m % 2) + 2 * liftFilterMaskMap p xs (m / 2)
    else 2 * liftFilterMaskMap p xs m

theorem liftFilterMaskMap_props {α V : Type} (M : XorMod V) (f : α → V) (p : α → Bool) (xs : List α) :
    ∀ m : Nat, m < pow2 (xs.filter p).length → m > 0 →
      liftFilterMaskMap p xs m < pow2 xs.length ∧
      liftFilterMaskMap p xs m > 0 ∧
      comb M (xs.map f) (liftFilterMaskMap p xs m) = comb M ((xs.filter p).map f) m := by
  induction xs with
  | nil => intro m hm hp; simp at hm; omega
  | cons x xs ih =>
    intro m hm hp
    simp only [List.length_cons, pow2_succ, List.map_cons, liftFilterMaskMap]
    cases hpx : p x
    · rw [filter_cons_neg p x xs hpx] at hm ⊢
      obtain ⟨hlt, hpos, hcomb⟩ := ih m hm hp
      have hmod0 : ¬ (((2 * liftFilterMaskMap p xs m) % 2 == 1) = true) := by
        have : (2 * liftFilterMaskMap p xs m) % 2 = 0 := by omega
        simp [this]
      have hdiv : (2 * liftFilterMaskMap p xs m) / 2 = liftFilterMaskMap p xs m := by omega
      refine ⟨by omega, by omega, ?_⟩
      simp only [comb]
      rw [if_neg hmod0, hdiv, hcomb]
    · rw [filter_cons_pos p x xs hpx] at hm ⊢
      simp only [List.length_cons, pow2_succ, List.map_cons] at hm ⊢
      by_cases hmz : m / 2 = 0
      · have hm1 : m = 1 := by omega
        subst hm1
        have hlift0 : liftFilterMaskMap p xs 0 = 0 := by
          clear ih hm hp hmz
          induction xs with
          | nil => rfl
          | cons a tl iht =>
            simp only [liftFilterMaskMap]
            cases p a <;> simp [iht]
        simp only [Nat.one_div, hlift0, Nat.mul_zero, Nat.add_zero]
        refine ⟨by have := pow2_pos xs.length; omega, by omega, ?_⟩
        simp [comb, comb_zero, M.add_zero]
      · obtain ⟨hlt, hpos, hcomb⟩ := ih (m / 2) (by omega) (by omega)
        let r := liftFilterMaskMap p xs (m / 2)
        have hmod : ((m % 2 + 2 * r) % 2 == 1) = (m % 2 == 1) := by
          have : (m % 2 + 2 * r) % 2 = m % 2 := by omega
          rw [this]
        have hdiv : (m % 2 + 2 * r) / 2 = r := by omega
        dsimp only []
        refine ⟨by dsimp [r] at hlt; omega, by dsimp [r] at hpos; omega, ?_⟩
        simp only [comb]
        dsimp [r] at hmod hdiv hcomb
        rw [hmod, hdiv, hcomb]

theorem linIndepMod_filter_map {α V : Type} (M : XorMod V) (W : List V)
    (f : α → V) (p : α → Bool) {xs : List α}
    (hli : LinIndepMod M W (xs.map f)) :
    LinIndepMod M W ((xs.filter p).map f) := by
  intro m hm hp hsp
  rw [List.length_map] at hm
  obtain ⟨hlt, hpos, hcomb⟩ := liftFilterMaskMap_props M f p xs m hm hp
  rw [← hcomb] at hsp
  exact hli _ (by rwa [List.length_map]) hpos hsp

/-! ### Part 2: Clean-Panel Contraction Theorem (`pcl = 1 → +8`, `pcl ≥ 2 → +16`) -/

def cOutRowBlocks (rows : List (Fin 4)) : List QuadForm :=
  let f0 : Fin 4 := ⟨0, by omega⟩
  let f1 : Fin 4 := ⟨1, by omega⟩
  let f2 : Fin 4 := ⟨2, by omega⟩
  let f3 : Fin 4 := ⟨3, by omega⟩
  ((rows.map (fun i => cOut i f0)) ++ (rows.map (fun i => cOut i f1))) ++
  ((rows.map (fun i => cOut i f2)) ++ (rows.map (fun i => cOut i f3)))

def cOutColBlocks (cols : List (Fin 4)) : List QuadForm :=
  let f0 : Fin 4 := ⟨0, by omega⟩
  let f1 : Fin 4 := ⟨1, by omega⟩
  let f2 : Fin 4 := ⟨2, by omega⟩
  let f3 : Fin 4 := ⟨3, by omega⟩
  ((cols.map (fun j => cOut f0 j)) ++ (cols.map (fun j => cOut f1 j))) ++
  ((cols.map (fun j => cOut f2 j)) ++ (cols.map (fun j => cOut f3 j)))

theorem cOutRowBlocks_props (k0 k1 : Fin 4) (W : List QuadForm) (basisKsub : List LinVec)
    (rows : List (Fin 4))
    (hW : ∀ qw ∈ W, ∀ r : Fin 32, InSpan linXorMod basisKsub (iota (projQuad k0 k1 qw) r))
    (hrows_li : LinIndepMod linXorMod basisKsub (rows.map (fun i => unitVec (aVar i k0)))) :
    (cOutRowBlocks rows).length = 4 * rows.length ∧
    (∀ q ∈ cOutRowBlocks rows, q ∈ cOutList) ∧
    LinIndepMod quadXorMod W (cOutRowBlocks rows) := by
  refine ⟨by simp [cOutRowBlocks]; omega, ?_, ?_⟩
  · intro q hq
    unfold cOutRowBlocks at hq
    rcases List.mem_append.mp hq with h01 | h23
    · rcases List.mem_append.mp h01 with h0 | h1
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h0; exact cOut_mem_cOutList i _
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1; exact cOut_mem_cOutList i _
    · rcases List.mem_append.mp h23 with h2 | h3
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h2; exact cOut_mem_cOutList i _
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h3; exact cOut_mem_cOutList i _
  · intro m hm hp hsp
    have hW_span : ∀ r : Fin 32, InSpan linXorMod basisKsub (iota (projQuad k0 k1 (comb quadXorMod (cOutRowBlocks rows) m)) r) := by
      intro r
      obtain ⟨wm, _, rfl⟩ := hsp
      have hlin : iota (projQuad k0 k1 (comb quadXorMod W wm)) r =
          comb linXorMod (W.map (fun qw => iota (projQuad k0 k1 qw) r)) wm :=
        comb_linear_map quadXorMod linXorMod (fun q => iota (projQuad k0 k1 q) r)
          (by rw [projQuad_zero]; rfl)
          (fun x y => by rw [projQuad_add]; rfl) W wm
      rw [hlin]
      exact inSpan_comb_any linXorMod basisKsub _ (fun v hv => by
        obtain ⟨qw, hqw, rfl⟩ := List.mem_map.mp hv
        exact hW qw hqw r) wm
    let n := rows.length
    let P := pow2 n
    have hP_pos : 0 < P := pow2_pos n
    let f0 : Fin 4 := ⟨0, by omega⟩
    let f1 : Fin 4 := ⟨1, by omega⟩
    let f2 : Fin 4 := ⟨2, by omega⟩
    let f3 : Fin 4 := ⟨3, by omega⟩
    let B0 := rows.map (fun i => cOut i f0)
    let B1 := rows.map (fun i => cOut i f1)
    let B2 := rows.map (fun i => cOut i f2)
    let B3 := rows.map (fun i => cOut i f3)
    have hl0 : B0.length = n := List.length_map
    have hl1 : B1.length = n := List.length_map
    have hl2 : B2.length = n := List.length_map
    have hl3 : B3.length = n := List.length_map
    have hl01 : (B0 ++ B1).length = n + n := by simp [hl0, hl1]
    have hclen : (cOutRowBlocks rows).length = (n + n) + (n + n) := by simp [cOutRowBlocks]; omega
    rw [hclen, pow2_add, pow2_add] at hm
    let m01 := m % (P * P)
    let m23 := m / (P * P)
    have hm01_lt : m01 < P * P := Nat.mod_lt m (by rw [← pow2_add]; exact pow2_pos _)
    have hm23_lt : m23 < P * P := div_lt_of_lt_mul (by rw [← pow2_add]; exact pow2_pos _) hm
    let y0 := m01 % P; let y1 := m01 / P
    let y2 := m23 % P; let y3 := m23 / P
    have hy0 : y0 < P := Nat.mod_lt m01 hP_pos
    have hy1 : y1 < P := div_lt_of_lt_mul hP_pos hm01_lt
    have hy2 : y2 < P := Nat.mod_lt m23 hP_pos
    have hy3 : y3 < P := div_lt_of_lt_mul hP_pos hm23_lt
    have hdecomp : comb quadXorMod (cOutRowBlocks rows) m =
        qAdd (qAdd (comb quadXorMod B0 y0) (comb quadXorMod B1 y1))
             (qAdd (comb quadXorMod B2 y2) (comb quadXorMod B3 y3)) := by
      change comb quadXorMod ((B0 ++ B1) ++ (B2 ++ B3)) m = _
      rw [comb_append quadXorMod (B0 ++ B1) (B2 ++ B3) m, hl01, pow2_add,
          comb_append quadXorMod B0 B1 m01, comb_append quadXorMod B2 B3 m23, hl0, hl2]
      rfl
    have hblock_eval : ∀ (jf jt : Fin 4) (ys : Nat),
        iota (projQuad k0 k1 (comb quadXorMod (rows.map (fun i => cOut i jf)) ys)) (bVar k0 jt) =
          if jf == jt then comb linXorMod (rows.map (fun i => unitVec (aVar i k0))) ys else vZero := by
      intro jf jt ys
      rw [comb_linear_map quadXorMod linXorMod (fun q => iota (projQuad k0 k1 q) (bVar k0 jt))
            (by rw [projQuad_zero]; rfl) (fun x y => by rw [projQuad_add]; rfl), List.map_map]
      by_cases hjj : (jf == jt) = true
      · rw [if_pos hjj]
        have hfn : (fun i => iota (projQuad k0 k1 (cOut i jf)) (bVar k0 jt)) =
                   (fun i => unitVec (aVar i k0)) := by
          funext i; rw [iota_projQuad_cOut_bVar, if_pos hjj]
        rw [hfn]
      · rw [if_neg hjj]
        apply funext; intro u
        apply eval_comb_false_of_all_false linXorMod _ (fun v => v u) rfl (fun _ _ => rfl)
        intro v hv
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
        dsimp only [Function.comp_apply]
        rw [iota_projQuad_cOut_bVar, if_neg hjj]; rfl
    have hnotall0 : y0 > 0 ∨ y1 > 0 ∨ y2 > 0 ∨ y3 > 0 := by
      by_cases h0 : y0 > 0; { exact Or.inl h0 }
      by_cases h1 : y1 > 0; { exact Or.inr (Or.inl h1) }
      by_cases h2 : y2 > 0; { exact Or.inr (Or.inr (Or.inl h2)) }
      by_cases h3 : y3 > 0; { exact Or.inr (Or.inr (Or.inr h3)) }
      have hz01 : m01 = 0 := by have := Nat.div_add_mod m01 P; change P * y1 + y0 = m01 at this; have : y1 = 0 := by omega; rw [this] at *; omega
      have hz23 : m23 = 0 := by have := Nat.div_add_mod m23 P; change P * y3 + y2 = m23 at this; have : y3 = 0 := by omega; rw [this] at *; omega
      have hzm := Nat.div_add_mod m (P * P)
      change (P * P) * m23 + m01 = m at hzm
      rw [hz23, hz01] at hzm; omega
    have hlen_a : (rows.map (fun i => unitVec (aVar i k0))).length = n := List.length_map
    rcases hnotall0 with hy0p | hy1p | hy2p | hy3p
    · have hw := hW_span (bVar k0 f0)
      rw [hdecomp] at hw
      change InSpan linXorMod basisKsub (vAdd (vAdd (iota (projQuad k0 k1 (comb quadXorMod B0 y0)) (bVar k0 f0))
                                                    (iota (projQuad k0 k1 (comb quadXorMod B1 y1)) (bVar k0 f0)))
                                              (vAdd (iota (projQuad k0 k1 (comb quadXorMod B2 y2)) (bVar k0 f0))
                                                    (iota (projQuad k0 k1 (comb quadXorMod B3 y3)) (bVar k0 f0)))) at hw
      rw [hblock_eval f0 f0 y0, hblock_eval f1 f0 y1, hblock_eval f2 f0 y2, hblock_eval f3 f0 y3] at hw
      simp only [show (f0 == f0) = true from rfl, show (f1 == f0) = false from rfl,
                 show (f2 == f0) = false from rfl, show (f3 == f0) = false from rfl,
                 if_true, if_false, linXorMod.add_zero] at hw
      exact hrows_li y0 (by rwa [hlen_a]) hy0p hw
    · have hw := hW_span (bVar k0 f1)
      rw [hdecomp] at hw
      change InSpan linXorMod basisKsub (vAdd (vAdd (iota (projQuad k0 k1 (comb quadXorMod B0 y0)) (bVar k0 f1))
                                                    (iota (projQuad k0 k1 (comb quadXorMod B1 y1)) (bVar k0 f1)))
                                              (vAdd (iota (projQuad k0 k1 (comb quadXorMod B2 y2)) (bVar k0 f1))
                                                    (iota (projQuad k0 k1 (comb quadXorMod B3 y3)) (bVar k0 f1)))) at hw
      rw [hblock_eval f0 f1 y0, hblock_eval f1 f1 y1, hblock_eval f2 f1 y2, hblock_eval f3 f1 y3] at hw
      simp only [show (f0 == f1) = false from rfl, show (f1 == f1) = true from rfl,
                 show (f2 == f1) = false from rfl, show (f3 == f1) = false from rfl,
                 if_true, if_false, linXorMod.zero_add, linXorMod.add_zero] at hw
      exact hrows_li y1 (by rwa [hlen_a]) hy1p hw
    · have hw := hW_span (bVar k0 f2)
      rw [hdecomp] at hw
      change InSpan linXorMod basisKsub (vAdd (vAdd (iota (projQuad k0 k1 (comb quadXorMod B0 y0)) (bVar k0 f2))
                                                    (iota (projQuad k0 k1 (comb quadXorMod B1 y1)) (bVar k0 f2)))
                                              (vAdd (iota (projQuad k0 k1 (comb quadXorMod B2 y2)) (bVar k0 f2))
                                                    (iota (projQuad k0 k1 (comb quadXorMod B3 y3)) (bVar k0 f2)))) at hw
      rw [hblock_eval f0 f2 y0, hblock_eval f1 f2 y1, hblock_eval f2 f2 y2, hblock_eval f3 f2 y3] at hw
      simp only [show (f0 == f2) = false from rfl, show (f1 == f2) = false from rfl,
                 show (f2 == f2) = true from rfl, show (f3 == f2) = false from rfl,
                 if_true, if_false, linXorMod.zero_add, linXorMod.add_zero] at hw
      exact hrows_li y2 (by rwa [hlen_a]) hy2p hw
    · have hw := hW_span (bVar k0 f3)
      rw [hdecomp] at hw
      change InSpan linXorMod basisKsub (vAdd (vAdd (iota (projQuad k0 k1 (comb quadXorMod B0 y0)) (bVar k0 f3))
                                                    (iota (projQuad k0 k1 (comb quadXorMod B1 y1)) (bVar k0 f3)))
                                              (vAdd (iota (projQuad k0 k1 (comb quadXorMod B2 y2)) (bVar k0 f3))
                                                    (iota (projQuad k0 k1 (comb quadXorMod B3 y3)) (bVar k0 f3)))) at hw
      rw [hblock_eval f0 f3 y0, hblock_eval f1 f3 y1, hblock_eval f2 f3 y2, hblock_eval f3 f3 y3] at hw
      simp only [show (f0 == f3) = false from rfl, show (f1 == f3) = false from rfl,
                 show (f2 == f3) = false from rfl, show (f3 == f3) = true from rfl,
                 if_true, if_false, linXorMod.zero_add] at hw
      exact hrows_li y3 (by rwa [hlen_a]) hy3p hw

theorem cOutColBlocks_props (k0 k1 : Fin 4) (W : List QuadForm) (basisKsub : List LinVec)
    (cols : List (Fin 4))
    (hW : ∀ qw ∈ W, ∀ r : Fin 32, InSpan linXorMod basisKsub (iota (projQuad k0 k1 qw) r))
    (hcols_li : LinIndepMod linXorMod basisKsub (cols.map (fun j => unitVec (bVar k0 j)))) :
    (cOutColBlocks cols).length = 4 * cols.length ∧
    (∀ q ∈ cOutColBlocks cols, q ∈ cOutList) ∧
    LinIndepMod quadXorMod W (cOutColBlocks cols) := by
  refine ⟨by simp [cOutColBlocks]; omega, ?_, ?_⟩
  · intro q hq
    unfold cOutColBlocks at hq
    rcases List.mem_append.mp hq with h01 | h23
    · rcases List.mem_append.mp h01 with h0 | h1
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h0; exact cOut_mem_cOutList _ j
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h1; exact cOut_mem_cOutList _ j
    · rcases List.mem_append.mp h23 with h2 | h3
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h2; exact cOut_mem_cOutList _ j
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h3; exact cOut_mem_cOutList _ j
  · intro m hm hp hsp
    have hW_span : ∀ r : Fin 32, InSpan linXorMod basisKsub (iota (projQuad k0 k1 (comb quadXorMod (cOutColBlocks cols) m)) r) := by
      intro r
      obtain ⟨wm, _, rfl⟩ := hsp
      have hlin : iota (projQuad k0 k1 (comb quadXorMod W wm)) r =
          comb linXorMod (W.map (fun qw => iota (projQuad k0 k1 qw) r)) wm :=
        comb_linear_map quadXorMod linXorMod (fun q => iota (projQuad k0 k1 q) r)
          (by rw [projQuad_zero]; rfl)
          (fun x y => by rw [projQuad_add]; rfl) W wm
      rw [hlin]
      exact inSpan_comb_any linXorMod basisKsub _ (fun v hv => by
        obtain ⟨qw, hqw, rfl⟩ := List.mem_map.mp hv
        exact hW qw hqw r) wm
    let n := cols.length
    let P := pow2 n
    have hP_pos : 0 < P := pow2_pos n
    let f0 : Fin 4 := ⟨0, by omega⟩
    let f1 : Fin 4 := ⟨1, by omega⟩
    let f2 : Fin 4 := ⟨2, by omega⟩
    let f3 : Fin 4 := ⟨3, by omega⟩
    let B0 := cols.map (fun j => cOut f0 j)
    let B1 := cols.map (fun j => cOut f1 j)
    let B2 := cols.map (fun j => cOut f2 j)
    let B3 := cols.map (fun j => cOut f3 j)
    have hl0 : B0.length = n := List.length_map
    have hl1 : B1.length = n := List.length_map
    have hl2 : B2.length = n := List.length_map
    have hl01 : (B0 ++ B1).length = n + n := by simp [hl0, hl1]
    have hclen : (cOutColBlocks cols).length = (n + n) + (n + n) := by simp [cOutColBlocks]; omega
    rw [hclen, pow2_add, pow2_add] at hm
    let m01 := m % (P * P)
    let m23 := m / (P * P)
    have hm01_lt : m01 < P * P := Nat.mod_lt m (by rw [← pow2_add]; exact pow2_pos _)
    have hm23_lt : m23 < P * P := div_lt_of_lt_mul (by rw [← pow2_add]; exact pow2_pos _) hm
    let y0 := m01 % P; let y1 := m01 / P
    let y2 := m23 % P; let y3 := m23 / P
    have hy0 : y0 < P := Nat.mod_lt m01 hP_pos
    have hy1 : y1 < P := div_lt_of_lt_mul hP_pos hm01_lt
    have hy2 : y2 < P := Nat.mod_lt m23 hP_pos
    have hy3 : y3 < P := div_lt_of_lt_mul hP_pos hm23_lt
    have hdecomp : comb quadXorMod (cOutColBlocks cols) m =
        qAdd (qAdd (comb quadXorMod B0 y0) (comb quadXorMod B1 y1))
             (qAdd (comb quadXorMod B2 y2) (comb quadXorMod B3 y3)) := by
      change comb quadXorMod ((B0 ++ B1) ++ (B2 ++ B3)) m = _
      rw [comb_append quadXorMod (B0 ++ B1) (B2 ++ B3) m, hl01, pow2_add,
          comb_append quadXorMod B0 B1 m01, comb_append quadXorMod B2 B3 m23, hl0, hl2]
      rfl
    have hblock_eval : ∀ (if_ it : Fin 4) (ys : Nat),
        iota (projQuad k0 k1 (comb quadXorMod (cols.map (fun j => cOut if_ j)) ys)) (aVar it k0) =
          if if_ == it then comb linXorMod (cols.map (fun j => unitVec (bVar k0 j))) ys else vZero := by
      intro if_ it ys
      rw [comb_linear_map quadXorMod linXorMod (fun q => iota (projQuad k0 k1 q) (aVar it k0))
            (by rw [projQuad_zero]; rfl) (fun x y => by rw [projQuad_add]; rfl), List.map_map]
      by_cases hii : (if_ == it) = true
      · rw [if_pos hii]
        have hfn : (fun j => iota (projQuad k0 k1 (cOut if_ j)) (aVar it k0)) =
                   (fun j => unitVec (bVar k0 j)) := by
          funext j; rw [iota_projQuad_cOut_aVar, if_pos hii]
        rw [hfn]
      · rw [if_neg hii]
        apply funext; intro u
        apply eval_comb_false_of_all_false linXorMod _ (fun v => v u) rfl (fun _ _ => rfl)
        intro v hv
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
        dsimp only [Function.comp_apply]
        rw [iota_projQuad_cOut_aVar, if_neg hii]; rfl
    have hnotall0 : y0 > 0 ∨ y1 > 0 ∨ y2 > 0 ∨ y3 > 0 := by
      by_cases h0 : y0 > 0; { exact Or.inl h0 }
      by_cases h1 : y1 > 0; { exact Or.inr (Or.inl h1) }
      by_cases h2 : y2 > 0; { exact Or.inr (Or.inr (Or.inl h2)) }
      by_cases h3 : y3 > 0; { exact Or.inr (Or.inr (Or.inr h3)) }
      have hz01 : m01 = 0 := by have := Nat.div_add_mod m01 P; change P * y1 + y0 = m01 at this; have : y1 = 0 := by omega; rw [this] at *; omega
      have hz23 : m23 = 0 := by have := Nat.div_add_mod m23 P; change P * y3 + y2 = m23 at this; have : y3 = 0 := by omega; rw [this] at *; omega
      have hzm := Nat.div_add_mod m (P * P)
      change (P * P) * m23 + m01 = m at hzm
      rw [hz23, hz01] at hzm; omega
    have hlen_b : (cols.map (fun j => unitVec (bVar k0 j))).length = n := List.length_map
    rcases hnotall0 with hy0p | hy1p | hy2p | hy3p
    · have hw := hW_span (aVar f0 k0)
      rw [hdecomp] at hw
      change InSpan linXorMod basisKsub (vAdd (vAdd (iota (projQuad k0 k1 (comb quadXorMod B0 y0)) (aVar f0 k0))
                                                    (iota (projQuad k0 k1 (comb quadXorMod B1 y1)) (aVar f0 k0)))
                                              (vAdd (iota (projQuad k0 k1 (comb quadXorMod B2 y2)) (aVar f0 k0))
                                                    (iota (projQuad k0 k1 (comb quadXorMod B3 y3)) (aVar f0 k0)))) at hw
      rw [hblock_eval f0 f0 y0, hblock_eval f1 f0 y1, hblock_eval f2 f0 y2, hblock_eval f3 f0 y3] at hw
      simp only [show (f0 == f0) = true from rfl, show (f1 == f0) = false from rfl,
                 show (f2 == f0) = false from rfl, show (f3 == f0) = false from rfl,
                 if_true, if_false, linXorMod.add_zero] at hw
      exact hcols_li y0 (by rwa [hlen_b]) hy0p hw
    · have hw := hW_span (aVar f1 k0)
      rw [hdecomp] at hw
      change InSpan linXorMod basisKsub (vAdd (vAdd (iota (projQuad k0 k1 (comb quadXorMod B0 y0)) (aVar f1 k0))
                                                    (iota (projQuad k0 k1 (comb quadXorMod B1 y1)) (aVar f1 k0)))
                                              (vAdd (iota (projQuad k0 k1 (comb quadXorMod B2 y2)) (aVar f1 k0))
                                                    (iota (projQuad k0 k1 (comb quadXorMod B3 y3)) (aVar f1 k0)))) at hw
      rw [hblock_eval f0 f1 y0, hblock_eval f1 f1 y1, hblock_eval f2 f1 y2, hblock_eval f3 f1 y3] at hw
      simp only [show (f0 == f1) = false from rfl, show (f1 == f1) = true from rfl,
                 show (f2 == f1) = false from rfl, show (f3 == f1) = false from rfl,
                 if_true, if_false, linXorMod.zero_add, linXorMod.add_zero] at hw
      exact hcols_li y1 (by rwa [hlen_b]) hy1p hw
    · have hw := hW_span (aVar f2 k0)
      rw [hdecomp] at hw
      change InSpan linXorMod basisKsub (vAdd (vAdd (iota (projQuad k0 k1 (comb quadXorMod B0 y0)) (aVar f2 k0))
                                                    (iota (projQuad k0 k1 (comb quadXorMod B1 y1)) (aVar f2 k0)))
                                              (vAdd (iota (projQuad k0 k1 (comb quadXorMod B2 y2)) (aVar f2 k0))
                                                    (iota (projQuad k0 k1 (comb quadXorMod B3 y3)) (aVar f2 k0)))) at hw
      rw [hblock_eval f0 f2 y0, hblock_eval f1 f2 y1, hblock_eval f2 f2 y2, hblock_eval f3 f2 y3] at hw
      simp only [show (f0 == f2) = false from rfl, show (f1 == f2) = false from rfl,
                 show (f2 == f2) = true from rfl, show (f3 == f2) = false from rfl,
                 if_true, if_false, linXorMod.zero_add, linXorMod.add_zero] at hw
      exact hcols_li y2 (by rwa [hlen_b]) hy2p hw
    · have hw := hW_span (aVar f3 k0)
      rw [hdecomp] at hw
      change InSpan linXorMod basisKsub (vAdd (vAdd (iota (projQuad k0 k1 (comb quadXorMod B0 y0)) (aVar f3 k0))
                                                    (iota (projQuad k0 k1 (comb quadXorMod B1 y1)) (aVar f3 k0)))
                                              (vAdd (iota (projQuad k0 k1 (comb quadXorMod B2 y2)) (aVar f3 k0))
                                                    (iota (projQuad k0 k1 (comb quadXorMod B3 y3)) (aVar f3 k0)))) at hw
      rw [hblock_eval f0 f3 y0, hblock_eval f1 f3 y1, hblock_eval f2 f3 y2, hblock_eval f3 f3 y3] at hw
      simp only [show (f0 == f3) = false from rfl, show (f1 == f3) = false from rfl,
                 show (f2 == f3) = false from rfl, show (f3 == f3) = true from rfl,
                 if_true, if_false, linXorMod.zero_add] at hw
      exact hcols_li y3 (by rwa [hlen_b]) hy3p hw

noncomputable def extendUnitIndep (gs : List LinVec) : List (Fin 32) → List (Fin 32)
  | [] => []
  | u :: us =>
    if decide (InSpan linXorMod gs (unitVec u)) then extendUnitIndep gs us
    else u :: extendUnitIndep (unitVec u :: gs) us

theorem extendUnitIndep_map_eq (gs : List LinVec) (us : List (Fin 32)) :
    (extendUnitIndep gs us).map unitVec = extendIndep linXorMod gs (us.map unitVec) := by
  induction us generalizing gs with
  | nil => rfl
  | cons u us ih =>
    simp only [extendUnitIndep, List.map_cons, extendIndep]
    by_cases hc : (decide (InSpan linXorMod gs (unitVec u)) = true)
    · rw [if_pos hc, if_pos hc, ih gs]
    · rw [if_neg hc, if_neg hc, List.map_cons, ih (unitVec u :: gs)]

theorem extendUnitIndep_sub (gs : List LinVec) (us : List (Fin 32)) :
    ∀ u ∈ extendUnitIndep gs us, u ∈ us := by
  induction us generalizing gs with
  | nil => intro _ h; cases h
  | cons u us ih =>
    intro x hx; simp only [extendUnitIndep] at hx
    by_cases hc : (decide (InSpan linXorMod gs (unitVec u)) = true)
    · rw [if_pos hc] at hx; exact List.Mem.tail _ (ih gs x hx)
    · rw [if_neg hc] at hx
      cases hx with
      | head => exact List.Mem.head _
      | tail _ htl => exact List.Mem.tail _ (ih _ x htl)

theorem clean_panel1_coset_exists (k0 : Fin 4) (W : List QuadForm) (basisKsub : List LinVec)
    (hW : ∀ qw ∈ W, ∀ r : Fin 32, InSpan linXorMod basisKsub (iota (projQuad k0 k0 qw) r)) :
    ∃ cs : List QuadForm,
      basisKsub.length + cs.length ≥ 8 ∧
      (∀ q ∈ cs, q ∈ cOutList) ∧
      LinIndepMod quadXorMod W cs := by
  let J := extendUnitIndep basisKsub (panelVars1 k0)
  have hJ_li : LinIndepMod linXorMod basisKsub (J.map unitVec) := by
    rw [extendUnitIndep_map_eq]
    exact extendIndep_linIndepMod linXorMod basisKsub _
  have h8_le : 8 ≤ J.length + basisKsub.length := by
    have hnd := noDup_panelVars1 k0
    have hli_u := linIndep_unitVecs hnd
    have hsp := extendIndep_span linXorMod basisKsub ((panelVars1 k0).map unitVec)
    rw [← extendUnitIndep_map_eq] at hsp
    have hle := linIndep_le_span_length linXorMod hli_u hsp
    have hpv_len : (panelVars1 k0).length = 8 := by simp [panelVars1, length_finList]
    simp only [List.length_map, List.length_append, hpv_len] at hle
    exact hle
  let pA : Fin 32 → Bool := fun u => decide (u.val < 16)
  let pB : Fin 32 → Bool := fun u => decide (16 ≤ u.val)
  let JA := J.filter pA
  let JB := J.filter pB
  have hJ_split : J.length = JA.length + JB.length :=
    filter_partition_length pA pB J (fun u _ => by
      dsimp [pA, pB]
      by_cases h16 : u.val < 16
      · rw [decide_eq_true h16, decide_eq_false (by omega)]; rfl
      · rw [decide_eq_false h16, decide_eq_true (by omega)]; rfl)
  by_cases hAB : JB.length ≤ JA.length
  · let rows : List (Fin 4) := JA.map (fun u => ⟨u.val / 4, by omega⟩)
    have hmap_eq : rows.map (fun i => unitVec (aVar i k0)) = JA.map unitVec := by
      rw [List.map_map]
      suffices ∀ xs : List (Fin 32), (∀ u ∈ xs, u ∈ JA) →
          xs.map (fun u => unitVec (aVar ⟨u.val / 4, by omega⟩ k0)) = xs.map unitVec from
        this JA (fun _ h => h)
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons u tl ih =>
        obtain ⟨huJ, hupA⟩ := mem_filter_imp pA (hxs u (List.Mem.head _))
        have hu16 : u.val < 16 := of_decide_eq_true hupA
        have hpan : panelOf u = k0 := panelOf_mem_panelVars1 (extendUnitIndep_sub _ _ u huJ)
        unfold panelOf at hpan; rw [dif_pos hu16] at hpan
        have hk_eq : u.val % 4 = k0.val := congrArg Fin.val hpan
        have hua : aVar ⟨u.val / 4, by omega⟩ k0 = u := Fin.ext (by dsimp [aVar]; omega)
        simp only [List.map_cons, hua, ih (fun y hy => hxs y (List.Mem.tail _ hy))]
    have hrows_li : LinIndepMod linXorMod basisKsub (rows.map (fun i => unitVec (aVar i k0))) := by
      rw [hmap_eq]; exact linIndepMod_filter_map linXorMod basisKsub unitVec pA hJ_li
    obtain ⟨hlen_c, hmem_c, hli_c⟩ := cOutRowBlocks_props k0 k0 W basisKsub rows hW hrows_li
    have hr_len : rows.length = JA.length := List.length_map
    exact ⟨cOutRowBlocks rows, by omega, hmem_c, hli_c⟩
  · let cols : List (Fin 4) := JB.map (fun u => ⟨(u.val - 16) % 4, by omega⟩)
    have hmap_eq : cols.map (fun j => unitVec (bVar k0 j)) = JB.map unitVec := by
      rw [List.map_map]
      suffices ∀ xs : List (Fin 32), (∀ u ∈ xs, u ∈ JB) →
          xs.map (fun u => unitVec (bVar k0 ⟨(u.val - 16) % 4, by omega⟩)) = xs.map unitVec from
        this JB (fun _ h => h)
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons u tl ih =>
        obtain ⟨huJ, hupB⟩ := mem_filter_imp pB (hxs u (List.Mem.head _))
        have hu16 : 16 ≤ u.val := of_decide_eq_true hupB
        have hpan : panelOf u = k0 := panelOf_mem_panelVars1 (extendUnitIndep_sub _ _ u huJ)
        unfold panelOf at hpan; rw [dif_neg (by omega)] at hpan
        have hk_eq : (u.val - 16) / 4 = k0.val := congrArg Fin.val hpan
        have hub : bVar k0 ⟨(u.val - 16) % 4, by omega⟩ = u := Fin.ext (by dsimp [bVar]; omega)
        simp only [List.map_cons, hub, ih (fun y hy => hxs y (List.Mem.tail _ hy))]
    have hcols_li : LinIndepMod linXorMod basisKsub (cols.map (fun j => unitVec (bVar k0 j))) := by
      rw [hmap_eq]; exact linIndepMod_filter_map linXorMod basisKsub unitVec pB hJ_li
    obtain ⟨hlen_c, hmem_c, hli_c⟩ := cOutColBlocks_props k0 k0 W basisKsub cols hW hcols_li
    have hc_len : cols.length = JB.length := List.length_map
    exact ⟨cOutColBlocks cols, by omega, hmem_c, hli_c⟩

theorem clean_panel2_coset_exists (k0 k1 : Fin 4) (hkne : k0 ≠ k1)
    (W : List QuadForm) (basisKsub : List LinVec)
    (hW : ∀ qw ∈ W, ∀ r : Fin 32, InSpan linXorMod basisKsub (iota (projQuad k0 k1 qw) r)) :
    ∃ cs : List QuadForm,
      basisKsub.length + cs.length ≥ 16 ∧
      (∀ q ∈ cs, q ∈ cOutList) ∧
      LinIndepMod quadXorMod W cs := by
  let pv2 := panelVars1 k0 ++ panelVars1 k1
  have hnd_pv2 : NoDup pv2 := by
    suffices ∀ xs ys : List (Fin 32), NoDup xs → NoDup ys → (∀ x ∈ xs, x ∉ ys) → NoDup (xs ++ ys) from
      this (panelVars1 k0) (panelVars1 k1) (noDup_panelVars1 k0) (noDup_panelVars1 k1) (fun x hx0 hx1 =>
        hkne ((panelOf_mem_panelVars1 hx0).symm.trans (panelOf_mem_panelVars1 hx1)))
    intro xs ys hnx hny hdisj
    induction xs with
    | nil => exact hny
    | cons x tl ih =>
      rcases hnx with ⟨hxnot, htl⟩
      refine ⟨?_, ih htl (fun z hz => hdisj z (List.Mem.tail _ hz))⟩
      intro hm
      rcases List.mem_append.mp hm with h1 | h2
      · exact hxnot h1
      · exact hdisj x (List.Mem.head _) h2
  let J := extendUnitIndep basisKsub pv2
  have hJ_li : LinIndepMod linXorMod basisKsub (J.map unitVec) := by
    rw [extendUnitIndep_map_eq]
    exact extendIndep_linIndepMod linXorMod basisKsub _
  have h16_le : 16 ≤ J.length + basisKsub.length := by
    have hli_u := linIndep_unitVecs hnd_pv2
    have hsp := extendIndep_span linXorMod basisKsub (pv2.map unitVec)
    rw [← extendUnitIndep_map_eq] at hsp
    have hle := linIndep_le_span_length linXorMod hli_u hsp
    have hpv2_len : pv2.length = 16 := by simp [pv2, panelVars1, length_finList]
    simp only [List.length_map, List.length_append, hpv2_len] at hle
    exact hle
  have hJ_pan : ∀ u ∈ J, panelOf u = k0 ∨ panelOf u = k1 := by
    intro u hu
    rcases List.mem_append.mp (extendUnitIndep_sub _ _ u hu) with h0 | h1
    · exact Or.inl (panelOf_mem_panelVars1 h0)
    · exact Or.inr (panelOf_mem_panelVars1 h1)
  let p0 : Fin 32 → Bool := fun u => decide (panelOf u = k0)
  let p1 : Fin 32 → Bool := fun u => decide (panelOf u = k1)
  let J0 := J.filter p0
  let J1 := J.filter p1
  have hJ_split01 : J.length = J0.length + J1.length :=
    filter_partition_length p0 p1 J (fun u hu => by
      dsimp [p0, p1]
      rcases hJ_pan u hu with h0 | h1
      · rw [decide_eq_true h0, decide_eq_false (by rw [h0]; exact hkne)]; rfl
      · rw [decide_eq_false (by rw [h1]; exact Ne.symm hkne), decide_eq_true h1]; rfl)
  let pA : Fin 32 → Bool := fun u => decide (u.val < 16)
  let pB : Fin 32 → Bool := fun u => decide (16 ≤ u.val)
  let JA0 := J0.filter pA; let JB0 := J0.filter pB
  let JA1 := J1.filter pA; let JB1 := J1.filter pB
  have hsplit0 : J0.length = JA0.length + JB0.length :=
    filter_partition_length pA pB J0 (fun u _ => by
      dsimp [pA, pB]; by_cases h : u.val < 16
      · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
      · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl)
  have hsplit1 : J1.length = JA1.length + JB1.length :=
    filter_partition_length pA pB J1 (fun u _ => by
      dsimp [pA, pB]; by_cases h : u.val < 16
      · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
      · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl)
  have hW_symm : ∀ qw ∈ W, ∀ r : Fin 32, InSpan linXorMod basisKsub (iota (projQuad k1 k0 qw) r) := by
    intro qw hqw r; rw [projQuad_symm k1 k0 qw]; exact hW qw hqw r
  have hcaseA : ∀ (k k' : Fin 4) (Jk : List (Fin 32)),
      (∀ qw ∈ W, ∀ r : Fin 32, InSpan linXorMod basisKsub (iota (projQuad k k' qw) r)) →
      LinIndepMod linXorMod basisKsub (Jk.map unitVec) →
      (∀ u ∈ Jk, panelOf u = k) →
      ∃ cs : List QuadForm,
        cs.length = 4 * (Jk.filter pA).length ∧
        (∀ q ∈ cs, q ∈ cOutList) ∧
        LinIndepMod quadXorMod W cs := by
    intro k k' Jk hWk hJk_li hJk_pan
    let JAk := Jk.filter pA
    let rows : List (Fin 4) := JAk.map (fun u => ⟨u.val / 4, by omega⟩)
    have hmap_eq : rows.map (fun i => unitVec (aVar i k)) = JAk.map unitVec := by
      rw [List.map_map]
      suffices ∀ xs : List (Fin 32), (∀ u ∈ xs, u ∈ JAk) →
          xs.map (fun u => unitVec (aVar ⟨u.val / 4, by omega⟩ k)) = xs.map unitVec from
        this JAk (fun _ h => h)
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons u tl ih =>
        obtain ⟨huJk, hupA⟩ := mem_filter_imp pA (hxs u (List.Mem.head _))
        have hu16 : u.val < 16 := of_decide_eq_true hupA
        have hpan : panelOf u = k := hJk_pan u huJk
        unfold panelOf at hpan; rw [dif_pos hu16] at hpan
        have hk_eq : u.val % 4 = k.val := congrArg Fin.val hpan
        have hua : aVar ⟨u.val / 4, by omega⟩ k = u := Fin.ext (by dsimp [aVar]; omega)
        simp only [List.map_cons, hua, ih (fun y hy => hxs y (List.Mem.tail _ hy))]
    have hrows_li : LinIndepMod linXorMod basisKsub (rows.map (fun i => unitVec (aVar i k))) := by
      rw [hmap_eq]; exact linIndepMod_filter_map linXorMod basisKsub unitVec pA hJk_li
    obtain ⟨hlen_c, hmem_c, hli_c⟩ := cOutRowBlocks_props k k' W basisKsub rows hWk hrows_li
    rw [List.length_map] at hlen_c
    exact ⟨cOutRowBlocks rows, hlen_c, hmem_c, hli_c⟩
  have hcaseB : ∀ (k k' : Fin 4) (Jk : List (Fin 32)),
      (∀ qw ∈ W, ∀ r : Fin 32, InSpan linXorMod basisKsub (iota (projQuad k k' qw) r)) →
      LinIndepMod linXorMod basisKsub (Jk.map unitVec) →
      (∀ u ∈ Jk, panelOf u = k) →
      ∃ cs : List QuadForm,
        cs.length = 4 * (Jk.filter pB).length ∧
        (∀ q ∈ cs, q ∈ cOutList) ∧
        LinIndepMod quadXorMod W cs := by
    intro k k' Jk hWk hJk_li hJk_pan
    let JBk := Jk.filter pB
    let cols : List (Fin 4) := JBk.map (fun u => ⟨(u.val - 16) % 4, by omega⟩)
    have hmap_eq : cols.map (fun j => unitVec (bVar k j)) = JBk.map unitVec := by
      rw [List.map_map]
      suffices ∀ xs : List (Fin 32), (∀ u ∈ xs, u ∈ JBk) →
          xs.map (fun u => unitVec (bVar k ⟨(u.val - 16) % 4, by omega⟩)) = xs.map unitVec from
        this JBk (fun _ h => h)
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons u tl ih =>
        obtain ⟨huJk, hupB⟩ := mem_filter_imp pB (hxs u (List.Mem.head _))
        have hu16 : 16 ≤ u.val := of_decide_eq_true hupB
        have hpan : panelOf u = k := hJk_pan u huJk
        unfold panelOf at hpan; rw [dif_neg (by omega)] at hpan
        have hk_eq : (u.val - 16) / 4 = k.val := congrArg Fin.val hpan
        have hub : bVar k ⟨(u.val - 16) % 4, by omega⟩ = u := Fin.ext (by dsimp [bVar]; omega)
        simp only [List.map_cons, hub, ih (fun y hy => hxs y (List.Mem.tail _ hy))]
    have hcols_li : LinIndepMod linXorMod basisKsub (cols.map (fun j => unitVec (bVar k j))) := by
      rw [hmap_eq]; exact linIndepMod_filter_map linXorMod basisKsub unitVec pB hJk_li
    obtain ⟨hlen_c, hmem_c, hli_c⟩ := cOutColBlocks_props k k' W basisKsub cols hWk hcols_li
    rw [List.length_map] at hlen_c
    exact ⟨cOutColBlocks cols, hlen_c, hmem_c, hli_c⟩
  have hJ0_li := linIndepMod_filter_map linXorMod basisKsub unitVec p0 hJ_li
  have hJ1_li := linIndepMod_filter_map linXorMod basisKsub unitVec p1 hJ_li
  have hJ0_pan : ∀ u ∈ J0, panelOf u = k0 := fun u hu => of_decide_eq_true (mem_filter_imp p0 hu).2
  have hJ1_pan : ∀ u ∈ J1, panelOf u = k1 := fun u hu => of_decide_eq_true (mem_filter_imp p1 hu).2
  by_cases hc0 : JA0.length ≥ JB0.length ∧ JA0.length ≥ JA1.length ∧ JA0.length ≥ JB1.length
  · obtain ⟨cs, hcl, hcm, hcli⟩ := hcaseA k0 k1 J0 hW hJ0_li hJ0_pan
    exact ⟨cs, by dsimp [JA0] at hc0 ⊢; omega, hcm, hcli⟩
  · by_cases hc1 : JB0.length ≥ JA0.length ∧ JB0.length ≥ JA1.length ∧ JB0.length ≥ JB1.length
    · obtain ⟨cs, hcl, hcm, hcli⟩ := hcaseB k0 k1 J0 hW hJ0_li hJ0_pan
      exact ⟨cs, by dsimp [JB0] at hc1 ⊢; omega, hcm, hcli⟩
    · by_cases hc2 : JA1.length ≥ JA0.length ∧ JA1.length ≥ JB0.length ∧ JA1.length ≥ JB1.length
      · obtain ⟨cs, hcl, hcm, hcli⟩ := hcaseA k1 k0 J1 hW_symm hJ1_li hJ1_pan
        exact ⟨cs, by dsimp [JA1] at hc2 ⊢; omega, hcm, hcli⟩
      · have hc3 : JB1.length ≥ JA0.length ∧ JB1.length ≥ JB0.length ∧ JB1.length ≥ JA1.length := by omega
        obtain ⟨cs, hcl, hcm, hcli⟩ := hcaseB k1 k0 J1 hW_symm hJ1_li hJ1_pan
        exact ⟨cs, by dsimp [JB1] at hc3 ⊢; omega, hcm, hcli⟩

/-! ### Part 3: Variable-Presence Invariant, Stopping Time `τ(m)`, and `readBeforeWrite` -/

def allSrcs : List Inst → List Nat
  | [] => []
  | i :: rest => instSrcs i ++ allSrcs rest

def allDsts : List Inst → List Nat
  | [] => []
  | i :: rest => instDst i :: allDsts rest

theorem allSrcs_append (xs ys : List Inst) :
    allSrcs (xs ++ ys) = allSrcs xs ++ allSrcs ys := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [allSrcs, ih, List.append_assoc]

def readBeforeWrite : List Inst → List Nat
  | [] => []
  | inst :: rest => instSrcs inst ++ (readBeforeWrite rest).filter (fun a => a != instDst inst)

theorem readBeforeWrite_sub_allSrcs (ops : List Inst) :
    ∀ a ∈ readBeforeWrite ops, a ∈ allSrcs ops := by
  induction ops with
  | nil => intro _ h; cases h
  | cons inst rest ih =>
    intro a ha
    simp only [readBeforeWrite, allSrcs] at ha ⊢
    rcases List.mem_append.mp ha with hs | hr
    · exact List.mem_append_left _ hs
    · exact List.mem_append_right _ (ih a (mem_filter_imp _ hr).1)

theorem runOps_append (ops1 ops2 : List Inst) :
    ∀ {mem finalMem : Mem} {c0 finalCost : Nat},
      runOps mem c0 (ops1 ++ ops2) = some (finalMem, finalCost) →
      ∃ memTau costTau,
        runOps mem c0 ops1 = some (memTau, costTau) ∧
        runOps memTau costTau ops2 = some (finalMem, finalCost) := by
  induction ops1 with
  | nil =>
    intro mem finalMem c0 finalCost hrun
    exact ⟨mem, c0, rfl, hrun⟩
  | cons inst rest1 ih =>
    intro mem finalMem c0 finalCost hrun
    simp only [List.cons_append, runOps] at hrun ⊢
    cases hs : stepInst mem c0 inst with
    | none => rw [hs] at hrun; cases hrun
    | some mc =>
      rcases mc with ⟨mem', c'⟩
      rw [hs] at hrun
      exact ih hrun

theorem runOps_preserves_validDeg (ops : List Inst) :
    ∀ {mem finalMem : Mem} {c0 finalCost : Nat},
      runOps mem c0 ops = some (finalMem, finalCost) →
      (∀ a v, memGet mem a = some v → ValidDeg v) →
      ∀ a v, memGet finalMem a = some v → ValidDeg v := by
  induction ops with
  | nil =>
    intro mem finalMem _ _ hrun hvd
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, _⟩
    exact hvd
  | cons inst rest ih =>
    intro mem finalMem c0 finalCost hrun hvd
    unfold runOps at hrun
    cases hs : stepInst mem c0 inst with
    | none => rw [hs] at hrun; cases hrun
    | some mc =>
      rcases mc with ⟨mem', c'⟩
      rw [hs] at hrun
      exact ih hrun (stepInst_preserves_validDeg hvd hs)

theorem runOps_not_in_allDsts (ops : List Inst) :
    ∀ {mem finalMem : Mem} {c0 finalCost a : Nat},
      runOps mem c0 ops = some (finalMem, finalCost) →
      a ∉ allDsts ops →
      memGet finalMem a = memGet mem a := by
  induction ops with
  | nil =>
    intro mem finalMem _ _ _ hrun _
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, _⟩; rfl
  | cons inst rest ih =>
    intro mem finalMem c0 finalCost a hrun hnot
    unfold runOps at hrun
    cases hs : stepInst mem c0 inst with
    | none => rw [hs] at hrun; cases hrun
    | some mc =>
      rcases mc with ⟨mem', c'⟩
      rw [hs] at hrun
      have had : a ≠ instDst inst := fun he => hnot (by subst he; exact List.Mem.head _)
      have hrest : a ∉ allDsts rest := fun hm => hnot (List.Mem.tail _ hm)
      rw [ih hrun hrest, stepInst_other_eq hs had]

def hasVarMod2 (u : Fin 32) (v : Poly) : Bool :=
  lOfPoly v u || (finList 32).any (fun x => qOfPoly v u x)

theorem hasVarMod2_false_iff (u : Fin 32) (v : Poly) :
    hasVarMod2 u v = false ↔ (lOfPoly v u = false ∧ ∀ x : Fin 32, qOfPoly v u x = false) := by
  unfold hasVarMod2
  constructor
  · intro hf
    have hl : lOfPoly v u = false := by cases hb : lOfPoly v u; rfl; rw [hb] at hf; cases hf
    rw [hl, Bool.false_or] at hf
    refine ⟨hl, fun x => ?_⟩
    cases hqx : qOfPoly v u x
    · rfl
    · have hany : (finList 32).any (fun z => qOfPoly v u z) = true :=
        List.any_eq_true.mpr ⟨x, mem_finList x, hqx⟩
      rw [hany] at hf; cases hf
  · rintro ⟨hl, hq⟩
    rw [hl, Bool.false_or]
    cases hany : (finList 32).any (fun z => qOfPoly v u z)
    · rfl
    · obtain ⟨x, _, hqx⟩ := List.any_eq_true.mp hany
      rw [hq x] at hqx; cases hqx

theorem stepInst_no_var_written {u : Fin 32} {mem mem' : Mem} {c0 c' : Nat} {inst : Inst}
    (hs : stepInst mem c0 inst = some (mem', c'))
    (hvd : ∀ a v, memGet mem a = some v → ValidDeg v)
    (hsrcs_no : ∀ s ∈ instSrcs inst, ∀ vs, memGet mem s = some vs → hasVarMod2 u vs = false) :
    ∀ vd, memGet mem' (instDst inst) = some vd → hasVarMod2 u vd = false := by
  cases inst with
  | copy d s =>
    obtain ⟨vs, hm, rfl⟩ := stepInst_copy_inv hs
    intro vd hmd; simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hmd; subst hmd
    exact hsrcs_no s (by simp [instSrcs]) vs hm
  | add d s1 s2 =>
    obtain ⟨v1, v2, hm1, hm2, rfl⟩ := stepInst_add_inv hs
    intro vd hmd; simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hmd; subst hmd
    obtain ⟨hl1, hq1⟩ := (hasVarMod2_false_iff u v1).mp (hsrcs_no s1 (by simp [instSrcs]) v1 hm1)
    obtain ⟨hl2, hq2⟩ := (hasVarMod2_false_iff u v2).mp (hsrcs_no s2 (by simp [instSrcs]) v2 hm2)
    apply (hasVarMod2_false_iff u _).mpr
    refine ⟨by rw [lOfPoly_polyAdd]; dsimp [vAdd]; rw [hl1, hl2]; rfl, fun x => ?_⟩
    rw [qOfPoly_polyAdd]; dsimp [qAdd]; rw [hq1 x, hq2 x]; rfl
  | sub d s1 s2 =>
    obtain ⟨v1, v2, hm1, hm2, rfl⟩ := stepInst_sub_inv hs
    intro vd hmd; simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hmd; subst hmd
    obtain ⟨hl1, hq1⟩ := (hasVarMod2_false_iff u v1).mp (hsrcs_no s1 (by simp [instSrcs]) v1 hm1)
    obtain ⟨hl2, hq2⟩ := (hasVarMod2_false_iff u v2).mp (hsrcs_no s2 (by simp [instSrcs]) v2 hm2)
    apply (hasVarMod2_false_iff u _).mpr
    refine ⟨by rw [lOfPoly_polySub]; dsimp [vAdd]; rw [hl1, hl2]; rfl, fun x => ?_⟩
    rw [qOfPoly_polySub]; dsimp [qAdd]; rw [hq1 x, hq2 x]; rfl
  | mul d s1 s2 =>
    obtain ⟨v1, v2, prod, hm1, hm2, hpm, rfl⟩ := stepInst_mul_inv hs
    obtain ⟨_, hlz, hqw, _⟩ := polyMulChecked_props (hvd s1 v1 hm1) (hvd s2 v2 hm2) hpm
    intro vd hmd; simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hmd; subst hmd
    obtain ⟨hl1, _⟩ := (hasVarMod2_false_iff u v1).mp (hsrcs_no s1 (by simp [instSrcs]) v1 hm1)
    obtain ⟨hl2, _⟩ := (hasVarMod2_false_iff u v2).mp (hsrcs_no s2 (by simp [instSrcs]) v2 hm2)
    apply (hasVarMod2_false_iff u _).mpr
    refine ⟨by rw [hlz]; rfl, fun x => ?_⟩
    rw [hqw]; dsimp [wedge]; rw [hl1, hl2]; simp [bxor]

theorem runOps_all_no_var (u : Fin 32) (ops : List Inst) :
    ∀ {mem finalMem : Mem} {c0 finalCost : Nat},
      runOps mem c0 ops = some (finalMem, finalCost) →
      (∀ a v, memGet mem a = some v → ValidDeg v) →
      (∀ a v, memGet mem a = some v → hasVarMod2 u v = false) →
      ∀ a v, memGet finalMem a = some v → hasVarMod2 u v = false := by
  induction ops with
  | nil =>
    intro mem finalMem _ _ hrun _ hall
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, _⟩; exact hall
  | cons inst rest ih =>
    intro mem finalMem c0 finalCost hrun hvd hall
    unfold runOps at hrun
    cases hs : stepInst mem c0 inst with
    | none => rw [hs] at hrun; cases hrun
    | some mc =>
      rcases mc with ⟨mem', c'⟩
      rw [hs] at hrun
      apply ih hrun (stepInst_preserves_validDeg hvd hs)
      intro a v hm'
      by_cases had : a = instDst inst
      · subst had
        exact stepInst_no_var_written hs hvd (fun s _ vs hms => hall s vs hms) v hm'
      · rw [stepInst_other_eq hs had] at hm'
        exact hall a v hm'

theorem runOps_not_in_rbw (u : Fin 32) (a_u : Nat) (ops : List Inst) :
    ∀ {mem finalMem : Mem} {c0 finalCost : Nat},
      runOps mem c0 ops = some (finalMem, finalCost) →
      (∀ a v, memGet mem a = some v → ValidDeg v) →
      (∀ b, b ≠ a_u → ∀ v, memGet mem b = some v → hasVarMod2 u v = false) →
      a_u ∉ readBeforeWrite ops →
      (∀ b, b ≠ a_u → ∀ v, memGet finalMem b = some v → hasVarMod2 u v = false) ∧
      (a_u ∈ allDsts ops → ∀ b v, memGet finalMem b = some v → hasVarMod2 u v = false) := by
  induction ops with
  | nil =>
    intro mem finalMem _ _ hrun _ hother _
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, _⟩
    exact ⟨hother, fun hd => by cases hd⟩
  | cons inst rest ih =>
    intro mem finalMem c0 finalCost hrun hvd hother hnrbw
    unfold runOps at hrun
    cases hs : stepInst mem c0 inst with
    | none => rw [hs] at hrun; cases hrun
    | some mc =>
      rcases mc with ⟨mem', c'⟩
      rw [hs] at hrun
      have hvd' := stepInst_preserves_validDeg hvd hs
      have hnsrc : a_u ∉ instSrcs inst := fun hm =>
        hnrbw (List.mem_append_left _ hm)
      have hdst_no : ∀ vd, memGet mem' (instDst inst) = some vd → hasVarMod2 u vd = false :=
        stepInst_no_var_written hs hvd (fun s hs_in vs hms =>
          hother s (fun he => hnsrc (by subst he; exact hs_in)) vs hms)
      by_cases had : a_u = instDst inst
      · subst had
        have hall' : ∀ b v, memGet mem' b = some v → hasVarMod2 u v = false := by
          intro b v hm'
          by_cases hbd : b = instDst inst
          · subst hbd; exact hdst_no v hm'
          · rw [stepInst_other_eq hs hbd] at hm'; exact hother b hbd v hm'
        have hfin := runOps_all_no_var u rest hrun hvd' hall'
        exact ⟨fun b _ v hm => hfin b v hm, fun _ b v hm => hfin b v hm⟩
      · have hnrbw_rest : a_u ∉ readBeforeWrite rest := by
          intro hm
          apply hnrbw
          apply List.mem_append_right
          exact mem_filter_of _ hm (by simp [had])
        have hother' : ∀ b, b ≠ a_u → ∀ v, memGet mem' b = some v → hasVarMod2 u v = false := by
          intro b hbne v hm'
          by_cases hbd : b = instDst inst
          · subst hbd; exact hdst_no v hm'
          · rw [stepInst_other_eq hs hbd] at hm'; exact hother b hbne v hm'
        obtain ⟨ih1, ih2⟩ := ih hrun hvd' hother' hnrbw_rest
        refine ⟨ih1, fun hd => ?_⟩
        cases hd with
        | head => exact False.elim (had rfl)
        | tail _ hrest => exact ih2 hrest

theorem memGet_zip_nthDef {ks : List Nat} {vs : List Poly} (hnd : NoDup ks)
    (hlen : ks.length = vs.length) :
    ∀ idx, idx < ks.length → memGet (List.zip ks vs) (nthDef 0 ks idx) = some (nthDef [] vs idx) := by
  induction ks generalizing vs with
  | nil => intro _ hi; simp at hi
  | cons k ks' ih =>
    cases vs with
    | nil => simp at hlen
    | cons w vs' =>
      rcases hnd with ⟨hknot, hnd'⟩
      intro idx hi
      simp only [List.length_cons] at hlen hi
      cases idx with
      | zero =>
        unfold memGet
        simp [beq_true_of_eq' rfl]
      | succ idx' =>
        simp only [nthDef_succ]
        have hmem_k : nthDef 0 ks' idx' ∈ ks' := nthDef_mem 0 ks' idx' (by omega)
        have hne : k ≠ nthDef 0 ks' idx' := fun he => hknot (by subst he; exact hmem_k)
        unfold memGet at ih ⊢
        simp only [List.zip_cons_cons, List.find?, beq_false_of_ne' hne]
        exact ih hnd' (by omega) idx' (by omega)

theorem initMem_u_props {ks : List Nat} (hlen : ks.length = 32) (hnd : NoDup ks) (u : Fin 32) :
    memGet (List.zip ks (symbolicInputs 4)) (nthDef 0 ks u.val) = some [([u.val], 1)] ∧
    (∀ b, b ≠ nthDef 0 ks u.val → ∀ v,
      memGet (List.zip ks (symbolicInputs 4)) b = some v → hasVarMod2 u v = false) := by
  have hsym_len : (symbolicInputs 4).length = 32 := rfl
  refine ⟨?_, ?_⟩
  · have hm := memGet_zip_nthDef hnd (by omega) u.val (by omega)
    rwa [symbolicInputs4_nth u] at hm
  · intro b hbne v hm
    obtain ⟨idx, hidx, hk_eq, hv_eq⟩ := memGet_zip_index (by omega) hm
    rw [hlen] at hidx
    have hne_idx : idx ≠ u.val := fun he => hbne (by rw [← hk_eq, he])
    have hl : lOfPoly v u = false := by
      rw [← hv_eq, lOfPoly_symbolicInputs4 hidx u]
      exact beq_false_of_ne' hne_idx
    have hqz : qOfPoly v = qZero := (initMem_validDeg_and_qZero ks b v hm).2
    exact (hasVarMod2_false_iff u v).mpr ⟨hl, fun x => by rw [hqz]; rfl⟩

theorem no_final_no_var {p : Program} {finalMem : Mem} {opsCost : Nat}
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (u : Fin 32) :
    ¬ (∀ b ∈ p.outputs, ∀ v, memGet finalMem b = some v → hasVarMod2 u v = false) := by
  intro hall
  obtain ⟨hlen_out, _, hnth_out⟩ := collectOutputs_props p.outputs hcol
  rw [expectedMatmulOutputs4_len] at hlen_out
  obtain ⟨i, j, x, hcout_t⟩ := u_appears_in_cOut u
  let idx := 4 * i.val + j.val
  have hidx : idx < p.outputs.length := by rw [hlen_out]; omega
  have hm := hnth_out idx hidx
  have hf := hall (nthDef 0 p.outputs idx) (nthDef_mem 0 p.outputs idx hidx) _ hm
  obtain ⟨_, hqf⟩ := (hasVarMod2_false_iff u _).mp hf
  have hqx := hqf x
  rw [qOfPoly_expected i j, hcout_t] at hqx
  cases hqx

noncomputable def unreadSet (inputs : List Nat) (ops1 : List Inst) : List (Fin 32) :=
  (finList 32).filter (fun u => decide (nthDef 0 inputs u.val ∉ allSrcs ops1))

theorem unreadSet_nil (inputs : List Nat) : (unreadSet inputs []).length = 32 := by
  unfold unreadSet
  suffices ∀ xs : List (Fin 32),
      xs.filter (fun u => decide (nthDef 0 inputs u.val ∉ allSrcs [])) = xs by
    rw [this (finList 32), length_finList]
  intro xs
  induction xs with
  | nil => rfl
  | cons u tl ih =>
    have ht : decide (nthDef 0 inputs u.val ∉ ([] : List Nat)) = true := decide_eq_true (fun h => by cases h)
    rw [allSrcs, filter_cons_pos _ u tl ht, ih]

theorem rbw_sub_allSrcs_not {a : Nat} {ops : List Inst} (h : a ∉ allSrcs ops) :
    a ∉ readBeforeWrite ops :=
  fun hm => h (readBeforeWrite_sub_allSrcs ops a hm)

theorem unreadSet_prefix_invariant {p : Program} {ops1 ops2 : List Inst}
    {memTau finalMem : Mem} {costTau opsCost : Nat}
    (hlen_in : p.inputs.length = 32) (hnd_in : NoDup p.inputs)
    (hrun1 : runOps (List.zip p.inputs (symbolicInputs 4)) 0 ops1 = some (memTau, costTau))
    (hrun2 : runOps memTau costTau ops2 = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost))
    {u : Fin 32} (hu : u ∈ unreadSet p.inputs ops1) :
    let a_u := nthDef 0 p.inputs u.val
    a_u ∉ allDsts ops1 ∧
    memGet memTau a_u = some [([u.val], 1)] ∧
    (∀ b, b ≠ a_u → ∀ v, memGet memTau b = some v → hasVarMod2 u v = false) ∧
    (a_u ∈ readBeforeWrite ops2 ∨ (a_u ∈ p.outputs ∧ a_u ∉ allDsts ops2)) := by
  let initMem := List.zip p.inputs (symbolicInputs 4)
  let a_u := nthDef 0 p.inputs u.val
  have hnsrc1 : a_u ∉ allSrcs ops1 := of_decide_eq_true (mem_filter_imp _ hu).2
  obtain ⟨hm_init, hother_init⟩ := initMem_u_props hlen_in hnd_in u
  have hvd_init : ∀ a v, memGet initMem a = some v → ValidDeg v :=
    fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1
  obtain ⟨hother_tau, hdst_kill1⟩ :=
    runOps_not_in_rbw u a_u ops1 hrun1 hvd_init hother_init (rbw_sub_allSrcs_not hnsrc1)
  have hvd_tau := runOps_preserves_validDeg ops1 hrun1 hvd_init
  have hndst1 : a_u ∉ allDsts ops1 := by
    intro hd1
    have hall_tau := hdst_kill1 hd1
    have hall_fin := runOps_all_no_var u ops2 hrun2 hvd_tau hall_tau
    exact no_final_no_var hcol u (fun b _ v hm => hall_fin b v hm)
  have hm_tau : memGet memTau a_u = some [([u.val], 1)] := by
    rw [runOps_not_in_allDsts ops1 hrun1 hndst1]; exact hm_init
  refine ⟨hndst1, hm_tau, hother_tau, ?_⟩
  by_cases hlive : a_u ∈ readBeforeWrite ops2 ∨ (a_u ∈ p.outputs ∧ a_u ∉ allDsts ops2)
  · exact hlive
  · exfalso
    have hnrbw2 : a_u ∉ readBeforeWrite ops2 := fun h => hlive (Or.inl h)
    obtain ⟨hother_fin, hdst_kill2⟩ :=
      runOps_not_in_rbw u a_u ops2 hrun2 hvd_tau hother_tau hnrbw2
    by_cases hd2 : a_u ∈ allDsts ops2
    · have hall_fin := hdst_kill2 hd2
      exact no_final_no_var hcol u (fun b _ v hm => hall_fin b v hm)
    · have hnout : a_u ∉ p.outputs := fun hout => hlive (Or.inr ⟨hout, hd2⟩)
      exact no_final_no_var hcol u (fun b hb v hm =>
        hother_fin b (fun he => hnout (by subst he; exact hb)) v hm)

theorem unreadSet_full_empty {p : Program} {finalMem : Mem} {opsCost : Nat}
    (hlen_in : p.inputs.length = 32) (hnd_in : NoDup p.inputs)
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    (unreadSet p.inputs p.ops).length = 0 := by
  cases h : unreadSet p.inputs p.ops with
  | nil => rfl
  | cons u _ =>
    exfalso
    have hu : u ∈ unreadSet p.inputs p.ops := by rw [h]; exact List.Mem.head _
    have hrun2 : runOps finalMem opsCost [] = some (finalMem, opsCost) := rfl
    obtain ⟨_, hm_fin, _, hlive⟩ := unreadSet_prefix_invariant hlen_in hnd_in hrun hrun2 hcol hu
    rcases hlive with hrbw | ⟨hout, _⟩
    · cases hrbw
    · obtain ⟨hlen_out, _, hnth_out⟩ := collectOutputs_props p.outputs hcol
      rw [expectedMatmulOutputs4_len] at hlen_out
      obtain ⟨idx, hidx, heq_out⟩ := exists_nthDef_of_mem 0 p.outputs hout
      have hm_out := hnth_out idx hidx
      rw [heq_out, hm_fin] at hm_out
      injection hm_out with hpoly
      rw [hlen_out] at hidx
      let i : Fin 4 := ⟨idx / 4, by omega⟩
      let j : Fin 4 := ⟨idx % 4, by omega⟩
      have hidx_eq : idx = 4 * i.val + j.val := by dsimp [i, j]; omega
      have hq1 := qOfPoly_expected i j
      rw [← hidx_eq, ← hpoly, qOfPoly_singleton u] at hq1
      have hc := (cOut_aVar_bVar i ⟨0, by omega⟩ j).1
      rw [← hq1] at hc
      cases hc

theorem unreadSet_step_drop_le_2 {inputs : List Nat} (hlen_in : inputs.length = 32)
    (hnd_in : NoDup inputs) (ops1 : List Inst) (inst : Inst) :
    (unreadSet inputs ops1).length ≤ (unreadSet inputs (ops1 ++ [inst])).length + 2 := by
  let hitPred : Fin 32 → Bool := fun u =>
    decide (nthDef 0 inputs u.val ∉ allSrcs ops1 ∧ nthDef 0 inputs u.val ∈ instSrcs inst)
  let hitU := (finList 32).filter hitPred
  have hsub : ∀ u ∈ unreadSet inputs ops1, u ∈ unreadSet inputs (ops1 ++ [inst]) ++ hitU := by
    intro u hu
    have hns1 : nthDef 0 inputs u.val ∉ allSrcs ops1 := of_decide_eq_true (mem_filter_imp _ hu).2
    by_cases hsi : nthDef 0 inputs u.val ∈ instSrcs inst
    · exact List.mem_append_right _ (mem_filter_of hitPred (mem_finList u) (decide_eq_true ⟨hns1, hsi⟩))
    · apply List.mem_append_left
      apply mem_filter_of _ (mem_finList u)
      apply decide_eq_true
      rw [allSrcs_append, allSrcs, List.append_nil]
      intro hm
      rcases List.mem_append.mp hm with h1 | h2
      · exact hns1 h1
      · exact hsi h2
  have hle_app := noDup_sublist_le ⟨0, by omega⟩ (noDup_filter _ noDup_finList32) hsub
  rw [List.length_append] at hle_app
  have hhit_le_srcs : hitU.length ≤ (instSrcs inst).length := by
    have hnd_hit_addrs : NoDup (hitU.map (fun u => nthDef 0 inputs u.val)) := by
      have hnd_hit : NoDup hitU := noDup_filter _ noDup_finList32
      induction hitU with
      | nil => trivial
      | cons u tl ih =>
        rcases hnd_hit with ⟨hunot, htl⟩
        refine ⟨?_, ih htl⟩
        intro hm
        obtain ⟨w, hw, heq⟩ := List.mem_map.mp hm
        have huv := nthDef_inj_of_noDup 0 inputs hnd_in w.val u.val
          (by rw [hlen_in]; exact w.isLt) (by rw [hlen_in]; exact u.isLt) heq
        exact hunot (by rw [← Fin.ext huv]; exact hw)
    have hle := noDup_sublist_le 0 hnd_hit_addrs (ys := instSrcs inst) (fun a ha => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      exact (of_decide_eq_true (mem_filter_imp hitPred hu).2).2)
    rwa [List.length_map] at hle
  have hsrcs_le_2 : (instSrcs inst).length ≤ 2 := by cases inst <;> simp [instSrcs]
  omega

/-- Discrete Stopping-Time Theorem `τ(m)`: for any `1 ≤ m ≤ 30`, there exists a split
    `p.ops = ops1 ++ ops2` with `(unreadSet p.inputs ops1).length ∈ {m, m + 1}`. -/
theorem exists_stopping_cut {p : Program} {finalMem : Mem} {opsCost : Nat}
    (hlen_in : p.inputs.length = 32) (hnd_in : NoDup p.inputs)
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (m : Nat) (hm1 : 1 ≤ m) (hm30 : m ≤ 30) :
    ∃ ops1 ops2 : List Inst,
      p.ops = ops1 ++ ops2 ∧
      ((unreadSet p.inputs ops1).length = m ∨ (unreadSet p.inputs ops1).length = m + 1) := by
  have h0 := unreadSet_nil p.inputs
  have hfin := unreadSet_full_empty hlen_in hnd_in hrun hcol
  suffices ∀ (rem ops1 : List Inst),
      ops1 ++ rem = p.ops →
      m ≤ (unreadSet p.inputs ops1).length →
      ∃ p1 p2 : List Inst,
        p.ops = p1 ++ p2 ∧
        ((unreadSet p.inputs p1).length = m ∨ (unreadSet p.inputs p1).length = m + 1) by
    exact this p.ops [] rfl (by omega)
  intro rem
  induction rem with
  | nil =>
    intro ops1 heq hge
    rw [List.append_nil] at heq
    rw [heq, hfin] at hge
    omega
  | cons inst rest ih =>
    intro ops1 heq hge
    by_cases hle : (unreadSet p.inputs ops1).length ≤ m + 1
    · exact ⟨ops1, inst :: rest, heq.symm, by omega⟩
    · have hdrop := unreadSet_step_drop_le_2 hlen_in hnd_in ops1 inst
      have heq' : (ops1 ++ [inst]) ++ rest = p.ops := by
        simpa [List.append_assoc] using heq
      exact ih (ops1 ++ [inst]) heq' (by omega)

/-! ### Part 4: Prefix + Suffix + Dormant-Output Read Split & Coupled-Mask Rank-Nullity -/

theorem sumList_ops_eq_countGt_allSrcs (S : Nat) (ops : List Inst) :
    sumList (fun i => countGt S (instSrcs i)) ops = countGt S (allSrcs ops) := by
  induction ops with
  | nil => rfl
  | cons inst rest ih =>
    simp only [sumList_cons, allSrcs, ih]
    unfold countGt
    rw [sumList_append]

theorem countGt_mono_of_noDup_sub (S : Nat) {xs ys : List Nat}
    (hnd : NoDup xs) (hsub : ∀ a ∈ xs, a ∈ ys) :
    countGt S xs ≤ countGt S ys := by
  rw [← filter_gt_len_eq_countGt S xs, ← filter_gt_len_eq_countGt S ys]
  apply noDup_sublist_le 0 (noDup_filter _ hnd)
  intro a ha
  obtain ⟨hax, hgt⟩ := mem_filter_imp _ ha
  exact mem_filter_of _ (hsub a hax) hgt

def cleanVec (inU : Fin 32 → Bool) (v : LinVec) : LinVec :=
  fun x => !(inU x) && v x

theorem cleanVec_zero (inU : Fin 32 → Bool) : cleanVec inU vZero = vZero := by
  funext x; simp [cleanVec, vZero]

theorem cleanVec_add (inU : Fin 32 → Bool) (x y : LinVec) :
    cleanVec inU (vAdd x y) = vAdd (cleanVec inU x) (cleanVec inU y) := by
  funext z; unfold cleanVec vAdd; exact and_bxor_distrib_left _ _ _

theorem cleanVec_idem (inU : Fin 32 → Bool) (v : LinVec) :
    cleanVec inU (cleanVec inU v) = cleanVec inU v := by
  funext x; unfold cleanVec; cases inU x <;> cases v x <;> rfl

theorem inSpan_unitVecs_of_supp (us : List (Fin 32)) (hnd : NoDup us) :
    ∀ w : LinVec, (∀ x : Fin 32, w x = true → x ∈ us) → InSpan linXorMod (us.map unitVec) w := by
  induction us with
  | nil =>
    intro w hsupp
    have hz : w = vZero := by
      funext x; cases hwx : w x; rfl; cases hsupp x hwx
    rw [hz]; exact inSpan_zero linXorMod []
  | cons u0 us ih =>
    rcases hnd with ⟨hu0_not, hnd_tl⟩
    intro w hsupp
    by_cases hw0 : w u0 = true
    · let w' := vAdd w (unitVec u0)
      have hw'_supp : ∀ x : Fin 32, w' x = true → x ∈ us := by
        intro x hx
        dsimp [w', vAdd, unitVec] at hx
        by_cases hxu : x = u0
        · subst hxu; rw [hw0, beq_true_of_eq' rfl] at hx; cases hx
        · rw [beq_false_of_ne' hxu, bxor_false] at hx
          cases hsupp x hx with
          | head => exact False.elim (hxu rfl)
          | tail _ hm => exact hm
      have ih_w' := ih hnd_tl w' hw'_supp
      have hw_eq : w = vAdd (unitVec u0) w' := by
        funext x; dsimp [w', vAdd]
        rw [bxor_comm, bxor_assoc, bxor_self, bxor_false]
      rw [hw_eq, List.map_cons]
      exact inSpan_add linXorMod _
        (inSpan_mem linXorMod _ (List.Mem.head _))
        (inSpan_mono linXorMod _ (fun g hg => inSpan_mem linXorMod _ (List.Mem.tail _ hg)) ih_w')
    · have hw0f : w u0 = false := by cases hb : w u0; rfl; exact False.elim (hw0 hb)
      have hw_supp' : ∀ x : Fin 32, w x = true → x ∈ us := by
        intro x hx
        cases hsupp x hx with
        | head => rw [hw0f] at hx; cases hx
        | tail _ hm => exact hm
      rw [List.map_cons]
      exact inSpan_mono linXorMod _
        (fun g hg => inSpan_mem linXorMod _ (List.Mem.tail _ hg))
        (ih hnd_tl w hw_supp')

theorem inSpan_cleanVec_uVecs (inU : Fin 32 → Bool) (v : LinVec) :
    InSpan linXorMod (cleanVec inU v :: ((finList 32).filter inU).map unitVec) v := by
  let uPart : LinVec := fun x => inU x && v x
  have hv_eq : v = vAdd (cleanVec inU v) uPart := by
    funext x; unfold cleanVec; dsimp [uPart, vAdd]
    cases inU x <;> cases v x <;> rfl
  have hu_in : InSpan linXorMod (((finList 32).filter inU).map unitVec) uPart := by
    apply inSpan_unitVecs_of_supp _ (noDup_filter inU noDup_finList32)
    intro x hx
    dsimp [uPart] at hx
    simp only [Bool.and_eq_true] at hx
    exact mem_filter_of inU (mem_finList x) hx.1
  rw [hv_eq]
  exact inSpan_add linXorMod _
    (inSpan_mem linXorMod _ (List.Mem.head _))
    (inSpan_mono linXorMod _ (fun g hg => inSpan_mem linXorMod _ (List.Mem.tail _ hg)) hu_in)

noncomputable def collectSuffixMulVecs (inU : Fin 32 → Bool) : Mem → List Inst → List LinVec
  | _, [] => []
  | mem, inst :: rest =>
    match stepInst mem 0 inst with
    | none => []
    | some (mem', _) =>
      let tail := collectSuffixMulVecs inU mem' rest
      match inst with
      | .mul d s1 s2 =>
        match memGet mem s1, memGet mem s2, memGet mem' d with
        | some v1, some v2, some prod =>
          if decide (qOfPoly prod ≠ qZero) then
            cleanVec inU (lOfPoly v1) :: cleanVec inU (lOfPoly v2) :: tail
          else tail
        | _, _, _ => tail
      | _ => tail

noncomputable def collectSuffixMulQuads : Mem → List Inst → List QuadForm
  | _, [] => []
  | mem, inst :: rest =>
    match stepInst mem 0 inst with
    | none => []
    | some (mem', _) =>
      let tail := collectSuffixMulQuads mem' rest
      match inst with
      | .mul d s1 s2 =>
        match memGet mem s1, memGet mem s2, memGet mem' d with
        | some v1, some v2, some prod =>
          if decide (qOfPoly prod ≠ qZero) then
            wedge (lOfPoly v1) (lOfPoly v2) :: tail
          else tail
        | _, _, _ => tail
      | _ => tail

theorem suffix_coupled_mask_invariant (inU : Fin 32 → Bool) {r : Nat}
    (l_init : List LinVec) (q_init : List QuadForm)
    (hl_len : l_init.length = r) (hq_len : q_init.length = r)
    (ops : List Inst) :
    ∀ (mem finalMem : Mem) (c0 finalCost : Nat) (active outs : List Nat) (initW : List QuadForm),
      runOps mem c0 ops = some (finalMem, finalCost) →
      (∀ a v, memGet mem a = some v → ValidDeg v) →
      (∀ a ∈ readBeforeWrite ops, a ∈ active) →
      (∀ a ∈ outs, a ∉ allDsts ops → a ∈ active) →
      (∀ b ∈ active, ∀ v, memGet mem b = some v →
        ∃ m, m < pow2 r ∧
          cleanVec inU (lOfPoly v) = comb linXorMod l_init m ∧
          InSpan quadXorMod initW (qAdd (qOfPoly v) (comb quadXorMod q_init m))) →
      let K_ops := collectSuffixMulVecs inU mem ops
      let W_all := initW ++ collectSuffixMulQuads mem ops
      let U_vecs := ((finList 32).filter inU).map unitVec
      (∀ g ∈ K_ops, ∃ m, m < pow2 r ∧
        comb linXorMod l_init m = g ∧ InSpan quadXorMod W_all (comb quadXorMod q_init m)) ∧
      (∀ qw ∈ collectSuffixMulQuads mem ops, ∃ w1 w2, qw = wedge w1 w2 ∧
        InSpan linXorMod (K_ops ++ U_vecs) w1 ∧ InSpan linXorMod (K_ops ++ U_vecs) w2) ∧
      (∀ b ∈ outs, ∀ v, memGet finalMem b = some v →
        ∃ μ, μ < pow2 r ∧ InSpan quadXorMod W_all (qAdd (qOfPoly v) (comb quadXorMod q_init μ))) := by
  induction ops with
  | nil =>
    intro mem finalMem _ _ active outs initW hrun _ _ houts hact
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, _⟩
    simp only [collectSuffixMulVecs, collectSuffixMulQuads, List.append_nil]
    refine ⟨(fun _ h => by cases h), (fun _ h => by cases h), ?_⟩
    intro b hb v hm
    obtain ⟨μ, hμ_lt, _, hq_sp⟩ := hact b (houts b hb (fun h => by cases h)) v hm
    exact ⟨μ, hμ_lt, hq_sp⟩
  | cons inst rest ih =>
    intro mem finalMem c0 finalCost active outs initW hrun hvd hrbw houts hact
    unfold runOps at hrun
    cases hs : stepInst mem c0 inst with
    | none => rw [hs] at hrun; cases hrun
    | some mc =>
      rcases mc with ⟨mem', c'⟩
      rw [hs] at hrun
      obtain ⟨cz, hs0⟩ := stepInst_zero_of_some hs
      have hvd' := stepInst_preserves_validDeg hvd hs
      let active' := instDst inst :: active
      have hrbw' : ∀ a ∈ readBeforeWrite rest, a ∈ active' := by
        intro a ha
        by_cases had : a = instDst inst
        · subst had; exact List.Mem.head _
        · exact List.Mem.tail _ (hrbw a (List.mem_append_right _ (mem_filter_of _ ha (by simp [had]))))
      have houts' : ∀ a ∈ outs, a ∉ allDsts rest → a ∈ active' := by
        intro a ha hnd
        by_cases had : a = instDst inst
        · subst had; exact List.Mem.head _
        · exact List.Mem.tail _ (houts a ha (fun hd => by
            cases hd with
            | head => exact had rfl
            | tail _ htl => exact hnd htl))
      let stepK : List LinVec :=
        match inst with
        | .mul d s1 s2 =>
          match memGet mem s1, memGet mem s2, memGet mem' d with
          | some v1, some v2, some prod =>
            if decide (qOfPoly prod ≠ qZero) then [cleanVec inU (lOfPoly v1), cleanVec inU (lOfPoly v2)] else []
          | _, _, _ => []
        | _ => []
      let stepW : List QuadForm :=
        match inst with
        | .mul d s1 s2 =>
          match memGet mem s1, memGet mem s2, memGet mem' d with
          | some v1, some v2, some prod =>
            if decide (qOfPoly prod ≠ qZero) then [wedge (lOfPoly v1) (lOfPoly v2)] else []
          | _, _, _ => []
        | _ => []
      have hK_eq : collectSuffixMulVecs inU mem (inst :: rest) = stepK ++ collectSuffixMulVecs inU mem' rest := by
        simp only [collectSuffixMulVecs, hs0]
        cases inst with
        | copy _ _ | add _ _ _ | sub _ _ _ => rfl
        | mul d s1 s2 =>
          dsimp [stepK]
          cases memGet mem s1 with
          | none => simp
          | some v1 =>
            cases memGet mem s2 with
            | none => simp
            | some v2 =>
              cases memGet mem' d with
              | none => simp
              | some prod =>
                dsimp only []
                by_cases hc : (decide (qOfPoly prod ≠ qZero) = true)
                · rw [if_pos hc, if_pos hc]; rfl
                · rw [if_neg hc, if_neg hc]; rfl
      have hW_eq : collectSuffixMulQuads mem (inst :: rest) = stepW ++ collectSuffixMulQuads mem' rest := by
        simp only [collectSuffixMulQuads, hs0]
        cases inst with
        | copy _ _ | add _ _ _ | sub _ _ _ => rfl
        | mul d s1 s2 =>
          dsimp [stepW]
          cases memGet mem s1 with
          | none => simp
          | some v1 =>
            cases memGet mem s2 with
            | none => simp
            | some v2 =>
              cases memGet mem' d with
              | none => simp
              | some prod =>
                dsimp only []
                by_cases hc : (decide (qOfPoly prod ≠ qZero) = true)
                · rw [if_pos hc, if_pos hc]; rfl
                · rw [if_neg hc, if_neg hc]; rfl
      let initW' := initW ++ stepW
      have hmonoW : ∀ {q : QuadForm}, InSpan quadXorMod initW q → InSpan quadXorMod initW' q :=
        fun hq => inSpan_mono quadXorMod initW (fun g hg => inSpan_mem quadXorMod initW' (List.mem_append_left _ hg)) hq
      have hact' : ∀ b ∈ active', ∀ v, memGet mem' b = some v →
          ∃ m, m < pow2 r ∧
            cleanVec inU (lOfPoly v) = comb linXorMod l_init m ∧
            InSpan quadXorMod initW' (qAdd (qOfPoly v) (comb quadXorMod q_init m)) := by
        intro b hb v hm'
        by_cases hbd : b = instDst inst
        · subst hbd
          cases inst with
          | copy d s =>
            obtain ⟨vs, hms, hmem_eq⟩ := stepInst_copy_inv hs
            rw [hmem_eq, instDst, memGet_memSet_eq] at hm'; injection hm' with hveq; subst hveq
            have hs_act : s ∈ active := hrbw s (List.mem_append_left _ (by simp [instSrcs]))
            obtain ⟨ms, hlt, hcl, hqsp⟩ := hact s hs_act vs hms
            exact ⟨ms, hlt, hcl, hmonoW hqsp⟩
          | add d s1 s2 =>
            obtain ⟨v1, v2, hm1, hm2, hmem_eq⟩ := stepInst_add_inv hs
            rw [hmem_eq, instDst, memGet_memSet_eq] at hm'; injection hm' with hveq; subst hveq
            have hs1_act : s1 ∈ active := hrbw s1 (List.mem_append_left _ (by simp [instSrcs]))
            have hs2_act : s2 ∈ active := hrbw s2 (List.mem_append_left _ (by simp [instSrcs]))
            obtain ⟨m1, _, hcl1, hq1⟩ := hact s1 hs1_act v1 hm1
            obtain ⟨m2, _, hcl2, hq2⟩ := hact s2 hs2_act v2 hm2
            refine ⟨maskXor r m1 m2, maskXor_lt_pow2 r m1 m2, ?_, ?_⟩
            · rw [lOfPoly_polyAdd, cleanVec_add, hcl1, hcl2, ← hl_len, comb_maskXor, hl_len]; rfl
            · rw [qOfPoly_polyAdd, ← hq_len, comb_maskXor, hq_len]
              have hrearr : ∀ a b x y : QuadForm, qAdd (qAdd a b) (qAdd x y) = qAdd (qAdd a x) (qAdd b y) := by
                intro a b x y; funext i j; dsimp [qAdd]
                cases a i j <;> cases b i j <;> cases x i j <;> cases y i j <;> rfl
              change InSpan quadXorMod initW' (qAdd (qAdd (qOfPoly v1) (qOfPoly v2)) (qAdd _ _))
              rw [hrearr]
              exact inSpan_add quadXorMod initW' (hmonoW hq1) (hmonoW hq2)
          | sub d s1 s2 =>
            obtain ⟨v1, v2, hm1, hm2, hmem_eq⟩ := stepInst_sub_inv hs
            rw [hmem_eq, instDst, memGet_memSet_eq] at hm'; injection hm' with hveq; subst hveq
            have hs1_act : s1 ∈ active := hrbw s1 (List.mem_append_left _ (by simp [instSrcs]))
            have hs2_act : s2 ∈ active := hrbw s2 (List.mem_append_left _ (by simp [instSrcs]))
            obtain ⟨m1, _, hcl1, hq1⟩ := hact s1 hs1_act v1 hm1
            obtain ⟨m2, _, hcl2, hq2⟩ := hact s2 hs2_act v2 hm2
            refine ⟨maskXor r m1 m2, maskXor_lt_pow2 r m1 m2, ?_, ?_⟩
            · rw [lOfPoly_polySub, cleanVec_add, hcl1, hcl2, ← hl_len, comb_maskXor, hl_len]; rfl
            · rw [qOfPoly_polySub, ← hq_len, comb_maskXor, hq_len]
              have hrearr : ∀ a b x y : QuadForm, qAdd (qAdd a b) (qAdd x y) = qAdd (qAdd a x) (qAdd b y) := by
                intro a b x y; funext i j; dsimp [qAdd]
                cases a i j <;> cases b i j <;> cases x i j <;> cases y i j <;> rfl
              change InSpan quadXorMod initW' (qAdd (qAdd (qOfPoly v1) (qOfPoly v2)) (qAdd _ _))
              rw [hrearr]
              exact inSpan_add quadXorMod initW' (hmonoW hq1) (hmonoW hq2)
          | mul d s1 s2 =>
            obtain ⟨v1, v2, prod, hm1, hm2, hpm, hmem_eq⟩ := stepInst_mul_inv hs
            have hmd : memGet mem' d = some prod := by rw [hmem_eq]; exact memGet_memSet_eq _ _ _
            obtain ⟨_, hlz, hqw, _⟩ := polyMulChecked_props (hvd s1 v1 hm1) (hvd s2 v2 hm2) hpm
            rw [instDst] at hm'; rw [hmd] at hm'; injection hm' with hveq; subst hveq
            refine ⟨0, pow2_pos r, ?_, ?_⟩
            · rw [hlz, cleanVec_zero, comb_zero]; rfl
            · rw [comb_zero, quadXorMod.add_zero]
              by_cases hqz : qOfPoly prod = qZero
              · rw [hqz]; exact inSpan_zero quadXorMod initW'
              · have hc : (decide (qOfPoly prod ≠ qZero) = true) := decide_eq_true hqz
                have hsw : stepW = [wedge (lOfPoly v1) (lOfPoly v2)] := by
                  dsimp [stepW]; rw [hm1, hm2, hmd]; dsimp only []; rw [if_pos hc]
                rw [hqw]
                exact inSpan_mem quadXorMod initW' (by dsimp [initW']; rw [hsw]; exact List.mem_append_right _ (List.Mem.head _))
        · rw [stepInst_other_eq hs hbd] at hm'
          have hb_act : b ∈ active := by
            cases hb with
            | head => exact False.elim (hbd rfl)
            | tail _ htl => exact htl
          obtain ⟨mb, hlt, hcl, hqsp⟩ := hact b hb_act v hm'
          exact ⟨mb, hlt, hcl, hmonoW hqsp⟩
      obtain ⟨ihK, ihW, ihOut⟩ := ih mem' finalMem c' finalCost active' outs initW' hrun hvd' hrbw' houts' hact'
      have hWall_eq : initW' ++ collectSuffixMulQuads mem' rest = initW ++ collectSuffixMulQuads mem (inst :: rest) := by
        dsimp [initW']; rw [hW_eq, List.append_assoc]
      rw [hWall_eq] at ihK ihOut
      refine ⟨?_, ?_, ihOut⟩
      · intro g hg
        rw [hK_eq] at hg
        rcases List.mem_append.mp hg with hsk | hrk
        · cases inst with
          | copy _ _ | add _ _ _ | sub _ _ _ => cases hsk
          | mul d s1 s2 =>
            obtain ⟨v1, v2, prod, hm1, hm2, hpm, hmem_eq⟩ := stepInst_mul_inv hs
            have hmd : memGet mem' d = some prod := by rw [hmem_eq]; exact memGet_memSet_eq _ _ _
            dsimp [stepK] at hsk; rw [hm1, hm2, hmd] at hsk; dsimp only [] at hsk
            by_cases hc : (decide (qOfPoly prod ≠ qZero) = true)
            · rw [if_pos hc] at hsk
              have hqne : qOfPoly prod ≠ qZero := of_decide_eq_true hc
              obtain ⟨hq1z, hq2z⟩ := (polyMulChecked_props (hvd s1 v1 hm1) (hvd s2 v2 hm2) hpm).2.2.2 hqne
              have hs1_act : s1 ∈ active := hrbw s1 (List.mem_append_left _ (by simp [instSrcs]))
              have hs2_act : s2 ∈ active := hrbw s2 (List.mem_append_left _ (by simp [instSrcs]))
              have hsubW_init : ∀ {q : QuadForm}, InSpan quadXorMod initW q →
                  InSpan quadXorMod (initW ++ collectSuffixMulQuads mem (.mul d s1 s2 :: rest)) q :=
                fun hq => inSpan_mono quadXorMod initW (fun x hx => inSpan_mem quadXorMod _ (List.mem_append_left _ hx)) hq
              simp at hsk
              rcases hsk with rfl | rfl
              · obtain ⟨m1, hlt1, hcl1, hq1⟩ := hact s1 hs1_act v1 hm1
                rw [hq1z, quadXorMod.zero_add] at hq1
                exact ⟨m1, hlt1, hcl1.symm, hsubW_init hq1⟩
              · obtain ⟨m2, hlt2, hcl2, hq2⟩ := hact s2 hs2_act v2 hm2
                rw [hq2z, quadXorMod.zero_add] at hq2
                exact ⟨m2, hlt2, hcl2.symm, hsubW_init hq2⟩
            · rw [if_neg hc] at hsk; cases hsk
        · exact ihK g hrk
      · intro qw hqw
        rw [hW_eq] at hqw
        let U_vecs := ((finList 32).filter inU).map unitVec
        let K_all := collectSuffixMulVecs inU mem (inst :: rest)
        rcases List.mem_append.mp hqw with hsw | hrw
        · cases inst with
          | copy _ _ | add _ _ _ | sub _ _ _ => cases hsw
          | mul d s1 s2 =>
            obtain ⟨v1, v2, prod, hm1, hm2, _, hmem_eq⟩ := stepInst_mul_inv hs
            have hmd : memGet mem' d = some prod := by rw [hmem_eq]; exact memGet_memSet_eq _ _ _
            dsimp [stepW] at hsw; rw [hm1, hm2, hmd] at hsw; dsimp only [] at hsw
            by_cases hc : (decide (qOfPoly prod ≠ qZero) = true)
            · rw [if_pos hc] at hsw; simp at hsw; subst hsw
              have hsk_eq : stepK = [cleanVec inU (lOfPoly v1), cleanVec inU (lOfPoly v2)] := by
                dsimp [stepK]; rw [hm1, hm2, hmd]; dsimp only []; rw [if_pos hc]
              refine ⟨lOfPoly v1, lOfPoly v2, rfl, ?_, ?_⟩
              · exact inSpan_mono linXorMod _ (fun g hg => by
                  cases hg with
                  | head =>
                    apply inSpan_mem linXorMod (K_all ++ U_vecs)
                    apply List.mem_append_left
                    dsimp [K_all]; rw [hK_eq, hsk_eq]; exact List.Mem.head _
                  | tail _ htl =>
                    exact inSpan_mem linXorMod (K_all ++ U_vecs) (List.mem_append_right _ htl))
                  (inSpan_cleanVec_uVecs inU (lOfPoly v1))
              · exact inSpan_mono linXorMod _ (fun g hg => by
                  cases hg with
                  | head =>
                    apply inSpan_mem linXorMod (K_all ++ U_vecs)
                    apply List.mem_append_left
                    dsimp [K_all]; rw [hK_eq, hsk_eq]; exact List.Mem.tail _ (List.Mem.head _)
                  | tail _ htl =>
                    exact inSpan_mem linXorMod (K_all ++ U_vecs) (List.mem_append_right _ htl))
                  (inSpan_cleanVec_uVecs inU (lOfPoly v2))
            · rw [if_neg hc] at hsw; cases hsw
        · obtain ⟨w1, w2, rfl, hw1, hw2⟩ := ihW qw hrw
          have hsub_KU : ∀ g ∈ collectSuffixMulVecs inU mem' rest ++ U_vecs, g ∈ K_all ++ U_vecs := by
            intro g hg
            rcases List.mem_append.mp hg with hk | hu
            · apply List.mem_append_left; dsimp [K_all]; rw [hK_eq]; exact List.mem_append_right _ hk
            · exact List.mem_append_right _ hu
          exact ⟨w1, w2, rfl,
            inSpan_mono linXorMod _ (fun g hg => inSpan_mem linXorMod _ (hsub_KU g hg)) hw1,
            inSpan_mono linXorMod _ (fun g hg => inSpan_mem linXorMod _ (hsub_KU g hg)) hw2⟩

/-! ### Part 5: Forced Neighbors, Clean Panels, Dormant Outputs, and Cutwidth Lower Bound -/

def uAList (inU : Fin 32 → Bool) (k : Fin 4) : List (Fin 32) :=
  ((finList 4).map (fun i => aVar i k)).filter inU

def uBList (inU : Fin 32 → Bool) (k : Fin 4) : List (Fin 32) :=
  ((finList 4).map (fun j => bVar k j)).filter inU

def kfBList (inU : Fin 32 → Bool) (k : Fin 4) : List (Fin 32) :=
  if (uAList inU k).length > 0 then
    ((finList 4).map (fun j => bVar k j)).filter (fun x => !(inU x))
  else []

def kfAList (inU : Fin 32 → Bool) (k : Fin 4) : List (Fin 32) :=
  if (uBList inU k).length > 0 then
    ((finList 4).map (fun i => aVar i k)).filter (fun x => !(inU x))
  else []

def kfPanel (inU : Fin 32 → Bool) (k : Fin 4) : List (Fin 32) :=
  kfAList inU k ++ kfBList inU k

def kfVars (inU : Fin 32 → Bool) : List (Fin 32) :=
  kfPanel inU ⟨0, by omega⟩ ++ kfPanel inU ⟨1, by omega⟩ ++
  kfPanel inU ⟨2, by omega⟩ ++ kfPanel inU ⟨3, by omega⟩

def isCleanPanel (inU : Fin 32 → Bool) (k : Fin 4) : Bool :=
  decide ((uAList inU k).length = 0 ∧ (uBList inU k).length = 0)

def mfpqOf (pcl : Nat) : Nat :=
  if pcl ≥ 2 then 16 else if pcl = 1 then 8 else 0

def dirtyRow (inU : Fin 32 → Bool) (i : Fin 4) : Bool :=
  (finList 4).any (fun k => inU (aVar i k))

def dirtyCol (inU : Fin 32 → Bool) (j : Fin 4) : Bool :=
  (finList 4).any (fun k => inU (bVar k j))

theorem kfPanel_props (inU : Fin 32 → Bool) (k : Fin 4) :
    NoDup (kfPanel inU k) ∧
    (∀ v ∈ kfPanel inU k,
      v ∈ panelVars1 k ∧
      inU v = false ∧
      ((uAList inU k).length > 0 ∨ (uBList inU k).length > 0) ∧
      ∃ u0 : Fin 32, inU u0 = true ∧ ∃ i j : Fin 4, iota (cOut i j) u0 = unitVec v) := by
  have hsub_pv : ∀ v ∈ kfPanel inU k, v ∈ panelVars1 k := by
    intro v hv
    rcases List.mem_append.mp hv with ha | hb
    · unfold kfAList at ha
      split at ha
      · exact List.mem_append_left _ (mem_filter_imp _ ha).1
      · cases ha
    · unfold kfBList at hb
      split at hb
      · exact List.mem_append_right _ (mem_filter_imp _ hb).1
      · cases hb
  have hnd_kf : NoDup (kfPanel inU k) := by
    have hnd_a : NoDup (kfAList inU k) := by
      unfold kfAList
      split
      · apply noDup_filter
        have hnd4 := noDup_finList4
        induction finList 4 with
        | nil => trivial
        | cons i tl ih =>
          rcases hnd4 with ⟨hinot, htl⟩
          refine ⟨?_, ih htl⟩
          intro hm; obtain ⟨i', hi', heq⟩ := List.mem_map.mp hm
          have hval : 4 * i'.val + k.val = 4 * i.val + k.val := congrArg Fin.val heq
          exact hinot (by rw [← Fin.ext (show i'.val = i.val by omega)]; exact hi')
      · trivial
    have hnd_b : NoDup (kfBList inU k) := by
      unfold kfBList
      split
      · apply noDup_filter
        have hnd4 := noDup_finList4
        induction finList 4 with
        | nil => trivial
        | cons j tl ih =>
          rcases hnd4 with ⟨hjnot, htl⟩
          refine ⟨?_, ih htl⟩
          intro hm; obtain ⟨j', hj', heq⟩ := List.mem_map.mp hm
          have hval : 16 + 4 * k.val + j'.val = 16 + 4 * k.val + j.val := congrArg Fin.val heq
          exact hjnot (by rw [← Fin.ext (show j'.val = j.val by omega)]; exact hj')
      · trivial
    suffices ∀ xs ys : List (Fin 32), NoDup xs → NoDup ys → (∀ x ∈ xs, x ∉ ys) → NoDup (xs ++ ys) from
      this _ _ hnd_a hnd_b (fun x hxa hxb => by
        have hlt16 : x.val < 16 := by
          unfold kfAList at hxa
          split at hxa
          · obtain ⟨i, _, rfl⟩ := List.mem_map.mp (mem_filter_imp _ hxa).1; dsimp [aVar]; omega
          · cases hxa
        have hge16 : 16 ≤ x.val := by
          unfold kfBList at hxb
          split at hxb
          · obtain ⟨j, _, rfl⟩ := List.mem_map.mp (mem_filter_imp _ hxb).1; dsimp [bVar]; omega
          · cases hxb
        omega)
    intro xs ys hnx hny hdisj
    induction xs with
    | nil => exact hny
    | cons x tl ih =>
      rcases hnx with ⟨hxnot, htl⟩
      refine ⟨fun hm => by rcases List.mem_append.mp hm with h1 | h2; exact hxnot h1; exact hdisj x (List.Mem.head _) h2,
              ih htl (fun z hz => hdisj z (List.Mem.tail _ hz))⟩
  refine ⟨hnd_kf, ?_⟩
  intro v hv
  refine ⟨hsub_pv v hv, ?_⟩
  rcases List.mem_append.mp hv with ha | hb
  · unfold kfAList at ha
    by_cases hub : (uBList inU k).length > 0
    · rw [if_pos hub] at ha
      obtain ⟨hmap, hnotu⟩ := mem_filter_imp _ ha
      have huf : inU v = false := by cases hb : inU v; rfl; rw [hb] at hnotu; cases hnotu
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmap
      cases hub_ls : uBList inU k with
      | nil => rw [hub_ls] at hub; simp at hub
      | cons u0 _ =>
        have hu0_mem : u0 ∈ uBList inU k := by rw [hub_ls]; exact List.Mem.head _
        obtain ⟨hu0_map, hu0_t⟩ := mem_filter_imp inU hu0_mem
        obtain ⟨j0, _, rfl⟩ := List.mem_map.mp hu0_map
        exact ⟨huf, Or.inr hub, bVar k j0, hu0_t, i, j0, iota_cOut_bVar i k j0⟩
    · rw [if_neg hub] at ha; cases ha
  · unfold kfBList at hb
    by_cases hua : (uAList inU k).length > 0
    · rw [if_pos hua] at hb
      obtain ⟨hmap, hnotu⟩ := mem_filter_imp _ hb
      have huf : inU v = false := by cases hb' : inU v; rfl; rw [hb'] at hnotu; cases hnotu
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hmap
      cases hua_ls : uAList inU k with
      | nil => rw [hua_ls] at hua; simp at hua
      | cons u0 _ =>
        have hu0_mem : u0 ∈ uAList inU k := by rw [hua_ls]; exact List.Mem.head _
        obtain ⟨hu0_map, hu0_t⟩ := mem_filter_imp inU hu0_mem
        obtain ⟨i0, _, rfl⟩ := List.mem_map.mp hu0_map
        exact ⟨huf, Or.inl hua, aVar i0 k, hu0_t, i0, j, iota_cOut_aVar i0 k j⟩
    · rw [if_neg hua] at hb; cases hb

theorem kfVars_noDup_and_props (inU : Fin 32 → Bool) :
    NoDup (kfVars inU) ∧
    (∀ v ∈ kfVars inU,
      inU v = false ∧
      isCleanPanel inU (panelOf v) = false ∧
      ∃ u0 : Fin 32, inU u0 = true ∧ ∃ i j : Fin 4, iota (cOut i j) u0 = unitVec v) := by
  let f0 : Fin 4 := ⟨0, by omega⟩
  let f1 : Fin 4 := ⟨1, by omega⟩
  let f2 : Fin 4 := ⟨2, by omega⟩
  let f3 : Fin 4 := ⟨3, by omega⟩
  have happ_nd : ∀ {xs ys : List (Fin 32)}, NoDup xs → NoDup ys → (∀ x ∈ xs, x ∉ ys) → NoDup (xs ++ ys) := by
    intro xs ys hnx hny hdisj
    induction xs with
    | nil => exact hny
    | cons x tl ih =>
      rcases hnx with ⟨hxnot, htl⟩
      exact ⟨fun hm => by rcases List.mem_append.mp hm with h1 | h2; exact hxnot h1; exact hdisj x (List.Mem.head _) h2,
             ih htl (fun z hz => hdisj z (List.Mem.tail _ hz))⟩
  have hp_of : ∀ (k : Fin 4) (v : Fin 32), v ∈ kfPanel inU k → panelOf v = k :=
    fun k v hv => panelOf_mem_panelVars1 ((kfPanel_props inU k).2 v hv).1
  have hnd01 : NoDup (kfPanel inU f0 ++ kfPanel inU f1) :=
    happ_nd (kfPanel_props inU f0).1 (kfPanel_props inU f1).1 (fun x h0 h1 => by
      have := (hp_of f0 x h0).symm.trans (hp_of f1 x h1); cases this)
  have hnd012 : NoDup (kfPanel inU f0 ++ kfPanel inU f1 ++ kfPanel inU f2) :=
    happ_nd hnd01 (kfPanel_props inU f2).1 (fun x h01 h2 => by
      have hp2 := hp_of f2 x h2
      rcases List.mem_append.mp h01 with h0 | h1
      · have := (hp_of f0 x h0).symm.trans hp2; cases this
      · have := (hp_of f1 x h1).symm.trans hp2; cases this)
  have hnd_all : NoDup (kfVars inU) :=
    happ_nd hnd012 (kfPanel inU f3 |> fun _ => (kfPanel_props inU f3).1) (fun x h012 h3 => by
      have hp3 := hp_of f3 x h3
      rcases List.mem_append.mp h012 with h01 | h2
      · rcases List.mem_append.mp h01 with h0 | h1
        · have := (hp_of f0 x h0).symm.trans hp3; cases this
        · have := (hp_of f1 x h1).symm.trans hp3; cases this
      · have := (hp_of f2 x h2).symm.trans hp3; cases this)
  refine ⟨hnd_all, ?_⟩
  intro v hv
  have hk_case : ∃ k : Fin 4, v ∈ kfPanel inU k := by
    unfold kfVars at hv
    rcases List.mem_append.mp hv with h012 | h3
    · rcases List.mem_append.mp h012 with h01 | h2
      · rcases List.mem_append.mp h01 with h0 | h1
        · exact ⟨f0, h0⟩
        · exact ⟨f1, h1⟩
      · exact ⟨f2, h2⟩
    · exact ⟨f3, h3⟩
  obtain ⟨k, hvk⟩ := hk_case
  obtain ⟨hvpv, huf, hdirty, hex⟩ := (kfPanel_props inU k).2 v hvk
  have hpv_eq : panelOf v = k := panelOf_mem_panelVars1 hvpv
  have hnclean : isCleanPanel inU (panelOf v) = false := by
    rw [hpv_eq]; unfold isCleanPanel
    exact decide_eq_false (by rintro ⟨h1, h2⟩; rcases hdirty with ha | hb <;> omega)
  exact ⟨huf, hnclean, hex⟩

theorem basisK_ge_kf_add_sub (k0 k1 : Fin 4) (kf : List (Fin 32)) (basisK : List LinVec)
    (hnd_kf : NoDup kf)
    (hkf_span : ∀ v ∈ kf, InSpan linXorMod basisK (unitVec v))
    (hkf_zero : ∀ v ∈ kf, projVec k0 k1 (unitVec v) = vZero) :
    let basisKsub := extendIndep linXorMod [] (basisK.map (projVec k0 k1))
    kf.length + basisKsub.length ≤ basisK.length := by
  intro basisKsub
  have hsub_mem : ∀ w ∈ basisKsub, ∃ b ∈ basisK, projVec k0 k1 b = w := by
    intro w hw
    have hm := extendIndep_sub linXorMod [] (basisK.map (projVec k0 k1)) w hw
    exact List.mem_map.mp hm
  let liftOf : LinVec → LinVec := fun w =>
    if hw : w ∈ basisKsub then Classical.choose (hsub_mem w hw) else vZero
  let lifts := basisKsub.map liftOf
  have hlifts_len : lifts.length = basisKsub.length := List.length_map
  have hlifts_in_K : ∀ g ∈ lifts, InSpan linXorMod basisK g := by
    intro g hg
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg
    dsimp [liftOf]; rw [dif_pos hw]
    exact inSpan_mem linXorMod basisK (Classical.choose_spec (hsub_mem w hw)).1
  have hlifts_proj : lifts.map (projVec k0 k1) = basisKsub := by
    rw [List.map_map]
    suffices ∀ ws : List LinVec, (∀ w ∈ ws, w ∈ basisKsub) →
        ws.map (projVec k0 k1 ∘ liftOf) = ws from this basisKsub (fun _ h => h)
    intro ws hws
    induction ws with
    | nil => rfl
    | cons w tl ih =>
      have hw : w ∈ basisKsub := hws w (List.Mem.head _)
      have hpw : projVec k0 k1 (liftOf w) = w := by
        dsimp [liftOf]; rw [dif_pos hw]; exact (Classical.choose_spec (hsub_mem w hw)).2
      simp only [List.map_cons, Function.comp_apply, hpw, ih (fun y hy => hws y (List.Mem.tail _ hy))]
  let combList := (kf.map unitVec) ++ lifts
  have hcomb_in : ∀ g ∈ combList, InSpan linXorMod basisK g := by
    intro g hg
    rcases List.mem_append.mp hg with h1 | h2
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h1; exact hkf_span v hv
    · exact hlifts_in_K g h2
  have hcomb_li : LinIndep linXorMod combList := by
    have hli_kf : LinIndep linXorMod (kf.map unitVec) := linIndep_unitVecs hnd_kf
    have hli_sub : LinIndep linXorMod basisKsub := extendIndep_nil_linIndep linXorMod _
    intro m hm hp heq
    dsimp [combList] at hm heq
    rw [comb_append linXorMod (kf.map unitVec) lifts m] at heq
    let n1 := (kf.map unitVec).length
    let m1 := m % pow2 n1
    let m2 := m / pow2 n1
    rw [List.length_append, pow2_add] at hm
    have hm1_lt : m1 < pow2 n1 := Nat.mod_lt m (pow2_pos n1)
    have hm2_lt : m2 < pow2 lifts.length := div_lt_of_lt_mul (pow2_pos n1) hm
    have hproj_eq := congrArg (projVec k0 k1) heq
    rw [projVec_add, projVec_zero] at hproj_eq
    have hproj_kf0 : projVec k0 k1 (comb linXorMod (kf.map unitVec) m1) = vZero := by
      rw [comb_linear_map linXorMod linXorMod (projVec k0 k1) (projVec_zero k0 k1) (projVec_add k0 k1),
          List.map_map]
      funext u
      apply eval_comb_false_of_all_false linXorMod _ (fun v => v u) rfl (fun _ _ => rfl)
      intro v hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      dsimp only [Function.comp_apply]; rw [hkf_zero x hx]; rfl
    have hproj_lifts : projVec k0 k1 (comb linXorMod lifts m2) = comb linXorMod basisKsub m2 := by
      rw [comb_linear_map linXorMod linXorMod (projVec k0 k1) (projVec_zero k0 k1) (projVec_add k0 k1),
          hlifts_proj]
    change vAdd (projVec k0 k1 (comb linXorMod (kf.map unitVec) m1))
                (projVec k0 k1 (comb linXorMod lifts m2)) = vZero at hproj_eq
    rw [hproj_kf0, hproj_lifts, linXorMod.zero_add] at hproj_eq
    rw [hlifts_len] at hm2_lt
    have hm2_0 : m2 = 0 := by
      by_cases hm2p : m2 > 0
      · exact False.elim (hli_sub m2 hm2_lt hm2p hproj_eq)
      · omega
    have hm1_pos : m1 > 0 := by
      have hd := Nat.div_add_mod m (pow2 n1)
      change pow2 n1 * m2 + m1 = m at hd
      rw [hm2_0] at hd; omega
    change vAdd (comb linXorMod (kf.map unitVec) m1) (comb linXorMod lifts m2) = vZero at heq
    rw [hm2_0, comb_zero, linXorMod.add_zero] at heq
    exact hli_kf m1 hm1_lt hm1_pos heq
  have hle := linIndep_le_span_length linXorMod hcomb_li hcomb_in
  simp only [combList, List.length_append, List.length_map, hlifts_len] at hle
  exact hle

theorem cut_live_and_dormant_bounds {p : Program} {ops1 ops2 : List Inst}
    {memTau finalMem : Mem} {costTau opsCost : Nat}
    (hlen_in : p.inputs.length = 32) (hpos_in : ∀ a ∈ p.inputs, a ≥ 1) (hnd_in : NoDup p.inputs)
    (heq_ops : p.ops = ops1 ++ ops2)
    (hrun1 : runOps (List.zip p.inputs (symbolicInputs 4)) 0 ops1 = some (memTau, costTau))
    (hrun2 : runOps memTau costTau ops2 = some (finalMem, costTau + (opsCost - costTau) |> fun _ => opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    let inU : Fin 32 → Bool := fun u => decide (nthDef 0 p.inputs u.val ∉ allSrcs ops1)
    let u := ((finList 32).filter inU).length
    let pcl := ((finList 4).filter (isCleanPanel inU)).length
    let cr := ((finList 4).filter (fun i => !(dirtyRow inU i))).length
    let cc := ((finList 4).filter (fun j => !(dirtyCol inU j))).length
    ∀ S : Nat,
      opsReadsAbove S p + exitReadsAbove S p ≥
        ((32 - u) - S) +
        ((u + (kfVars inU).length + mfpqOf pcl) - S) +
        ((16 - S) - cr * cc) := by
  intro inU u pcl cr cc S
  obtain ⟨hlen_out, hpos_out, hnd_out⟩ := noDup_outputs_of_valid hcol
  obtain ⟨_, _, hnth_out⟩ := collectOutputs_props p.outputs hcol
  have hops2_pos := runOps_srcs_pos ops2 hrun2
  let U_tau := (finList 32).filter inU
  have hU_eq : U_tau = unreadSet p.inputs ops1 := rfl
  let U_addrs := U_tau.map (fun x => nthDef 0 p.inputs x.val)
  have hnd_Uaddrs : NoDup U_addrs := by
    have hnd_U : NoDup U_tau := noDup_filter inU noDup_finList32
    dsimp [U_addrs]
    induction U_tau with
    | nil => trivial
    | cons x tl ih =>
      rcases hnd_U with ⟨hxnot, htl⟩
      refine ⟨?_, ih htl⟩
      intro hm; obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
      have hxy := nthDef_inj_of_noDup 0 p.inputs hnd_in y.val x.val
        (by rw [hlen_in]; exact y.isLt) (by rw [hlen_in]; exact x.isLt) heq
      exact hxnot (by rw [← Fin.ext hxy]; exact hy)
  let untouchedOuts := p.outputs.filter (fun a => decide (a ∉ allDsts ops2))
  let touchedOuts := p.outputs.filter (fun a => decide (a ∈ allDsts ops2))
  have hout_part_len : p.outputs.length = untouchedOuts.length + touchedOuts.length :=
    filter_partition_length _ _ p.outputs (fun a _ => by
      by_cases h : a ∈ allDsts ops2
      · rw [decide_eq_false (fun hn => hn h), decide_eq_true h]; rfl
      · rw [decide_eq_true h, decide_eq_false h]; rfl)
  have hout_part_gt : exitReadsAbove S p = countGt S untouchedOuts + countGt S touchedOuts := by
    unfold exitReadsAbove countGt
    exact filter_partition_sumList _ _ _ p.outputs (fun a _ => by
      by_cases h : a ∈ allDsts ops2
      · rw [decide_eq_false (fun hn => hn h), decide_eq_true h]; rfl
      · rw [decide_eq_true h, decide_eq_false h]; rfl)
  let liveTau := dedupNat (readBeforeWrite ops2 ++ untouchedOuts)
  have hnd_liveTau : NoDup liveTau := noDup_dedupNat _
  have hpos_liveTau : ∀ a ∈ liveTau, a ≥ 1 := by
    intro a ha
    rcases List.mem_append.mp ((mem_dedupNat _).mp ha) with hrbw | hunt
    · have hsrc := readBeforeWrite_sub_allSrcs ops2 a hrbw
      clear hrbw ha
      induction ops2 with
      | nil => cases hsrc
      | cons i0 tl ih =>
        rcases List.mem_append.mp hsrc with hi0 | htl
        · exact hops2_pos i0 (List.Mem.head _) a hi0
        · exact ih (fun i hi => hops2_pos i (List.Mem.tail _ hi)) htl
    · exact hpos_out a (mem_filter_imp _ hunt).1
  -- 1. Prefix ops1 read bound:
  let readIn := (finList 32).filter (fun x => !(inU x))
  have h32_part : 32 = u + readIn.length := by
    have h := filter_partition_length inU (fun x => !(inU x)) (finList 32) (fun _ _ => rfl)
    rw [length_finList] at h; exact h
  let readAddrs := readIn.map (fun x => nthDef 0 p.inputs x.val)
  have hnd_readAddrs : NoDup readAddrs := by
    have hnd_r : NoDup readIn := noDup_filter _ noDup_finList32
    dsimp [readAddrs]
    induction readIn with
    | nil => trivial
    | cons x tl ih =>
      rcases hnd_r with ⟨hxnot, htl⟩
      refine ⟨?_, ih htl⟩
      intro hm; obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
      have hxy := nthDef_inj_of_noDup 0 p.inputs hnd_in y.val x.val
        (by rw [hlen_in]; exact y.isLt) (by rw [hlen_in]; exact x.isLt) heq
      exact hxnot (by rw [← Fin.ext hxy]; exact hy)
  have hpos_readAddrs : ∀ a ∈ readAddrs, a ≥ 1 := by
    intro a ha; obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    exact hpos_in _ (nthDef_mem 0 p.inputs x.val (by rw [hlen_in]; exact x.isLt))
  have hsub_readAddrs : ∀ a ∈ readAddrs, a ∈ allSrcs ops1 := by
    intro a ha; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    have hnu : !(inU x) = true := (mem_filter_imp _ hx).2
    dsimp [inU] at hnu
    by_cases hm : nthDef 0 p.inputs x.val ∈ allSrcs ops1
    · exact hm
    · rw [decide_eq_true hm] at hnu; cases hnu
  have hpref_ge : sumList (fun i => countGt S (instSrcs i)) ops1 ≥ (32 - u) - S := by
    rw [sumList_ops_eq_countGt_allSrcs]
    have h1 := countGt_mono_of_noDup_sub S hnd_readAddrs hsub_readAddrs
    have h2 := countGt_ge_sub S readAddrs hpos_readAddrs hnd_readAddrs
    have hrl : readAddrs.length = readIn.length := List.length_map
    omega
  -- 2. Suffix ops2 + exitReadsAbove S p bound:
  have hsuf_ge : sumList (fun i => countGt S (instSrcs i)) ops2 + exitReadsAbove S p ≥
      (liveTau.length - S) + ((16 - S) - untouchedOuts.length) := by
    rw [sumList_ops_eq_countGt_allSrcs, hout_part_gt]
    have hcomb_gt : countGt S (allSrcs ops2) + countGt S untouchedOuts =
        countGt S (allSrcs ops2 ++ untouchedOuts) := by
      unfold countGt; exact (sumList_append _ _ _).symm
    have hlive_sub : ∀ a ∈ liveTau, a ∈ allSrcs ops2 ++ untouchedOuts := by
      intro a ha
      rcases List.mem_append.mp ((mem_dedupNat _).mp ha) with h1 | h2
      · exact List.mem_append_left _ (readBeforeWrite_sub_allSrcs ops2 a h1)
      · exact List.mem_append_right _ h2
    have h1 := countGt_mono_of_noDup_sub S hnd_liveTau hlive_sub
    have h2 := countGt_ge_sub S liveTau hpos_liveTau hnd_liveTau
    have h3 := countGt_ge_sub S touchedOuts
      (fun a ha => hpos_out a (mem_filter_imp _ ha).1) (noDup_filter _ hnd_out)
    omega
  -- 3. Upper bound on `untouchedOuts.length ≤ cr * cc`:
  have hunt_le_eo : untouchedOuts.length ≤ cr * cc := by
    let cleanR := (finList 4).filter (fun i => !(dirtyRow inU i))
    let cleanC := (finList 4).filter (fun j => !(dirtyCol inU j))
    let cleanIdxs : List Nat :=
      cleanR.foldr (fun i acc => cleanC.map (fun j => 4 * i.val + j.val) ++ acc) []
    have hcleanIdxs_len : cleanIdxs.length = cr * cc := by
      change (cleanR.foldr (fun i acc => cleanC.map (fun j => 4 * i.val + j.val) ++ acc) []).length =
             cleanR.length * cleanC.length
      induction cleanR with
      | nil => simp
      | cons i tl ih =>
        simp only [List.foldr_cons, List.length_append, List.length_map, List.length_cons, ih]
        omega
    have hex_idx : ∀ a ∈ untouchedOuts, ∃ idx, idx < p.outputs.length ∧ nthDef 0 p.outputs idx = a ∧ idx ∈ cleanIdxs := by
      intro a ha
      obtain ⟨ha_out, ha_ndst_b⟩ := mem_filter_imp _ ha
      have ha_ndst : a ∉ allDsts ops2 := of_decide_eq_true ha_ndst_b
      obtain ⟨idx, hidx, rfl⟩ := exists_nthDef_of_mem 0 p.outputs ha_out
      refine ⟨idx, hidx, rfl, ?_⟩
      have hm_fin := hnth_out idx hidx
      have hm_tau : memGet memTau (nthDef 0 p.outputs idx) = some (nthDef [] (expectedMatmulOutputs 4) idx) := by
        rw [← runOps_not_in_allDsts ops2 hrun2 ha_ndst]; exact hm_fin
      rw [hlen_out] at hidx
      let i : Fin 4 := ⟨idx / 4, by omega⟩
      let j : Fin 4 := ⟨idx % 4, by omega⟩
      have hidx_eq : idx = 4 * i.val + j.val := by dsimp [i, j]; omega
      have hq_out : qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx) = cOut i j := by
        conv => lhs; rw [hidx_eq]
        exact qOfPoly_expected i j
      have hno_u : ∀ u0 : Fin 32, inU u0 = true → ∀ x : Fin 32, cOut i j u0 x = false := by
        intro u0 hu0
        have hu0_mem : u0 ∈ unreadSet p.inputs ops1 := mem_filter_of inU (mem_finList u0) hu0
        obtain ⟨_, hm_u0, hother_u0, _⟩ := unreadSet_prefix_invariant hlen_in hnd_in hrun1 hrun2 hcol hu0_mem
        have hne_au : nthDef 0 p.outputs idx ≠ nthDef 0 p.inputs u0.val := by
          intro heq
          rw [heq, hm_u0] at hm_tau
          injection hm_tau with hpeq
          rw [← hpeq, qOfPoly_singleton u0] at hq_out
          have hc := (cOut_aVar_bVar i ⟨0, by omega⟩ j).1
          rw [← hq_out] at hc; cases hc
        have hf := hother_u0 _ hne_au _ hm_tau
        obtain ⟨_, hqf⟩ := (hasVarMod2_false_iff u0 _).mp hf
        intro x; have := hqf x; rwa [hq_out] at this
      have hi_clean : i ∈ cleanR := by
        apply mem_filter_of _ (mem_finList i)
        cases hdr : dirtyRow inU i
        · rfl
        · obtain ⟨k, _, huk⟩ := List.any_eq_true.mp hdr
          have hc := (cOut_aVar_bVar i k j).1
          rw [hno_u (aVar i k) huk (bVar k j)] at hc; cases hc
      have hj_clean : j ∈ cleanC := by
        apply mem_filter_of _ (mem_finList j)
        cases hdc : dirtyCol inU j
        · rfl
        · obtain ⟨k, _, huk⟩ := List.any_eq_true.mp hdc
          have hc := (cOut_aVar_bVar i k j).2
          rw [hno_u (bVar k j) huk (aVar i k)] at hc; cases hc
      rw [hidx_eq]
      dsimp [cleanIdxs]
      clear hcleanIdxs_len
      induction cleanR with
      | nil => cases hi_clean
      | cons i' tl ih =>
        simp only [List.foldr_cons]
        cases hi_clean with
        | head => exact List.mem_append_left _ (List.mem_map.mpr ⟨j, hj_clean, rfl⟩)
        | tail _ htl => exact List.mem_append_right _ (ih htl)
    let idxOf : Nat → Nat := fun a =>
      if ha : a ∈ untouchedOuts then Classical.choose (hex_idx a ha) else 0
    have hnd_mapped : NoDup (untouchedOuts.map idxOf) := by
      have hnd_unt : NoDup untouchedOuts := noDup_filter _ hnd_out
      suffices ∀ xs : List Nat, (∀ a ∈ xs, a ∈ untouchedOuts) → NoDup xs → NoDup (xs.map idxOf) from
        this untouchedOuts (fun _ h => h) hnd_unt
      intro xs hxs hnx
      induction xs with
      | nil => trivial
      | cons a tl ih =>
        rcases hnx with ⟨hanot, htl⟩
        refine ⟨?_, ih (fun y hy => hxs y (List.Mem.tail _ hy)) htl⟩
        intro hm; obtain ⟨b, hb, heq⟩ := List.mem_map.mp hm
        have ha_u : a ∈ untouchedOuts := hxs a (List.Mem.head _)
        have hb_u : b ∈ untouchedOuts := hxs b (List.Mem.tail _ hb)
        have ha_sp := Classical.choose_spec (hex_idx a ha_u)
        have hb_sp := Classical.choose_spec (hex_idx b hb_u)
        have hidx_eq : Classical.choose (hex_idx b hb_u) = Classical.choose (hex_idx a ha_u) := by
          dsimp [idxOf] at heq; rw [dif_pos hb_u, dif_pos ha_u] at heq; exact heq
        have hab : b = a := by rw [← hb_sp.2.1, hidx_eq, ha_sp.2.1]
        exact hanot (by subst hab; exact hb)
    have hle := noDup_sublist_le 0 hnd_mapped (ys := cleanIdxs) (fun x hx => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      dsimp [idxOf]; rw [dif_pos ha]
      exact (Classical.choose_spec (hex_idx a ha)).2.2)
    rw [List.length_map, hcleanIdxs_len] at hle
    exact hle
  -- 4. Lower bound `liveTau.length ≥ u + (kfVars inU).length + mfpqOf pcl`:
  have hlive_ge_B : liveTau.length ≥ u + (kfVars inU).length + mfpqOf pcl := by
    have hU_in_live : ∀ a ∈ U_addrs, a ∈ liveTau := by
      intro a ha
      obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp ha
      obtain ⟨_, _, _, hlive0⟩ := unreadSet_prefix_invariant hlen_in hnd_in hrun1 hrun2 hcol hu0
      rw [mem_dedupNat]
      rcases hlive0 with hrbw | ⟨hout, hndst⟩
      · exact List.mem_append_left _ hrbw
      · exact List.mem_append_right _ (mem_filter_of _ hout (decide_eq_true hndst))
    let liveInU := liveTau.filter (fun b => decide (b ∈ U_addrs))
    let liveRest := liveTau.filter (fun b => decide (b ∉ U_addrs))
    have hlive_part : liveTau.length = liveInU.length + liveRest.length :=
      filter_partition_length _ _ liveTau (fun b _ => by
        by_cases h : b ∈ U_addrs
        · rw [decide_eq_true h, decide_eq_false (fun hn => hn h)]; rfl
        · rw [decide_eq_false h, decide_eq_true h]; rfl)
    have hu_le_inU : u ≤ liveInU.length := by
      have hU_len : U_addrs.length = u := List.length_map
      rw [← hU_len]
      exact noDup_sublist_le 0 hnd_Uaddrs (fun a ha =>
        mem_filter_of _ (hU_in_live a ha) (decide_eq_true ha))
    let r := liveRest.length
    let l_init : List LinVec := liveRest.map (fun b =>
      match memGet memTau b with | some v => lOfPoly v | none => vZero)
    let q_init : List QuadForm := liveRest.map (fun b =>
      match memGet memTau b with | some v => qOfPoly v | none => qZero)
    have hl_len : l_init.length = r := List.length_map
    have hq_len : q_init.length = r := List.length_map
    have hnth_l : ∀ j < r, nthDef vZero l_init j =
        (match memGet memTau (nthDef 0 liveRest j) with | some v => lOfPoly v | none => vZero) := by
      intro j hj
      dsimp [l_init, r] at hj ⊢
      clear hl_len hq_len
      induction liveRest generalizing j with
      | nil => simp at hj
      | cons b tl ih =>
        cases j with
        | zero => rfl
        | succ j' => simp only [List.length_cons] at hj; exact ih j' (by omega)
    have hnth_q : ∀ j < r, nthDef qZero q_init j =
        (match memGet memTau (nthDef 0 liveRest j) with | some v => qOfPoly v | none => qZero) := by
      intro j hj
      dsimp [q_init, r] at hj ⊢
      clear hl_len hq_len
      induction liveRest generalizing j with
      | nil => simp at hj
      | cons b tl ih =>
        cases j with
        | zero => rfl
        | succ j' => simp only [List.length_cons] at hj; exact ih j' (by omega)
    have hvd_tau : ∀ a v, memGet memTau a = some v → ValidDeg v :=
      runOps_preserves_validDeg ops1 hrun1 (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1)
    have hact_init : ∀ b ∈ liveTau, ∀ v, memGet memTau b = some v →
        ∃ m, m < pow2 r ∧
          cleanVec inU (lOfPoly v) = comb linXorMod l_init m ∧
          InSpan quadXorMod [] (qAdd (qOfPoly v) (comb quadXorMod q_init m)) := by
      intro b hb v hmb
      by_cases hbU : b ∈ U_addrs
      · obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp hbU
        obtain ⟨_, hm_u0, _, _⟩ := unreadSet_prefix_invariant hlen_in hnd_in hrun1 hrun2 hcol hu0
        rw [hm_u0] at hmb; injection hmb with hveq; subst hveq
        have hu0_t : inU u0 = true := (mem_filter_imp inU hu0).2
        refine ⟨0, pow2_pos r, ?_, ?_⟩
        · rw [lOfPoly_singleton u0, comb_zero]
          funext x; unfold cleanVec unitVec
          by_cases hxu : x = u0
          · subst hxu; rw [hu0_t]; rfl
          · rw [beq_false_of_ne' hxu, Bool.and_false]; rfl
        · rw [qOfPoly_singleton u0, comb_zero, quadXorMod.add_zero]
          exact inSpan_zero quadXorMod []
      · have hb_rest : b ∈ liveRest := mem_filter_of _ hb (decide_eq_true hbU)
        obtain ⟨j, hj, hb_nth⟩ := exists_nthDef_of_mem 0 liveRest hb_rest
        refine ⟨pow2 j, pow2_strict_mono hj, ?_, ?_⟩
        · rw [comb_pow2 linXorMod l_init j (by rwa [hl_len]), hnth_l j hj, hb_nth, hmb]
          funext x; unfold cleanVec
          cases hux : inU x
          · simp
          · have hx_mem : x ∈ U_tau := mem_filter_of inU (mem_finList x) hux
            obtain ⟨_, _, hother_x, _⟩ := unreadSet_prefix_invariant hlen_in hnd_in hrun1 hrun2 hcol hx_mem
            have hbne_x : b ≠ nthDef 0 p.inputs x.val := fun he =>
              hbU (by rw [he]; exact List.mem_map.mpr ⟨x, hx_mem, rfl⟩)
            obtain ⟨hlf, _⟩ := (hasVarMod2_false_iff x v).mp (hother_x b hbne_x v hmb)
            rw [hlf]; simp
        · rw [comb_pow2 quadXorMod q_init j (by rwa [hq_len]), hnth_q j hj, hb_nth, hmb, quadXorMod.add_self]
          exact inSpan_zero quadXorMod []
    obtain ⟨hK_wit, hW_wed, hOut_wit⟩ :=
      suffix_coupled_mask_invariant inU l_init q_init hl_len hq_len ops2
        memTau finalMem costTau opsCost liveTau p.outputs [] hrun2 hvd_tau
        (fun a ha => (mem_dedupNat _).mpr (List.mem_append_left _ ha))
        (fun a ha hndst => (mem_dedupNat _).mpr (List.mem_append_right _ (mem_filter_of _ ha (decide_eq_true hndst))))
        hact_init
    simp only [List.nil_append] at hK_wit hOut_wit
    let K_ops := collectSuffixMulVecs inU memTau ops2
    let W_ops := collectSuffixMulQuads memTau ops2
    let U_vecs := U_tau.map unitVec
    let basisK := extendIndep linXorMod [] K_ops
    have hbasisK_li : LinIndep linXorMod basisK := extendIndep_nil_linIndep linXorMod K_ops
    have hbasisK_wit : ∀ b ∈ basisK, ∃ m, m < pow2 r ∧
        comb linXorMod l_init m = b ∧ InSpan quadXorMod W_ops (comb quadXorMod q_init m) :=
      fun b hb => hK_wit b (extendIndep_sub linXorMod [] K_ops b hb)
    have hK_in_basisK : ∀ g ∈ K_ops, InSpan linXorMod basisK g := by
      intro g hg
      have hsp := extendIndep_span linXorMod [] K_ops g hg
      simpa [basisK] using hsp
    have hcOut_wit : ∀ q ∈ cOutList, ∃ μ, μ < pow2 r ∧
        InSpan quadXorMod W_ops (qAdd q (comb quadXorMod q_init μ)) := by
      intro q hq
      obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hq
      have hidx : idx.val < p.outputs.length := by rw [hlen_out]; exact idx.isLt
      have hm_fin := hnth_out idx.val hidx
      obtain ⟨μ, hμ_lt, hqsp⟩ := hOut_wit (nthDef 0 p.outputs idx.val) (nthDef_mem 0 p.outputs idx.val hidx) _ hm_fin
      have hq_eq : qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val) = cOutIdx idx := by
        have : idx.val = 4 * (idx.val / 4) + idx.val % 4 := by omega
        conv => lhs; rw [this]
        exact qOfPoly_expected ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩
      rw [hq_eq] at hqsp
      exact ⟨μ, hμ_lt, hqsp⟩
    -- Forced neighbors lie in `InSpan linXorMod basisK`:
    obtain ⟨hnd_kf, hkf_all⟩ := kfVars_noDup_and_props inU
    have hkf_in_basisK : ∀ v ∈ kfVars inU, InSpan linXorMod basisK (unitVec v) := by
      intro v hv
      obtain ⟨huf, _, u0, hu0_t, i, j, hiota_eq⟩ := hkf_all v hv
      obtain ⟨μ, _, hq_sp⟩ := hcOut_wit (cOut i j) (cOut_mem_cOutList i j)
      have hqinit_u0 : iota (comb quadXorMod q_init μ) u0 = vZero := by
        rw [comb_linear_map quadXorMod linXorMod (fun q => iota q u0) rfl (fun _ _ => rfl), List.map_map]
        funext x
        apply eval_comb_false_of_all_false linXorMod _ (fun w => w x) rfl (fun _ _ => rfl)
        intro w hw
        obtain ⟨b, hb_rest, rfl⟩ := List.mem_map.mp hw
        dsimp only [Function.comp_apply]
        cases hmb : memGet memTau b with
        | none => rfl
        | some vb =>
          have hu0_mem : u0 ∈ U_tau := mem_filter_of inU (mem_finList u0) hu0_t
          obtain ⟨_, _, hother_u0, _⟩ := unreadSet_prefix_invariant hlen_in hnd_in hrun1 hrun2 hcol hu0_mem
          have hb_nU : b ∉ U_addrs := of_decide_eq_true (mem_filter_imp _ hb_rest).2
          have hbne : b ≠ nthDef 0 p.inputs u0.val := fun he =>
            hb_nU (by rw [he]; exact List.mem_map.mpr ⟨u0, hu0_mem, rfl⟩)
          obtain ⟨_, hqf⟩ := (hasVarMod2_false_iff u0 vb).mp (hother_u0 b hbne vb hmb)
          exact hqf x
      have hiota_W : InSpan linXorMod (K_ops ++ U_vecs) (iota (qAdd (cOut i j) (comb quadXorMod q_init μ)) u0) := by
        obtain ⟨wm, _, hwm_eq⟩ := hq_sp
        rw [← hwm_eq, comb_linear_map quadXorMod linXorMod (fun q => iota q u0) rfl (fun _ _ => rfl)]
        apply inSpan_comb_any linXorMod (K_ops ++ U_vecs)
        intro w hw
        obtain ⟨qw, hqw, rfl⟩ := List.mem_map.mp hw
        obtain ⟨w1, w2, rfl, hw1, hw2⟩ := hW_wed qw hqw
        rw [iota_wedge]
        exact inSpan_add linXorMod _ (inSpan_vScale _ _ hw2) (inSpan_vScale _ _ hw1)
      change InSpan linXorMod (K_ops ++ U_vecs) (vAdd (iota (cOut i j) u0) (iota (comb quadXorMod q_init μ) u0)) at hiota_W
      rw [hqinit_u0, linXorMod.add_zero, hiota_eq] at hiota_W
      have hclean_mapped := inSpan_linear_map linXorMod linXorMod (cleanVec inU)
        (cleanVec_zero inU) (cleanVec_add inU) (K_ops ++ U_vecs) hiota_W
      have hcv_uv : cleanVec inU (unitVec v) = unitVec v := by
        funext x; unfold cleanVec unitVec
        by_cases hxv : x = v
        · subst hxv; rw [huf]; simp
        · rw [beq_false_of_ne' hxv]; simp
      rw [hcv_uv] at hclean_mapped
      refine inSpan_mono linXorMod _ ?_ hclean_mapped
      intro g hg
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg
      rcases List.mem_append.mp hw with hk | hu
      · have hcv_k : cleanVec inU w = w := by
          clear hact_init hK_wit hW_wed hOut_wit hbasisK_li hbasisK_wit hK_in_basisK hiota_W hclean_mapped
          dsimp [K_ops] at hk
          suffices ∀ (ops : List Inst) (m0 : Mem), ∀ z ∈ collectSuffixMulVecs inU m0 ops, cleanVec inU z = z from
            this ops2 memTau w hk
          intro ops
          induction ops with
          | nil => intro _ _ h; cases h
          | cons i0 tl ih =>
            intro m0 z hz; simp only [collectSuffixMulVecs] at hz
            cases stepInst m0 0 i0 with
            | none => cases hz
            | some mc0 =>
              rcases mc0 with ⟨m1, _⟩
              cases i0 with
              | copy _ _ | add _ _ _ | sub _ _ _ => exact ih m1 z hz
              | mul d0 s1 s2 =>
                dsimp only [] at hz
                cases memGet m0 s1 with
                | none => exact ih m1 z hz
                | some v1 =>
                  cases memGet m0 s2 with
                  | none => exact ih m1 z hz
                  | some v2 =>
                    cases memGet m1 d0 with
                    | none => exact ih m1 z hz
                    | some pr =>
                      dsimp only [] at hz
                      by_cases hcp : (decide (qOfPoly pr ≠ qZero) = true)
                      · rw [if_pos hcp] at hz
                        cases hz with
                        | head => exact cleanVec_idem inU _
                        | tail _ htl =>
                          cases htl with
                          | head => exact cleanVec_idem inU _
                          | tail _ htl2 => exact ih m1 z htl2
                      · rw [if_neg hcp] at hz; exact ih m1 z hz
        rw [hcv_k]; exact hK_in_basisK w hk
      · obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
        have hu'_t : inU u' = true := (mem_filter_imp inU hu').2
        have hz_u : cleanVec inU (unitVec u') = vZero := by
          funext x; unfold cleanVec unitVec
          by_cases hxu : x = u'
          · subst hxu; rw [hu'_t]; rfl
          · rw [beq_false_of_ne' hxu, Bool.and_false]; rfl
        rw [hz_u]; exact inSpan_zero linXorMod basisK
    -- Helper: if panels k0, k1 are clean, `W_ops` projected to `(k0, k1)` contracts into `basisKsub`:
    have hclean_proj_W : ∀ (k0 k1 : Fin 4),
        isCleanPanel inU k0 = true → isCleanPanel inU k1 = true →
        let basisKsub := extendIndep linXorMod [] (basisK.map (projVec k0 k1))
        (∀ v ∈ kfVars inU, projVec k0 k1 (unitVec v) = vZero) ∧
        (∀ qw ∈ W_ops, ∀ r0 : Fin 32, InSpan linXorMod basisKsub (iota (projQuad k0 k1 qw) r0)) := by
      intro k0 k1 hk0 hk1 basisKsub
      have hkeep_not_inU : ∀ x : Fin 32, keepPanel2 k0 k1 x = true → inU x = false := by
        intro x hkp
        unfold keepPanel2 at hkp
        have hpan_clean : isCleanPanel inU (panelOf x) = true := by
          rcases Bool.or_eq_true_iff.mp hkp with h0 | h1
          · rw [eq_of_beq h0]; exact hk0
          · rw [eq_of_beq h1]; exact hk1
        obtain ⟨ha0, hb0⟩ := of_decide_eq_true hpan_clean
        cases hux : inU x
        · rfl
        · exfalso
          by_cases hx16 : x.val < 16
          · let ix : Fin 4 := ⟨x.val / 4, by omega⟩
            have hpan_eq : panelOf x = ⟨x.val % 4, by omega⟩ := by unfold panelOf; rw [dif_pos hx16]
            have hxeq : aVar ix (panelOf x) = x := Fin.ext (by rw [hpan_eq]; dsimp [aVar, ix]; omega)
            have hmemA : x ∈ uAList inU (panelOf x) :=
              mem_filter_of inU (List.mem_map.mpr ⟨ix, mem_finList ix, hxeq⟩) hux
            cases hl : uAList inU (panelOf x) with
            | nil => rw [hl] at hmemA; cases hmemA
            | cons _ _ => rw [hl] at ha0; simp at ha0
          · let jx : Fin 4 := ⟨(x.val - 16) % 4, by omega⟩
            have hpan_eq : panelOf x = ⟨(x.val - 16) / 4, by omega⟩ := by unfold panelOf; rw [dif_neg hx16]
            have hxeq : bVar (panelOf x) jx = x := Fin.ext (by rw [hpan_eq]; dsimp [bVar, jx]; omega)
            have hmemB : x ∈ uBList inU (panelOf x) :=
              mem_filter_of inU (List.mem_map.mpr ⟨jx, mem_finList jx, hxeq⟩) hux
            cases hl : uBList inU (panelOf x) with
            | nil => rw [hl] at hmemB; cases hmemB
            | cons _ _ => rw [hl] at hb0; simp at hb0
      refine ⟨?_, ?_⟩
      · intro v hv
        have hnc := (hkf_all v hv).2.1
        funext x; unfold projVec unitVec keepPanel2
        by_cases hxv : x = v
        · subst hxv
          have hn0 : (panelOf x == k0) = false := beq_false_of_ne' (fun he => by rw [he, hk0] at hnc; cases hnc)
          have hn1 : (panelOf x == k1) = false := beq_false_of_ne' (fun he => by rw [he, hk1] at hnc; cases hnc)
          rw [hn0, hn1]; rfl
        · rw [beq_false_of_ne' hxv, Bool.and_false]; rfl
      · have hKU_proj : ∀ w : LinVec, InSpan linXorMod (K_ops ++ U_vecs) w →
            InSpan linXorMod basisKsub (projVec k0 k1 w) := by
          intro w hw
          have hpm := inSpan_linear_map linXorMod linXorMod (projVec k0 k1)
            (projVec_zero k0 k1) (projVec_add k0 k1) (K_ops ++ U_vecs) hw
          refine inSpan_mono linXorMod _ ?_ hpm
          intro g hg
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hg
          rcases List.mem_append.mp hz with hk | hu
          · have hzb : InSpan linXorMod basisK z := hK_in_basisK z hk
            have hpz := inSpan_linear_map linXorMod linXorMod (projVec k0 k1)
              (projVec_zero k0 k1) (projVec_add k0 k1) basisK hzb
            exact inSpan_mono linXorMod _ (fun x hx => by
              have hsp := extendIndep_span linXorMod [] (basisK.map (projVec k0 k1)) x hx
              simpa [basisKsub] using hsp) hpz
          · obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
            have hu'_t : inU u' = true := (mem_filter_imp inU hu').2
            have hp0 : projVec k0 k1 (unitVec u') = vZero := by
              funext x; unfold projVec unitVec
              by_cases hxu : x = u'
              · subst hxu
                cases hkp : keepPanel2 k0 k1 x
                · rfl
                · rw [hkeep_not_inU x hkp] at hu'_t; cases hu'_t
              · rw [beq_false_of_ne' hxu, Bool.and_false]; rfl
            rw [hp0]; exact inSpan_zero linXorMod basisKsub
        intro qw hqw r0
        obtain ⟨w1, w2, rfl, hw1, hw2⟩ := hW_wed qw hqw
        rw [projQuad_wedge, iota_wedge]
        exact inSpan_add linXorMod basisKsub
          (inSpan_vScale basisKsub _ (hKU_proj w2 hw2))
          (inSpan_vScale basisKsub _ (hKU_proj w1 hw1))
    -- Split on `pcl = 0`, `pcl = 1`, `pcl ≥ 2`:
    let cleanPanels := (finList 4).filter (isCleanPanel inU)
    have hnd_cp : NoDup cleanPanels := noDup_filter _ noDup_finList4
    have hpcl_eq : cleanPanels.length = pcl := rfl
    cases hcp : cleanPanels with
    | nil =>
      have hpcl0 : pcl = 0 := by rw [← hpcl_eq, hcp]; rfl
      have hkf_le_K : (kfVars inU).length ≤ basisK.length := by
        have hli := linIndep_unitVecs hnd_kf
        have hle := linIndep_le_span_length linXorMod hli (fun g hg => by
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hg; exact hkf_in_basisK v hv)
        rwa [List.length_map] at hle
      have hrn := coset_rank_nullity l_init q_init hl_len hq_len W_ops basisK []
        hbasisK_li hbasisK_wit (fun m hm hp => by simp at hm; omega) (fun _ h => by cases h)
      rw [hpcl0]; dsimp [mfpqOf, r] at hrn ⊢; omega
    | cons k0 cp_tl =>
      rw [hcp] at hnd_cp
      rcases hnd_cp with ⟨hk0_not, _⟩
      have hk0_cl : isCleanPanel inU k0 = true :=
        (mem_filter_imp _ (by rw [hcp]; exact List.Mem.head _ : k0 ∈ cleanPanels)).2
      cases hcp_tl : cp_tl with
      | nil =>
        have hpcl1 : pcl = 1 := by rw [← hpcl_eq, hcp, hcp_tl]; rfl
        obtain ⟨hkf_z, hW_sub⟩ := hclean_proj_W k0 k0 hk0_cl hk0_cl
        let basisKsub := extendIndep linXorMod [] (basisK.map (projVec k0 k0))
        have hdir := basisK_ge_kf_add_sub k0 k0 (kfVars inU) basisK hnd_kf hkf_in_basisK hkf_z
        obtain ⟨cs, hcs_len, hcs_sub, hcs_li⟩ := clean_panel1_coset_exists k0 W_ops basisKsub hW_sub
        have hrn := coset_rank_nullity l_init q_init hl_len hq_len W_ops basisK cs
          hbasisK_li hbasisK_wit hcs_li (fun c hc => hcOut_wit c (hcs_sub c hc))
        rw [hpcl1]; dsimp [mfpqOf, basisKsub, r] at hdir hcs_len hrn ⊢; omega
      | cons k1 cp_tl2 =>
        have hpcl2 : pcl ≥ 2 := by rw [← hpcl_eq, hcp, hcp_tl]; simp
        have hkne : k0 ≠ k1 := fun he => hk0_not (by subst he; rw [hcp_tl]; exact List.Mem.head _)
        have hk1_cl : isCleanPanel inU k1 = true :=
          (mem_filter_imp _ (by rw [hcp, hcp_tl]; exact List.Mem.tail _ (List.Mem.head _) : k1 ∈ cleanPanels)).2
        obtain ⟨hkf_z, hW_sub⟩ := hclean_proj_W k0 k1 hk0_cl hk1_cl
        let basisKsub := extendIndep linXorMod [] (basisK.map (projVec k0 k1))
        have hdir := basisK_ge_kf_add_sub k0 k1 (kfVars inU) basisK hnd_kf hkf_in_basisK hkf_z
        obtain ⟨cs, hcs_len, hcs_sub, hcs_li⟩ := clean_panel2_coset_exists k0 k1 hkne W_ops basisKsub hW_sub
        have hrn := coset_rank_nullity l_init q_init hl_len hq_len W_ops basisK cs
          hbasisK_li hbasisK_wit hcs_li (fun c hc => hcOut_wit c (hcs_sub c hc))
        have hm16 : mfpqOf pcl = 16 := by unfold mfpqOf; rw [if_pos hpcl2]
        rw [hm16]; dsimp [basisKsub, r] at hdir hcs_len hrn ⊢; omega
  unfold opsReadsAbove
  rw [heq_ops, sumList_append]
  omega

/-! ### Part 6: Panel Arithmetic (`m = 1` & `m = 12`) and Master Lower Bound (`LB ≥ 374`) -/

theorem filter_append_len {α : Type} (p : α → Bool) (xs ys : List α) :
    ((xs ++ ys).filter p).length = (xs.filter p).length + (ys.filter p).length := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    cases hpx : p x
    · rw [List.cons_append, filter_cons_neg p x _ hpx, filter_cons_neg p x tl hpx, ih]
    · rw [List.cons_append, filter_cons_pos p x _ hpx, filter_cons_pos p x tl hpx]
      simp only [List.length_cons, ih]; omega

theorem panel_combinatorial_identities (inU : Fin 32 → Bool) :
    let f0 : Fin 4 := ⟨0, by omega⟩
    let f1 : Fin 4 := ⟨1, by omega⟩
    let f2 : Fin 4 := ⟨2, by omega⟩
    let f3 : Fin 4 := ⟨3, by omega⟩
    let ua := fun k => (uAList inU k).length
    let ub := fun k => (uBList inU k).length
    let u := ((finList 32).filter inU).length
    let pcl := ((finList 4).filter (isCleanPanel inU)).length
    let cr := ((finList 4).filter (fun i => !(dirtyRow inU i))).length
    let cc := ((finList 4).filter (fun j => !(dirtyCol inU j))).length
    let dr := 4 - cr
    let dc := 4 - cc
    cr ≤ 4 ∧ cc ≤ 4 ∧
    u = (ua f0 + ub f0) + (ua f1 + ub f1) + (ua f2 + ub f2) + (ua f3 + ub f3) ∧
    (∀ k : Fin 4, ua k ≤ dr ∧ ub k ≤ dc) ∧
    ua f0 + ua f1 + ua f2 + ua f3 ≥ dr ∧
    ub f0 + ub f1 + ub f2 + ub f3 ≥ dc ∧
    pcl = b2n (isCleanPanel inU f0) + b2n (isCleanPanel inU f1) +
          b2n (isCleanPanel inU f2) + b2n (isCleanPanel inU f3) ∧
    (∀ k : Fin 4,
      (ua k = 0 ∧ ub k = 0 ∧ (kfPanel inU k).length = 0 ∧ b2n (isCleanPanel inU k) = 1) ∨
      (ua k > 0 ∧ ub k = 0 ∧ (kfPanel inU k).length = 4 ∧ b2n (isCleanPanel inU k) = 0) ∨
      (ua k = 0 ∧ ub k > 0 ∧ (kfPanel inU k).length = 4 ∧ b2n (isCleanPanel inU k) = 0) ∨
      (ua k > 0 ∧ ub k > 0 ∧ (kfPanel inU k).length = (4 - ua k) + (4 - ub k) ∧ b2n (isCleanPanel inU k) = 0)) ∧
    (kfVars inU).length =
      (kfPanel inU f0).length + (kfPanel inU f1).length +
      (kfPanel inU f2).length + (kfPanel inU f3).length := by
  intro f0 f1 f2 f3 ua ub u pcl cr cc dr dc
  have hd_rows := filter_partition_length (dirtyRow inU) (fun i => !(dirtyRow inU i)) (finList 4) (fun _ _ => rfl)
  have hd_cols := filter_partition_length (dirtyCol inU) (fun j => !(dirtyCol inU j)) (finList 4) (fun _ _ => rfl)
  rw [length_finList] at hd_rows hd_cols
  let dR := (finList 4).filter (dirtyRow inU)
  let dC := (finList 4).filter (dirtyCol inU)
  have hdr_eq : dR.length = dr := by omega
  have hdc_eq : dC.length = dc := by omega
  have hu_eq : u = (ua f0 + ub f0) + (ua f1 + ub f1) + (ua f2 + ub f2) + (ua f3 + ub f3) := by
    have hnd1 : NoDup ((finList 32).filter inU) := noDup_filter inU noDup_finList32
    have hnd2 : NoDup (allPanel32.filter inU) := noDup_filter inU noDup_allPanel32
    have hle1 : ((finList 32).filter inU).length ≤ (allPanel32.filter inU).length :=
      noDup_sublist_le f0 hnd1 (fun x hx => mem_filter_of inU (u_mem_allPanel32 x) (mem_filter_imp inU hx).2)
    have hle2 : (allPanel32.filter inU).length ≤ ((finList 32).filter inU).length :=
      noDup_sublist_le f0 hnd2 (fun x hx => mem_filter_of inU (mem_finList x) (mem_filter_imp inU hx).2)
    have hall_len : (allPanel32.filter inU).length =
        (ua f0 + ub f0) + (ua f1 + ub f1) + (ua f2 + ub f2) + (ua f3 + ub f3) := by
      unfold allPanel32 panelVars1
      simp only [filter_append_len]; rfl
    dsimp [u]; omega
  have hk_bounds : ∀ k : Fin 4, ua k ≤ dr ∧ ub k ≤ dc := by
    intro k
    refine ⟨?_, ?_⟩
    · rw [← hdr_eq]
      have hnd_a : NoDup (uAList inU k) := by
        have hsub : ∀ x ∈ uAList inU k, x ∈ panelVars1 k := fun x hx => List.mem_append_left _ (mem_filter_imp _ hx).1
        apply noDup_filter; exact noDup_of_map Fin.val (by
          have hd : allDistinct (((finList 4).map (fun i => aVar i k)).map Fin.val) = true := by
            revert k; apply fin4_cases <;> decide
          exact noDup_of_allDistinct hd)
      let rowOf : Fin 32 → Fin 4 := fun x => ⟨x.val / 4, by omega⟩
      have hnd_r : NoDup ((uAList inU k).map rowOf) := by
        dsimp [uAList] at hnd_a ⊢
        suffices ∀ xs : List (Fin 32), (∀ x ∈ xs, x ∈ (finList 4).map (fun i => aVar i k)) →
            NoDup xs → NoDup (xs.map rowOf) from
          this _ (fun x hx => (mem_filter_imp _ hx).1) hnd_a
        intro xs hxs hnx
        induction xs with
        | nil => trivial
        | cons x tl ih =>
          rcases hnx with ⟨hxnot, htl⟩
          refine ⟨?_, ih (fun y hy => hxs y (List.Mem.tail _ hy)) htl⟩
          intro hm; obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
          obtain ⟨ix, _, rfl⟩ := List.mem_map.mp (hxs x (List.Mem.head _))
          obtain ⟨iy, _, rfl⟩ := List.mem_map.mp (hxs y (List.Mem.tail _ hy))
          have hdiv : iy.val = ix.val := by
            have := congrArg Fin.val heq; dsimp [rowOf, aVar] at this; omega
          exact hxnot (by rw [← Fin.ext hdiv]; exact hy)
      have hle := noDup_sublist_le f0 hnd_r (ys := dR) (fun i hi => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
        obtain ⟨hmap, hux⟩ := mem_filter_imp inU hx
        obtain ⟨ix, _, rfl⟩ := List.mem_map.mp hmap
        have hix : rowOf (aVar ix k) = ix := Fin.ext (by dsimp [rowOf, aVar]; omega)
        rw [hix]
        exact mem_filter_of (dirtyRow inU) (mem_finList ix) (List.any_eq_true.mpr ⟨k, mem_finList k, hux⟩))
      rwa [List.length_map] at hle
    · rw [← hdc_eq]
      have hnd_b : NoDup (uBList inU k) := by
        apply noDup_filter; exact noDup_of_map Fin.val (by
          have hd : allDistinct (((finList 4).map (fun j => bVar k j)).map Fin.val) = true := by
            revert k; apply fin4_cases <;> decide
          exact noDup_of_allDistinct hd)
      let colOf : Fin 32 → Fin 4 := fun x => ⟨(x.val - 16) % 4, by omega⟩
      have hnd_c : NoDup ((uBList inU k).map colOf) := by
        suffices ∀ xs : List (Fin 32), (∀ x ∈ xs, x ∈ (finList 4).map (fun j => bVar k j)) →
            NoDup xs → NoDup (xs.map colOf) from
          this _ (fun x hx => (mem_filter_imp _ hx).1) hnd_b
        intro xs hxs hnx
        induction xs with
        | nil => trivial
        | cons x tl ih =>
          rcases hnx with ⟨hxnot, htl⟩
          refine ⟨?_, ih (fun y hy => hxs y (List.Mem.tail _ hy)) htl⟩
          intro hm; obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
          obtain ⟨jx, _, rfl⟩ := List.mem_map.mp (hxs x (List.Mem.head _))
          obtain ⟨jy, _, rfl⟩ := List.mem_map.mp (hxs y (List.Mem.tail _ hy))
          have hmod : jy.val = jx.val := by
            have := congrArg Fin.val heq; dsimp [colOf, bVar] at this; omega
          exact hxnot (by rw [← Fin.ext hmod]; exact hy)
      have hle := noDup_sublist_le f0 hnd_c (ys := dC) (fun j hj => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj
        obtain ⟨hmap, hux⟩ := mem_filter_imp inU hx
        obtain ⟨jx, _, rfl⟩ := List.mem_map.mp hmap
        have hjx : colOf (bVar k jx) = jx := Fin.ext (by dsimp [colOf, bVar]; omega)
        rw [hjx]
        exact mem_filter_of (dirtyCol inU) (mem_finList jx) (List.any_eq_true.mpr ⟨k, mem_finList k, hux⟩))
      rwa [List.length_map] at hle
  have hsum_a_ge : ua f0 + ua f1 + ua f2 + ua f3 ≥ dr := by
    rw [← hdr_eq]
    let allUA := uAList inU f0 ++ uAList inU f1 ++ uAList inU f2 ++ uAList inU f3
    let witnessA : Fin 4 → Fin 32 := fun i =>
      if inU (aVar i f0) then aVar i f0
      else if inU (aVar i f1) then aVar i f1
      else if inU (aVar i f2) then aVar i f2
      else aVar i f3
    have hw_row : ∀ i : Fin 4, (witnessA i).val / 4 = i.val := by
      intro i; dsimp [witnessA]
      split; { dsimp [aVar]; omega }
      split; { dsimp [aVar]; omega }
      split; { dsimp [aVar]; omega }; { dsimp [aVar]; omega }
    have hnd_w : NoDup (dR.map witnessA) := by
      have hnd_dr : NoDup dR := noDup_filter _ noDup_finList4
      induction dR with
      | nil => trivial
      | cons i tl ih =>
        rcases hnd_dr with ⟨hinot, htl⟩
        refine ⟨?_, ih htl⟩
        intro hm; obtain ⟨i', hi', heq⟩ := List.mem_map.mp hm
        have h1 := hw_row i'; rw [heq, hw_row i] at h1
        exact hinot (by rw [← Fin.ext h1]; exact hi')
    have hle := noDup_sublist_le (aVar f0 f0) hnd_w (ys := allUA) (fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have hdr_i : dirtyRow inU i = true := (mem_filter_imp _ hi).2
      dsimp [witnessA, allUA]
      by_cases h0 : inU (aVar i f0) = true
      · rw [if_pos h0]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (mem_filter_of inU (List.mem_map.mpr ⟨i, mem_finList i, rfl⟩) h0)))
      · rw [if_neg h0]
        by_cases h1 : inU (aVar i f1) = true
        · rw [if_pos h1]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            (mem_filter_of inU (List.mem_map.mpr ⟨i, mem_finList i, rfl⟩) h1)))
        · rw [if_neg h1]
          by_cases h2 : inU (aVar i f2) = true
          · rw [if_pos h2]
            exact List.mem_append_left _ (List.mem_append_right _
              (mem_filter_of inU (List.mem_map.mpr ⟨i, mem_finList i, rfl⟩) h2))
          · rw [if_neg h2]
            have h3 : inU (aVar i f3) = true := by
              obtain ⟨k, _, huk⟩ := List.any_eq_true.mp hdr_i
              rcases k with ⟨kv, hkv⟩
              have hk4 : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 := by omega
              rcases hk4 with rfl | rfl | rfl | rfl
              · exact False.elim (h0 huk)
              · exact False.elim (h1 huk)
              · exact False.elim (h2 huk)
              · exact huk
            exact List.mem_append_right _
              (mem_filter_of inU (List.mem_map.mpr ⟨i, mem_finList i, rfl⟩) h3))
    rw [List.length_map] at hle
    dsimp [allUA, ua] at hle ⊢
    simp only [List.length_append] at hle
    exact hle
  have hsum_b_ge : ub f0 + ub f1 + ub f2 + ub f3 ≥ dc := by
    rw [← hdc_eq]
    let allUB := uBList inU f0 ++ uBList inU f1 ++ uBList inU f2 ++ uBList inU f3
    let witnessB : Fin 4 → Fin 32 := fun j =>
      if inU (bVar f0 j) then bVar f0 j
      else if inU (bVar f1 j) then bVar f1 j
      else if inU (bVar f2 j) then bVar f2 j
      else bVar f3 j
    have hw_col : ∀ j : Fin 4, ((witnessB j).val - 16) % 4 = j.val := by
      intro j; dsimp [witnessB]
      split; { dsimp [bVar]; omega }
      split; { dsimp [bVar]; omega }
      split; { dsimp [bVar]; omega }; { dsimp [bVar]; omega }
    have hnd_w : NoDup (dC.map witnessB) := by
      have hnd_dc : NoDup dC := noDup_filter _ noDup_finList4
      induction dC with
      | nil => trivial
      | cons j tl ih =>
        rcases hnd_dc with ⟨hjnot, htl⟩
        refine ⟨?_, ih htl⟩
        intro hm; obtain ⟨j', hj', heq⟩ := List.mem_map.mp hm
        have h1 := hw_col j'; rw [heq, hw_col j] at h1
        exact hjnot (by rw [← Fin.ext h1]; exact hj')
    have hle := noDup_sublist_le (bVar f0 f0) hnd_w (ys := allUB) (fun x hx => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      have hdc_j : dirtyCol inU j = true := (mem_filter_imp _ hj).2
      dsimp [witnessB, allUB]
      by_cases h0 : inU (bVar f0 j) = true
      · rw [if_pos h0]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (mem_filter_of inU (List.mem_map.mpr ⟨j, mem_finList j, rfl⟩) h0)))
      · rw [if_neg h0]
        by_cases h1 : inU (bVar f1 j) = true
        · rw [if_pos h1]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            (mem_filter_of inU (List.mem_map.mpr ⟨j, mem_finList j, rfl⟩) h1)))
        · rw [if_neg h1]
          by_cases h2 : inU (bVar f2 j) = true
          · rw [if_pos h2]
            exact List.mem_append_left _ (List.mem_append_right _
              (mem_filter_of inU (List.mem_map.mpr ⟨j, mem_finList j, rfl⟩) h2))
          · rw [if_neg h2]
            have h3 : inU (bVar f3 j) = true := by
              obtain ⟨k, _, huk⟩ := List.any_eq_true.mp hdc_j
              rcases k with ⟨kv, hkv⟩
              have hk4 : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 := by omega
              rcases hk4 with rfl | rfl | rfl | rfl
              · exact False.elim (h0 huk)
              · exact False.elim (h1 huk)
              · exact False.elim (h2 huk)
              · exact huk
            exact List.mem_append_right _
              (mem_filter_of inU (List.mem_map.mpr ⟨j, mem_finList j, rfl⟩) h3))
    rw [List.length_map] at hle
    dsimp [allUB, ub] at hle ⊢
    simp only [List.length_append] at hle
    exact hle
  have hpcl_sum : pcl = b2n (isCleanPanel inU f0) + b2n (isCleanPanel inU f1) +
      b2n (isCleanPanel inU f2) + b2n (isCleanPanel inU f3) := by
    have hf4 : finList 4 = [f0, f1, f2, f3] := by decide
    dsimp [pcl]; rw [hf4]
    cases isCleanPanel inU f0 <;> cases isCleanPanel inU f1 <;>
      cases isCleanPanel inU f2 <;> cases isCleanPanel inU f3 <;> rfl
  have hk_cases : ∀ k : Fin 4,
      (ua k = 0 ∧ ub k = 0 ∧ (kfPanel inU k).length = 0 ∧ b2n (isCleanPanel inU k) = 1) ∨
      (ua k > 0 ∧ ub k = 0 ∧ (kfPanel inU k).length = 4 ∧ b2n (isCleanPanel inU k) = 0) ∨
      (ua k = 0 ∧ ub k > 0 ∧ (kfPanel inU k).length = 4 ∧ b2n (isCleanPanel inU k) = 0) ∨
      (ua k > 0 ∧ ub k > 0 ∧ (kfPanel inU k).length = (4 - ua k) + (4 - ub k) ∧ b2n (isCleanPanel inU k) = 0) := by
    intro k
    have hpartA := filter_partition_length inU (fun x => !(inU x)) ((finList 4).map (fun i => aVar i k)) (fun _ _ => rfl)
    have hpartB := filter_partition_length inU (fun x => !(inU x)) ((finList 4).map (fun j => bVar k j)) (fun _ _ => rfl)
    simp only [List.length_map, length_finList] at hpartA hpartB
    change 4 = ua k + (((finList 4).map (fun i => aVar i k)).filter (fun x => !(inU x))).length at hpartA
    change 4 = ub k + (((finList 4).map (fun j => bVar k j)).filter (fun x => !(inU x))).length at hpartB
    unfold kfPanel kfAList kfBList isCleanPanel
    by_cases ha : ua k = 0 <;> by_cases hb : ub k = 0
    · left
      have h1 : ¬ ((uAList inU k).length > 0) := by change ¬ (ua k > 0); omega
      have h2 : ¬ ((uBList inU k).length > 0) := by change ¬ (ub k > 0); omega
      rw [if_neg h2, if_neg h1, b2n_decide_pos ⟨ha, hb⟩]
      exact ⟨ha, hb, rfl, rfl⟩
    · right; right; left
      have h1 : ¬ ((uAList inU k).length > 0) := by change ¬ (ua k > 0); omega
      have h2 : (uBList inU k).length > 0 := by change ub k > 0; omega
      rw [if_pos h2, if_neg h1, b2n_decide_neg (fun h => hb h.2)]
      simp only [List.append_nil]
      exact ⟨ha, h2, by omega, rfl⟩
    · right; left
      have h1 : (uAList inU k).length > 0 := by change ua k > 0; omega
      have h2 : ¬ ((uBList inU k).length > 0) := by change ¬ (ub k > 0); omega
      rw [if_neg h2, if_pos h1, b2n_decide_neg (fun h => ha h.1)]
      simp only [List.nil_append]
      exact ⟨h1, hb, by omega, rfl⟩
    · right; right; right
      have h1 : (uAList inU k).length > 0 := by change ua k > 0; omega
      have h2 : (uBList inU k).length > 0 := by change ub k > 0; omega
      rw [if_pos h2, if_pos h1, b2n_decide_neg (fun h => ha h.1), List.length_append]
      exact ⟨h1, h2, by omega, rfl⟩
  have hkf_sum : (kfVars inU).length =
      (kfPanel inU f0).length + (kfPanel inU f1).length +
      (kfPanel inU f2).length + (kfPanel inU f3).length := by
    unfold kfVars; simp [List.length_append]; omega
  exact ⟨by omega, by omega, hu_eq, hk_bounds, hsum_a_ge, hsum_b_ge, hpcl_sum, hk_cases, hkf_sum⟩

theorem cutwidth_m1_bounds (inU : Fin 32 → Bool)
    (hu12 : ((finList 32).filter inU).length = 1 ∨ ((finList 32).filter inU).length = 2) :
    let u := ((finList 32).filter inU).length
    let pcl := ((finList 4).filter (isCleanPanel inU)).length
    let cr := ((finList 4).filter (fun i => !(dirtyRow inU i))).length
    let cc := ((finList 4).filter (fun j => !(dirtyCol inU j))).length
    let B := u + (kfVars inU).length + mfpqOf pcl
    ((32 - u) - 4) + (B - 4) + (12 - cr * cc) ≥ 44 ∧
    ((32 - u) - 9) + (B - 9) + (7 - cr * cc) ≥ 34 ∧
    ((32 - u) - 16) + (B - 16) ≥ 20 := by
  obtain ⟨hcr4, hcc4, hu_eq, hk_b, hsa, hsb, hpcl, hkc, hkf_s⟩ := panel_combinatorial_identities inU
  let f0 : Fin 4 := ⟨0, by omega⟩; let f1 : Fin 4 := ⟨1, by omega⟩
  let f2 : Fin 4 := ⟨2, by omega⟩; let f3 : Fin 4 := ⟨3, by omega⟩
  have hb0 := hk_b f0; have hb1 := hk_b f1; have hb2 := hk_b f2; have hb3 := hk_b f3
  have hc0 := hkc f0; have hc1 := hkc f1; have hc2 := hkc f2; have hc3 := hkc f3
  let pcl := ((finList 4).filter (isCleanPanel inU)).length
  have hpcl_ge2 : pcl ≥ 2 := by dsimp [pcl]; omega
  have hmfpq : mfpqOf pcl = 16 := by unfold mfpqOf; rw [if_pos hpcl_ge2]
  let cr := ((finList 4).filter (fun i => !(dirtyRow inU i))).length
  have hcr_cases : cr = 0 ∨ cr = 1 ∨ cr = 2 ∨ cr = 3 ∨ cr = 4 := by dsimp [cr] at hcr4 ⊢; omega
  rw [hmfpq]
  rcases hcr_cases with hcr | hcr | hcr | hcr | hcr <;>
    (dsimp only []; rw [hcr] at *; omega)

theorem cutwidth_m12_bounds (inU : Fin 32 → Bool)
    (hu1213 : ((finList 32).filter inU).length = 12 ∨ ((finList 32).filter inU).length = 13) :
    let u := ((finList 32).filter inU).length
    let pcl := ((finList 4).filter (isCleanPanel inU)).length
    let cr := ((finList 4).filter (fun i => !(dirtyRow inU i))).length
    let cc := ((finList 4).filter (fun j => !(dirtyCol inU j))).length
    let B := u + (kfVars inU).length + mfpqOf pcl
    ((32 - u) - 1) + (B - 1) + (15 - cr * cc) ≥ 57 ∧
    ((32 - u) - 4) + (B - 4) + (12 - cr * cc) ≥ 48 := by
  obtain ⟨hcr4, hcc4, hu_eq, hk_b, hsa, hsb, hpcl, hkc, hkf_s⟩ := panel_combinatorial_identities inU
  let f0 : Fin 4 := ⟨0, by omega⟩; let f1 : Fin 4 := ⟨1, by omega⟩
  let f2 : Fin 4 := ⟨2, by omega⟩; let f3 : Fin 4 := ⟨3, by omega⟩
  have hb0 := hk_b f0; have hb1 := hk_b f1; have hb2 := hk_b f2; have hb3 := hk_b f3
  have hc0 := hkc f0; have hc1 := hkc f1; have hc2 := hkc f2; have hc3 := hkc f3
  let pcl := ((finList 4).filter (isCleanPanel inU)).length
  have hpcl_le2 : pcl ≤ 2 := by dsimp [pcl]; omega
  have hmfpq : mfpqOf pcl = 8 * pcl := by
    unfold mfpqOf
    have hp3 : pcl = 0 ∨ pcl = 1 ∨ pcl = 2 := by omega
    rcases hp3 with hp | hp | hp <;> simp [hp]
  let cr := ((finList 4).filter (fun i => !(dirtyRow inU i))).length
  have hcr_cases : cr = 0 ∨ cr = 1 ∨ cr = 2 ∨ cr = 3 ∨ cr = 4 := by dsimp [cr] at hcr4 ⊢; omega
  rw [hmfpq]
  rcases hcr_cases with hcr | hcr | hcr | hcr | hcr <;>
    (dsimp only []; rw [hcr] at *; omega)

/-- Theorem 1 (Input-Arrival Cutwidth & Dormant-Output Coupling):
    For every valid 4x4 matrix multiplication program `p`:
    - `opsReadsAbove 1 p + exitReadsAbove 1 p ≥ 57`
    - `opsReadsAbove 4 p + exitReadsAbove 4 p ≥ 48`
    - `opsReadsAbove 9 p + exitReadsAbove 9 p ≥ 34`
    - `opsReadsAbove 16 p + exitReadsAbove 16 p ≥ 20` -/
theorem tier_cutwidth_bounds (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hlen_in : p.inputs.length = 32) (hpos_in : ∀ a ∈ p.inputs, a ≥ 1) (hnd_in : NoDup p.inputs)
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    opsReadsAbove 1 p + exitReadsAbove 1 p ≥ 57 ∧
    opsReadsAbove 4 p + exitReadsAbove 4 p ≥ 48 ∧
    opsReadsAbove 9 p + exitReadsAbove 9 p ≥ 34 ∧
    opsReadsAbove 16 p + exitReadsAbove 16 p ≥ 20 := by
  -- Cut 1 (`m = 1`): gives `R_{>9} ≥ 34` and `R_{>16} ≥ 20` (and `R_{>4} ≥ 44`):
  obtain ⟨ops1_a, ops2_a, heq_a, hu_a⟩ :=
    exists_stopping_cut hlen_in hnd_in hrun hcol 1 (by omega) (by omega)
  have hrun_a := hrun; rw [heq_a] at hrun_a
  obtain ⟨memTau_a, costTau_a, hrun1_a, hrun2_a⟩ := runOps_append ops1_a ops2_a hrun_a
  have hgen_a := cut_live_and_dormant_bounds hlen_in hpos_in hnd_in heq_a hrun1_a hrun2_a hcol
  obtain ⟨_, hr9_a, hr16_a⟩ := cutwidth_m1_bounds _ hu_a
  have h9 := hgen_a 9
  have h16 := hgen_a 16
  -- Cut 2 (`m = 12`): gives `R_{>1} ≥ 57` and `R_{>4} ≥ 48`:
  obtain ⟨ops1_b, ops2_b, heq_b, hu_b⟩ :=
    exists_stopping_cut hlen_in hnd_in hrun hcol 12 (by omega) (by omega)
  have hrun_b := hrun; rw [heq_b] at hrun_b
  obtain ⟨memTau_b, costTau_b, hrun1_b, hrun2_b⟩ := runOps_append ops1_b ops2_b hrun_b
  have hgen_b := cut_live_and_dormant_bounds hlen_in hpos_in hnd_in heq_b hrun1_b hrun2_b hcol
  obtain ⟨hr1_b, hr4_b⟩ := cutwidth_m12_bounds _ hu_b
  have h1 := hgen_b 1
  have h4 := hgen_b 4
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Master Unconditional Lower Bound (`p.cost ≥ 374`):
    `3 * p.cost ≥ 1121` (`since 3 * 373 = 1119 < 1121`). -/
theorem matmul4x4_cost_ge_374 (p : Program) (hv : ValidMatmul4x4 p) :
    p.cost ≥ 374 := by
  obtain ⟨hlen_in, hpos_in, hnd_in, finalMem, opsCost, hrun, hcol⟩ := unpack_valid p hv
  let initMem := List.zip p.inputs (symbolicInputs 4)
  have hops_pos := runOps_srcs_pos p.ops hrun
  obtain ⟨hlen_out, hpos_out, hnd_out⟩ := noDup_outputs_of_valid hcol
  obtain ⟨_, _, hnth_out⟩ := collectOutputs_props p.outputs hcol
  have htier := cost_ge_tier_sum p hops_pos hpos_out
  -- Exit bounds at S = 0, 1, 4:
  have hex0 : exitReadsAbove 0 p ≥ 16 := by
    have := countGt_ge_sub 0 p.outputs hpos_out hnd_out
    unfold exitReadsAbove; rw [hlen_out] at this; omega
  have hex1 : exitReadsAbove 1 p ≥ 15 := by
    have := countGt_ge_sub 1 p.outputs hpos_out hnd_out
    unfold exitReadsAbove; rw [hlen_out] at this; omega
  have hex4 : exitReadsAbove 4 p ≥ 12 := by
    have := countGt_ge_sub 4 p.outputs hpos_out hnd_out
    unfold exitReadsAbove; rw [hlen_out] at this; omega
  -- Disjoint splits at S = 0, 1, 4, 25:
  have hsplit0 := opsReadsAbove_0_eq_three_split p.ops hrun
  have hsplit1 := opsReadsAbove_eq_two_split 1 p.ops hrun
  have hsplit4 := opsReadsAbove_eq_two_split 4 p.ops hrun
  have hsplit25 := opsReadsAbove_eq_two_split 25 p.ops hrun
  -- QZero non-mul + mul bounds:
  have hqz_sp0 := traceQZero_eq_nonMul_add_mul 0 p.ops initMem
  have hqz_sp1 := traceQZero_eq_nonMul_add_mul 1 p.ops initMem
  have hqz_sp4 := traceQZero_eq_nonMul_add_mul 4 p.ops initMem
  have hnm04 := traceNonMulQZero_mono (show 0 ≤ 4 by omega) p.ops initMem
  have hnm14 := traceNonMulQZero_mono (show 1 ≤ 4 by omega) p.ops initMem
  have h30_ess := essMulWedges_len_ge_30 p hrun hcol
  obtain ⟨hm0, hm1⟩ := traceMulQZero_0_and_1_ge_ess p.ops initMem finalMem 0 opsCost p.outputs hrun
    (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1)
  have h112 := four_nonMul_add_mul_4_ge_112 p hlen_in hpos_in hnd_in hrun hcol
  have hqz25 := traceQZeroAbove_ge_sub 25 p hrun hcol
  -- QNonZero bounds at S = 0, 1:
  have hlow0 := traceLowQAbove_0_ge_30 p hrun hcol
  have hqnz1 := traceQNonZero_1_ge_31 p hrun hcol
  obtain ⟨hvlog, hfin_seen, _, hhi0_ge⟩ :=
    buildCreations_props p.ops initMem finalMem 0 opsCost [] hrun
      (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1)
      (fun a v hm hh3 => False.elim (hh3 (by
        rw [(initMem_validDeg_and_qZero p.inputs a v hm).2]
        exact imDimLe_mono (by omega) imDimLe_zero)))
  simp only [List.nil_append] at hfin_seen
  have hcout_in_recs : ∀ q ∈ cOutList, q ∈ (buildCreations initMem [] p.ops).map CreationRec.q := by
    intro q hq
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hq
    have hidx : idx.val < p.outputs.length := by rw [hlen_out]; exact idx.isLt
    have hm := hnth_out idx.val hidx
    have hq_eq : qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val) = cOutIdx idx := by
      have : idx.val = 4 * (idx.val / 4) + idx.val % 4 := by omega
      conv => lhs; rw [this]
      exact qOfPoly_expected ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩
    have hh3 : isH3 (qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val)) := by
      intro hd2
      have hom_eq : omegaMask (pow2 idx.val) = cOutIdx idx := by
        unfold omegaMask
        rw [comb_pow2 quadXorMod cOutList idx.val (by rw [cOutList_len]; exact idx.isLt)]
        exact nthDef_finList_map qZero cOutIdx idx
      rw [hq_eq, ← hom_eq] at hd2
      exact omegaMask_not_imDimLe_7 (pow2_strict_mono idx.isLt) (pow2_pos idx.val) (imDimLe_mono (by omega) hd2)
    rw [← hq_eq]
    exact hfin_seen _ _ hm hh3
  obtain ⟨_, hhigh_32⟩ := creation_hierarchy_bounds (buildCreations initMem [] p.ops) hvlog hcout_in_recs
  -- Input-Arrival Cutwidth & Dormant-Output Coupling bounds at S = 4, 9, 16:
  obtain ⟨_, hcut4, hcut9, hcut16⟩ := tier_cutwidth_bounds p hlen_in hpos_in hnd_in hrun hcol
  unfold opsReadsAbove at htier hcut4 hcut9 hcut16
  dsimp only [initMem] at *
  omega

end Matmul4x4.Proofs.Cutwidth

