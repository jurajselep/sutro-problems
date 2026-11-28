/-
  Wave 4.5 Clean `m = 1` (`u ∈ {1, 2}`) Input-Arrival Cutwidth Bounds (`LB ≥ 378`):
  1. Stopping Time `τ` (`exists_unread_m1_split`):
     Since `unreadIdxs p.inputs []` has length `32`, `unreadIdxs p.inputs p.ops` has length `0`
     (by `FourUse.input_4read_amplification`), and each instruction shrinks `unreadIdxs` by `≤ 2`,
     there exists `p.ops = ops1 ++ ops2` where `U_tau := unreadIdxs p.inputs ops1` has `u ∈ {1, 2}`.
  2. Prefix + Suffix + Exit Read Decomposition (`NO untouchedOuts split needed`):
     - Prefix (`ops1`): `countGt S (allSrcs ops1) ≥ (32 - u) - S`.
     - Suffix (`ops2`) + Exit (`p.outputs`): defining `liveTau := dedupNat (liveAt ops2 p.outputs)`,
       every `a ∈ liveTau` appears in `allSrcs ops2 ++ p.outputs`, yielding
       `countGt S (allSrcs ops2) + exitReadsAbove S p ≥ liveTau.length - S`.
  3. Clean 2-Panel Projection + `LoomisWhitney` Echelon Rank-Nullity (`liveTau.length ≥ u + 20`):
     - Unread variable isolation at `memTau` shows `U_addrs ⊆ liveTau` and `noVar u*` on `liveRest`
       (`liveTau.length ≥ u + liveRest.length`).
     - Computable 1,024-case selector picks 2 clean panels `k1 ≠ k2` disjoint from `U_tau` and
       4 pairwise-distinct forced neighbors `f_0..f_3 ∉ U_tau` outside `{k1, k2}`.
     - Hybrid `(projQ k1 k2, maskNoU u0 u1)` rank-nullity echelon on `H = liveRest.length` gives
       `k_ker + q_eff = H`, `4 + d_clean ≤ k_ker`, and 2-panel Loomis-Whitney `16 ≤ d_clean + q_eff`,
       forcing `H ≥ 20` and `liveTau.length ≥ u + 20`.
  4. Tier Cutwidth Inequalities (`+9` points on top of `369` -> `378`):
     - `opsReadsAbove 4 p + exitReadsAbove 4 p ≥ 44`
     - `opsReadsAbove 9 p + exitReadsAbove 9 p ≥ 34`
     - `opsReadsAbove 16 p + exitReadsAbove 16 p ≥ 20`
-/
import Matmul4x4.Locked.Spec
import Matmul4x4.Proofs.Pigeonhole
import Matmul4x4.Proofs.TierDecomp
import Matmul4x4.Proofs.Algebra
import Matmul4x4.Proofs.SpaceTime
import Matmul4x4.Proofs.FourUse
import Matmul4x4.Proofs.LoomisWhitney

namespace Matmul4x4.Proofs.CutwidthM1

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Matmul4x4.Proofs.LoomisWhitney

/-! ### Part 0: Computable Clean-Panel & Forced-Neighbor Selector (Before `open Classical`) -/

def panelNat (x : Nat) : Nat :=
  if x < 16 then x % 4 else (x - 16) / 4

def panelOf (x : Fin 32) : Fin 4 :=
  ⟨panelNat x.val, by unfold panelNat; split <;> omega⟩

def inClean12 (k1 k2 : Fin 4) (c : Fin 32) : Bool :=
  (panelOf c == k1) || (panelOf c == k2)

def cleanVec (k1 k2 : Fin 4) (w : LinVec) : LinVec :=
  fun c => if inClean12 k1 k2 c then w c else false

def projQ (k1 k2 : Fin 4) (q : QuadForm) : QuadForm :=
  fun a b => if inClean12 k1 k2 a && inClean12 k1 k2 b then q a b else false

def maskNoU (u0 u1 : Fin 32) (w : LinVec) : LinVec :=
  fun c => if (c == u0) || (c == u1) then false else w c

def isUnitIota (idx : Fin 16) (us f : Fin 32) : Bool :=
  if us.val < 16 then
    (us.val / 4 == idx.val / 4) && (f.val == 16 + 4 * (us.val % 4) + idx.val % 4)
  else
    ((us.val - 16) % 4 == idx.val % 4) && (f.val == 4 * (idx.val / 4) + (us.val - 16) / 4)

private theorem cOutIdx_has_partner_all :
    (finList 32).all (fun u =>
      (finList 16).any (fun idx =>
        (finList 32).any (fun x => cOutIdx idx u x))) = true := by
  decide

theorem cOutIdx_has_partner (u : Fin 32) :
    ∃ (idx : Fin 16) (x : Fin 32), cOutIdx idx u x = true := by
  have hu := forall_fin_of_all _ cOutIdx_has_partner_all u
  obtain ⟨idx, hidx⟩ := exists_fin_of_any _ hu
  obtain ⟨x, hx⟩ := exists_fin_of_any _ hidx
  exact ⟨idx, x, hx⟩

private theorem cOutIdx_unit_lo_all :
    (finList 16).all (fun idx =>
      (finList 4).all (fun k =>
        (finList 32).all (fun v =>
          cOutIdx idx ⟨4 * (idx.val / 4) + k.val, by omega⟩ v ==
          (v == (⟨16 + 4 * k.val + idx.val % 4, by omega⟩ : Fin 32))))) = true := by
  decide

private theorem cOutIdx_unit_hi_all :
    (finList 16).all (fun idx =>
      (finList 4).all (fun k =>
        (finList 32).all (fun v =>
          cOutIdx idx ⟨16 + 4 * k.val + idx.val % 4, by omega⟩ v ==
          (v == (⟨4 * (idx.val / 4) + k.val, by omega⟩ : Fin 32))))) = true := by
  decide

theorem iota_eq_unitVec_of_isUnitIota {idx : Fin 16} {us f : Fin 32}
    (h : isUnitIota idx us f = true) :
    iota (cOutIdx idx) us = unitVec f := by
  unfold isUnitIota at h
  by_cases hlo : us.val < 16
  · let k : Fin 4 := ⟨us.val % 4, Nat.mod_lt _ (by decide)⟩
    let us' : Fin 32 := ⟨4 * (idx.val / 4) + k.val, by have := idx.isLt; have := k.isLt; clear h hlo; omega⟩
    let f' : Fin 32 := ⟨16 + 4 * k.val + idx.val % 4, by have := idx.isLt; have := k.isLt; clear h hlo; omega⟩
    rw [if_pos hlo] at h
    simp only [Bool.and_eq_true] at h
    have hdiv : us.val / 4 = idx.val / 4 := eq_of_beq h.1
    have hfval : f.val = 16 + 4 * (us.val % 4) + idx.val % 4 := eq_of_beq h.2
    have hus_eq : us = us' := Fin.ext (by dsimp [us', k]; omega)
    have hf_eq : f = f' := Fin.ext (by dsimp [f', k]; omega)
    rw [hus_eq, hf_eq]
    funext v
    exact eq_of_beq (forall_fin_of_all _ (forall_fin_of_all _
      (forall_fin_of_all _ cOutIdx_unit_lo_all idx) k) v)
  · let k : Fin 4 := ⟨(us.val - 16) / 4, by have := us.isLt; clear h hlo; omega⟩
    let us' : Fin 32 := ⟨16 + 4 * k.val + idx.val % 4, by have := idx.isLt; have := k.isLt; clear h hlo; omega⟩
    let f' : Fin 32 := ⟨4 * (idx.val / 4) + k.val, by have := idx.isLt; have := k.isLt; clear h hlo; omega⟩
    rw [if_neg hlo] at h
    simp only [Bool.and_eq_true] at h
    have hmod : (us.val - 16) % 4 = idx.val % 4 := eq_of_beq h.1
    have hfval : f.val = 4 * (idx.val / 4) + (us.val - 16) / 4 := eq_of_beq h.2
    have hus_eq : us = us' := Fin.ext (by dsimp [us', k]; omega)
    have hf_eq : f = f' := Fin.ext (by dsimp [f', k]; omega)
    rw [hus_eq, hf_eq]
    funext v
    exact eq_of_beq (forall_fin_of_all _ (forall_fin_of_all _
      (forall_fin_of_all _ cOutIdx_unit_hi_all idx) k) v)

def pickCleanConfig (u0 u1 : Fin 32) : Fin 4 × Fin 4 × List (Fin 32 × Fin 16 × Fin 32) :=
  let p0 := panelOf u0
  let p1 := panelOf u1
  let avail := (finList 4).filter (fun k => (k != p0) && (k != p1))
  let k1 := nthDef ⟨0, by omega⟩ avail 0
  let k2 := nthDef ⟨1, by omega⟩ avail 1
  let trs : List (Fin 32 × Fin 16 × Fin 32) :=
    if h0 : u0.val < 16 then
      let i0 := u0.val / 4
      let cands0 := (finList 4).map (fun j =>
        (⟨16 + 4 * p0.val + j.val, by omega⟩, ⟨4 * i0 + j.val, by omega⟩, u0))
      let good0 := cands0.filter (fun tr => tr.1 != u1)
      if good0.length == 4 then good0
      else
        let i' := if i0 == 0 then 1 else 0
        let j1 := (u1.val - 16) % 4
        have hi' : i' < 4 := by dsimp [i']; split <;> omega
        have hj1 : j1 < 4 := by dsimp [j1]; omega
        (⟨4 * i' + p0.val, by have := p0.isLt; omega⟩,
         ⟨4 * i' + j1, by omega⟩, u1) :: good0
    else
      let j0 := (u0.val - 16) % 4
      let cands0 := (finList 4).map (fun i =>
        (⟨4 * i.val + p0.val, by omega⟩, ⟨4 * i.val + j0, by omega⟩, u0))
      let good0 := cands0.filter (fun tr => tr.1 != u1)
      if good0.length == 4 then good0
      else
        let j' := if j0 == 0 then 1 else 0
        let i1 := (u1.val / 4) % 4
        have hj' : j' < 4 := by dsimp [j']; split <;> omega
        have hi1 : i1 < 4 := by dsimp [i1]; omega
        (⟨16 + 4 * p0.val + j', by have := p0.isLt; omega⟩,
         ⟨4 * i1 + j', by omega⟩, u1) :: good0
  (k1, k2, trs)

def validCleanConfig (u0 u1 : Fin 32) : Bool :=
  let cfg := pickCleanConfig u0 u1
  let k1 := cfg.1
  let k2 := cfg.2.1
  let trs := cfg.2.2
  (k1 != k2) &&
  !(inClean12 k1 k2 u0) &&
  !(inClean12 k1 k2 u1) &&
  (trs.length == 4) &&
  allDistinct (trs.map (fun tr => tr.1.val)) &&
  trs.all (fun tr =>
    (tr.1 != u0) &&
    (tr.1 != u1) &&
    !(inClean12 k1 k2 tr.1) &&
    ((tr.2.2 == u0) || (tr.2.2 == u1)) &&
    isUnitIota tr.2.1 tr.2.2 tr.1)

private theorem validCleanConfig_all :
    (finList 32).all (fun u0 =>
      (finList 32).all (fun u1 => validCleanConfig u0 u1)) = true := by
  decide

/-! ### Part 1: 2-Panel Exterior Loomis-Whitney Theorem (`loomis_whitney_2panel`) -/

open Classical

private theorem qAdd_zero_cw (x : QuadForm) : qAdd x qZero = x := by funext a b; exact bxor_false (x a b)
private theorem zero_qAdd_cw (x : QuadForm) : qAdd qZero x = x := by funext a b; exact false_bxor (x a b)
private theorem qAdd_self_cw (x : QuadForm) : qAdd x x = qZero := by funext a b; exact bxor_self (x a b)
private theorem vAdd_zero_cw (x : LinVec) : vAdd x vZero = x := by funext i; exact bxor_false (x i)
private theorem zero_vAdd_cw (x : LinVec) : vAdd vZero x = x := by funext i; exact false_bxor (x i)
private theorem vAdd_self_cw (x : LinVec) : vAdd x x = vZero := by funext i; exact bxor_self (x i)

private theorem qAdd_four_cw (x1 x2 y1 y2 : QuadForm) :
    qAdd (qAdd x1 x2) (qAdd y1 y2) = qAdd (qAdd x1 y1) (qAdd x2 y2) := by
  funext a b; dsimp [qAdd]; cases x1 a b <;> cases x2 a b <;> cases y1 a b <;> cases y2 a b <;> rfl

theorem noDup_fin_of_noDup_val {n : Nat} : ∀ (xs : List (Fin n)), NoDup (xs.map Fin.val) → NoDup xs
  | [], _ => trivial
  | x :: xs, ⟨hx, htl⟩ =>
    ⟨fun hm => hx (List.mem_map.mpr ⟨x, hm, rfl⟩), noDup_fin_of_noDup_val xs htl⟩

theorem pickCleanConfig_props (u0 u1 : Fin 32) :
    let cfg := pickCleanConfig u0 u1
    let k1 := cfg.1
    let k2 := cfg.2.1
    let trs := cfg.2.2
    k1 ≠ k2 ∧
    inClean12 k1 k2 u0 = false ∧
    inClean12 k1 k2 u1 = false ∧
    trs.length = 4 ∧
    NoDup (trs.map Prod.fst) ∧
    (∀ tr ∈ trs,
      tr.1 ≠ u0 ∧ tr.1 ≠ u1 ∧
      inClean12 k1 k2 tr.1 = false ∧
      (tr.2.2 = u0 ∨ tr.2.2 = u1) ∧
      iota (cOutIdx tr.2.1) tr.2.2 = unitVec tr.1) := by
  have hv := forall_fin_of_all _ (forall_fin_of_all _ validCleanConfig_all u0) u1
  unfold validCleanConfig at hv
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', beq_iff_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨hk12, hu0⟩, hu1⟩, hlen⟩, hdist⟩, hall⟩
  have hnd_val : NoDup ((pickCleanConfig u0 u1).2.2.map (fun tr => tr.1.val)) :=
    noDup_of_allDistinct hdist
  have hmap_eq : (pickCleanConfig u0 u1).2.2.map (fun tr => tr.1.val) =
      ((pickCleanConfig u0 u1).2.2.map Prod.fst).map Fin.val := by
    rw [List.map_map]; rfl
  rw [hmap_eq] at hnd_val
  refine ⟨hk12, hu0, hu1, hlen, noDup_fin_of_noDup_val _ hnd_val, ?_⟩
  intro tr htr
  rw [List.all_eq_true] at hall
  have ht := hall tr htr
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at ht
  rcases ht with ⟨⟨⟨⟨hf0, hf1⟩, hfc⟩, hus⟩, hunit⟩
  exact ⟨hf0, hf1, hfc, hus, iota_eq_unitVec_of_isUnitIota hunit⟩

theorem projQ_zero (k1 k2 : Fin 4) : projQ k1 k2 qZero = qZero := by
  funext a b; unfold projQ qZero; split <;> rfl

theorem projQ_add (k1 k2 : Fin 4) (q1 q2 : QuadForm) :
    projQ k1 k2 (qAdd q1 q2) = qAdd (projQ k1 k2 q1) (projQ k1 k2 q2) := by
  funext a b; dsimp only [projQ, qAdd]
  by_cases h : (inClean12 k1 k2 a && inClean12 k1 k2 b) = true
  · rw [if_pos h, if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, if_neg h]; rfl

theorem cleanVec_zero (k1 k2 : Fin 4) : cleanVec k1 k2 vZero = vZero := by
  funext c; unfold cleanVec vZero; split <;> rfl

theorem cleanVec_add (k1 k2 : Fin 4) (x y : LinVec) :
    cleanVec k1 k2 (vAdd x y) = vAdd (cleanVec k1 k2 x) (cleanVec k1 k2 y) := by
  funext c; dsimp only [cleanVec, vAdd]
  by_cases h : inClean12 k1 k2 c = true
  · rw [if_pos h, if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, if_neg h]; rfl

theorem projQ_wedge (k1 k2 : Fin 4) (w1 w2 : LinVec) :
    projQ k1 k2 (wedge w1 w2) = wedge (cleanVec k1 k2 w1) (cleanVec k1 k2 w2) := by
  funext a b; unfold projQ wedge cleanVec
  cases inClean12 k1 k2 a <;> cases inClean12 k1 k2 b <;> simp [bxor]

theorem cleanVec_maskNoU {k1 k2 : Fin 4} {u0 u1 : Fin 32}
    (hu0 : inClean12 k1 k2 u0 = false) (hu1 : inClean12 k1 k2 u1 = false) (w : LinVec) :
    cleanVec k1 k2 (maskNoU u0 u1 w) = cleanVec k1 k2 w := by
  funext c; dsimp only [cleanVec, maskNoU]
  by_cases hc : inClean12 k1 k2 c = true
  · rw [if_pos hc, if_pos hc]
    have hne0 : c ≠ u0 := fun he => by rw [he, hu0] at hc; cases hc
    have hne1 : c ≠ u1 := fun he => by rw [he, hu1] at hc; cases hc
    rw [beq_false_of_ne' hne0, beq_false_of_ne' hne1]; rfl
  · rw [if_neg hc, if_neg hc]

theorem maskNoU_zero (u0 u1 : Fin 32) : maskNoU u0 u1 vZero = vZero := by
  funext c; unfold maskNoU vZero; split <;> rfl

theorem maskNoU_add (u0 u1 : Fin 32) (x y : LinVec) :
    maskNoU u0 u1 (vAdd x y) = vAdd (maskNoU u0 u1 x) (maskNoU u0 u1 y) := by
  funext c; dsimp only [maskNoU, vAdd]
  by_cases h : ((c == u0) || (c == u1)) = true
  · rw [if_pos h, if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h, if_neg h]

theorem maskNoU_vScale (u0 u1 : Fin 32) (b : Bool) (w : LinVec) :
    maskNoU u0 u1 (vScale b w) = vScale b (maskNoU u0 u1 w) := by
  funext c; dsimp only [maskNoU, vScale]
  by_cases h : ((c == u0) || (c == u1)) = true
  · rw [if_pos h, if_pos h, Bool.and_false]
  · rw [if_neg h, if_neg h]

theorem maskNoU_unitVec {u0 u1 f : Fin 32} (hf0 : f ≠ u0) (hf1 : f ≠ u1) :
    maskNoU u0 u1 (unitVec f) = unitVec f := by
  funext c; unfold maskNoU unitVec
  by_cases hc : ((c == u0) || (c == u1)) = true
  · rw [if_pos hc]
    simp only [Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with rfl | rfl
    · exact (beq_false_of_ne' (Ne.symm hf0)).symm
    · exact (beq_false_of_ne' (Ne.symm hf1)).symm
  · rw [if_neg hc]

theorem projQ_comb (k1 k2 : Fin 4) (qs : List QuadForm) (y : Nat) :
    comb quadXorMod (qs.map (projQ k1 k2)) y = projQ k1 k2 (comb quadXorMod qs y) := by
  induction qs generalizing y with
  | nil => symm; exact projQ_zero k1 k2
  | cons q tl ih =>
    simp only [List.map_cons, comb]
    rw [ih (y / 2)]
    by_cases hy : (y % 2 == 1) = true
    · rw [if_pos hy, if_pos hy]; symm; exact projQ_add k1 k2 q _
    · rw [if_neg hy, if_neg hy]

theorem inClean12_of_panel_eq {k1 k2 k : Fin 4} (hk : k = k1 ∨ k = k2) {c : Fin 32}
    (hp : panelOf c = k) : inClean12 k1 k2 c = true := by
  unfold inClean12; rw [hp]
  rcases hk with rfl | rfl
  · simp
  · simp

theorem iota_projQ_comb_col {k1 k2 k : Fin 4} (hk : k = k1 ∨ k = k2)
    (outs : List (Fin 16)) (y : Nat) (j : Fin 4) :
    iota (projQ k1 k2 (comb quadXorMod (outs.map cOutIdx) y)) ⟨16 + 4 * k.val + j.val, by omega⟩ =
    colEmbed (fun i => matOfQuadNat (comb quadXorMod (outs.map cOutIdx) y) i j.val) k := by
  let r : Fin 32 := ⟨16 + 4 * k.val + j.val, by omega⟩
  have hpr : panelOf r = k := by
    apply Fin.ext; dsimp [r, panelOf, panelNat]
    rw [if_neg (by omega)]; omega
  have hcr : inClean12 k1 k2 r = true := inClean12_of_panel_eq hk hpr
  have hbase := iota_comb_outs_col outs y k j
  funext c
  change projQ k1 k2 _ r c = _
  unfold projQ
  rw [hcr, Bool.true_and]
  have hc_base := congrFun hbase c
  change (if inClean12 k1 k2 c then iota (comb quadXorMod (outs.map cOutIdx) y) r c else false) = _
  rw [hc_base]
  by_cases hcc : inClean12 k1 k2 c = true
  · rw [if_pos hcc]
  · rw [if_neg hcc]
    unfold colEmbed
    by_cases hlt : c.val < 16
    · rw [if_pos hlt]
      have hpc : panelOf c ≠ k := fun he => hcc (inClean12_of_panel_eq hk he)
      have hmod_ne : c.val % 4 ≠ k.val := by
        intro he; apply hpc; apply Fin.ext; dsimp [panelOf, panelNat]; rw [if_pos hlt]; exact he
      rw [beq_false_of_ne' hmod_ne, Bool.false_and]
    · rw [if_neg hlt]

theorem iota_projQ_comb_row {k1 k2 k : Fin 4} (hk : k = k1 ∨ k = k2)
    (outs : List (Fin 16)) (y : Nat) (i : Fin 4) :
    iota (projQ k1 k2 (comb quadXorMod (outs.map cOutIdx) y)) ⟨4 * i.val + k.val, by omega⟩ =
    rowEmbed (fun j => matOfQuadNat (comb quadXorMod (outs.map cOutIdx) y) i.val j) k := by
  let r : Fin 32 := ⟨4 * i.val + k.val, by omega⟩
  have hpr : panelOf r = k := by
    apply Fin.ext; dsimp [r, panelOf, panelNat]
    rw [if_pos (by omega)]; omega
  have hcr : inClean12 k1 k2 r = true := inClean12_of_panel_eq hk hpr
  have hbase := iota_comb_outs_row outs y k i
  funext c
  change projQ k1 k2 _ r c = _
  unfold projQ
  rw [hcr, Bool.true_and]
  have hc_base := congrFun hbase c
  change (if inClean12 k1 k2 c then iota (comb quadXorMod (outs.map cOutIdx) y) r c else false) = _
  rw [hc_base]
  by_cases hcc : inClean12 k1 k2 c = true
  · rw [if_pos hcc]
  · rw [if_neg hcc]
    unfold rowEmbed
    by_cases hge : 16 ≤ c.val
    · rw [if_pos hge]
      have hpc : panelOf c ≠ k := fun he => hcc (inClean12_of_panel_eq hk he)
      have hdiv_ne : (c.val - 16) / 4 ≠ k.val := by
        intro he; apply hpc; apply Fin.ext; dsimp [panelOf, panelNat]; rw [if_neg (by omega)]; exact he
      rw [beq_false_of_ne' hdiv_ne, Bool.false_and]
    · rw [if_neg hge]

def expand2 {α β : Type} (k1 k2 : Fin 4) (f : α → Fin 4 → β) : List α → List β
  | [] => []
  | x :: xs => f x k1 :: f x k2 :: expand2 k1 k2 f xs

theorem expand2_len {α β : Type} (k1 k2 : Fin 4) (f : α → Fin 4 → β) (xs : List α) :
    (expand2 k1 k2 f xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp only [expand2, List.length_cons, ih]; omega

theorem expand2_mem {α β : Type} (k1 k2 : Fin 4) (f : α → Fin 4 → β) {xs : List α} {y : β}
    (hy : y ∈ expand2 k1 k2 f xs) : ∃ x ∈ xs, ∃ k : Fin 4, (k = k1 ∨ k = k2) ∧ y = f x k := by
  induction xs with
  | nil => cases hy
  | cons x xs ih =>
    simp only [expand2, List.mem_cons] at hy
    rcases hy with rfl | rfl | hrest
    · exact ⟨x, List.Mem.head _, k1, Or.inl rfl, rfl⟩
    · exact ⟨x, List.Mem.head _, k2, Or.inr rfl, rfl⟩
    · obtain ⟨x', hx', k, hk, rfl⟩ := ih hrest
      exact ⟨x', List.Mem.tail _ hx', k, hk, rfl⟩

theorem nthDef_expand2 {α β : Type} (da : α) (db : β) (k1 k2 : Fin 4) (f : α → Fin 4 → β) (xs : List α) :
    ∀ s, s < 2 * xs.length →
      nthDef db (expand2 k1 k2 f xs) s =
      f (nthDef da xs (s / 2)) (if s % 2 == 0 then k1 else k2) := by
  induction xs with
  | nil => intro s hs; simp at hs
  | cons x xs ih =>
    intro s hs
    simp only [List.length_cons] at hs
    by_cases hs2 : s < 2
    · have hcases : s = 0 ∨ s = 1 := by omega
      rcases hcases with rfl | rfl <;> rfl
    · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 2 := ⟨s - 2, by omega⟩
      have hs' : s' < 2 * xs.length := by omega
      have hdiv : (s' + 2) / 2 = s' / 2 + 1 := by omega
      have hmod : (s' + 2) % 2 = s' % 2 := by omega
      have hnth : nthDef db (expand2 k1 k2 f (x :: xs)) (s' + 2) = nthDef db (expand2 k1 k2 f xs) s' := rfl
      rw [hnth, ih s' hs', hdiv, hmod]
      rfl

theorem nthDef_append_left_cw {α : Type} (d : α) (xs ys : List α) (i : Nat)
    (hi : i < xs.length) : nthDef d (xs ++ ys) i = nthDef d xs i := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons _ xtl ih =>
    cases i with
    | zero => rfl
    | succ i' => simp only [List.length_cons] at hi; exact ih i' (by omega)

theorem nthDef_append_right_cw {α : Type} (d : α) (xs ys : List α) (i : Nat)
    (hi : xs.length ≤ i) : nthDef d (xs ++ ys) i = nthDef d ys (i - xs.length) := by
  induction xs generalizing i with
  | nil => simp
  | cons _ xtl ih =>
    cases i with
    | zero => simp at hi
    | succ i' =>
      simp only [List.length_cons, List.cons_append, nthDef_succ] at hi ⊢
      have hsub : i' + 1 - (xtl.length + 1) = i' - xtl.length := by omega
      rw [hsub, ih i' (by omega)]

/-- 2-Panel Exterior Loomis-Whitney Theorem on `{k1, k2}` (`k1 ≠ k2`):
    If all 16 projected outputs `projQ k1 k2 (cOutIdx idx)` modulo `Span(qs)` have `ImInSpan gs`,
    then `∃ a b ≤ 4, 16 ≤ qs.length + a * b ∧ 2 * a + 2 * b ≤ gs.length`, forcing `16 ≤ gs.length + qs.length`. -/
theorem loomis_whitney_2panel (k1 k2 : Fin 4) (hk12 : k1 ≠ k2)
    (qs : List QuadForm) (gs : List LinVec)
    (him : ∀ idx : Fin 16, ∃ q_ext, InSpan quadXorMod qs q_ext ∧
      ImInSpan gs (qAdd (projQ k1 k2 (cOutIdx idx)) q_ext)) :
    16 ≤ gs.length + qs.length := by
  let outs := finList 16
  have hnd : NoDup outs := noDup_finList 16
  let c := outs.length
  have hc16 : c = 16 := length_finList 16
  let q_len := qs.length
  have hex_mask : ∀ r, r < c → ∃ m, m < pow2 q_len ∧
      ImInSpan gs (qAdd (projQ k1 k2 (cOutIdx (nthDef ⟨0, by omega⟩ outs r))) (comb quadXorMod qs m)) := by
    intro r hr
    obtain ⟨q_ext, ⟨m, hmlt, hmeq⟩, him_r⟩ := him (nthDef ⟨0, by omega⟩ outs r)
    exact ⟨m, hmlt, by rw [hmeq]; exact him_r⟩
  let ms : List Nat := (List.range c).map (fun r =>
    if hr : r < c then Classical.choose (hex_mask r hr) else 0)
  have hms_len : ms.length = c := by simp [ms]
  have hms_lt : ∀ m ∈ ms, m < pow2 q_len := by
    intro m hm
    rw [List.mem_map] at hm
    obtain ⟨r, hr_mem, rfl⟩ := hm
    rw [List.mem_range] at hr_mem
    rw [dif_pos hr_mem]
    exact (Classical.choose_spec (hex_mask r hr_mem)).1
  have hcomb_im : ∀ y : Nat,
      ImInSpan gs (qAdd (projQ k1 k2 (comb quadXorMod (outs.map cOutIdx) y))
                        (comb quadXorMod qs (combMaskXor q_len ms y))) := by
    intro y
    rw [← projQ_comb k1 k2 (outs.map cOutIdx) y, List.map_map, comb_combMaskXor qs ms y]
    let fOut : Fin 16 → QuadForm := projQ k1 k2 ∘ cOutIdx
    change ImInSpan gs (qAdd (comb quadXorMod (outs.map fOut) y)
                             (comb quadXorMod (ms.map (comb quadXorMod qs)) y))
    suffices ∀ (k : Nat) (os : List (Fin 16)) (μs : List Nat) (z : Nat),
        os.length = k → μs.length = k →
        (∀ r < k, ImInSpan gs (qAdd (fOut (nthDef ⟨0, by omega⟩ os r))
                                    (comb quadXorMod qs (nthDef 0 μs r)))) →
        ImInSpan gs (qAdd (comb quadXorMod (os.map fOut) z)
                          (comb quadXorMod (μs.map (comb quadXorMod qs)) z)) by
      apply this c outs ms y rfl hms_len
      intro r hr
      have hnth_ms : nthDef 0 ms r = Classical.choose (hex_mask r hr) := by
        suffices ∀ (n : Nat) (f : Nat → Nat) (i : Nat), i < n → nthDef 0 ((List.range n).map f) i = f i by
          rw [this c _ r hr, dif_pos hr]
        intro n f i hi
        induction n generalizing i with
        | zero => omega
        | succ n ihn =>
          rw [List.range_succ, List.map_append]
          by_cases hin : i < n
          · rw [nthDef_append_left_cw 0 _ _ i (by simp [hin]), ihn i hin]
          · have hieq : i = n := by omega
            rw [hieq]
            have hlen_r : ((List.range n).map f).length = n := by simp
            rw [nthDef_append_right_cw 0 _ _ n (by simp), hlen_r, Nat.sub_self]; rfl
      rw [hnth_ms]
      exact (Classical.choose_spec (hex_mask r hr)).2
    intro k
    induction k with
    | zero =>
      intro os μs z hos hμs _
      cases os with | nil => _ | cons _ _ => simp at hos
      cases μs with | nil => _ | cons _ _ => simp at hμs
      intro r; exact inSpan_zero linXorMod gs
    | succ k ihk =>
      intro os μs z hos hμs hall
      cases os with | nil => simp at hos | cons o0 otl =>
      cases μs with | nil => simp at hμs | cons μ0 μtl =>
      simp only [List.length_cons] at hos hμs
      have h0 := hall 0 (by omega)
      simp only [nthDef_zero] at h0
      have htl := ihk otl μtl (z / 2) (by omega) (by omega) (fun r hr => by
        simpa using hall (r + 1) (by omega))
      simp only [List.map_cons, comb]
      by_cases hz : (z % 2 == 1) = true
      · rw [if_pos hz, if_pos hz]
        change ImInSpan gs (qAdd (qAdd (fOut o0) (comb quadXorMod (otl.map fOut) (z / 2)))
                                 (qAdd (comb quadXorMod qs μ0) (comb quadXorMod (μtl.map (comb quadXorMod qs)) (z / 2))))
        rw [qAdd_four_cw]
        exact imInSpan_qAdd h0 htl
      · rw [if_neg hz, if_neg hz]; exact htl
  have hker_im : ∀ y, combMaskXor q_len ms y = 0 →
      ImInSpan gs (projQ k1 k2 (comb quadXorMod (outs.map cOutIdx) y)) := by
    intro y hy0
    have h := hcomb_im y
    rw [hy0, comb_zero] at h
    change ImInSpan gs (qAdd _ qZero) at h
    rw [qAdd_zero_cw] at h
    exact h
  let P_col : NatVec → Prop := fun u =>
    ∃ y, y < pow2 c ∧ combMaskXor q_len ms y = 0 ∧
      ∃ j : Fin 4, u = fun i => matOfQuadNat (comb quadXorMod (outs.map cOutIdx) y) i j.val
  let P_row : NatVec → Prop := fun v =>
    ∃ y, y < pow2 c ∧ combMaskXor q_len ms y = 0 ∧
      ∃ i : Fin 4, v = fun j => matOfQuadNat (comb quadXorMod (outs.map cOutIdx) y) i.val j
  have hPc_supp : ∀ u, P_col u → SuppLt 4 u := by
    rintro _ ⟨_, _, _, _, rfl⟩ i hi
    dsimp only [matOfQuadNat]; rw [if_neg (by omega)]
  have hPr_supp : ∀ v, P_row v → SuppLt 4 v := by
    rintro _ ⟨_, _, _, _, rfl⟩ j hj
    dsimp only [matOfQuadNat]; rw [if_neg (by omega)]
  obtain ⟨hd_col, hQ_col, hsp_col⟩ := buildEchelon_props 4 P_col hPc_supp
  obtain ⟨hd_row, hQ_row, hsp_row⟩ := buildEchelon_props 4 P_row hPr_supp
  let colPivs := (extendEchelon 4 P_col 4 [] []).1
  let colBasis := (extendEchelon 4 P_col 4 [] []).2
  let rowPivs := (extendEchelon 4 P_row 4 [] []).1
  let rowBasis := (extendEchelon 4 P_row 4 [] []).2
  change IsDiagBasis 4 colPivs colBasis at hd_col
  change IsDiagBasis 4 rowPivs rowBasis at hd_row
  let a := colBasis.length
  let b := rowBasis.length
  have ha4 : a ≤ 4 := by dsimp only [a]; rw [← hd_col.1]; exact noDup_lt_len_le 4 hd_col.2.1 hd_col.2.2.1
  have hb4 : b ≤ 4 := by dsimp only [b]; rw [← hd_row.1]; exact noDup_lt_len_le 4 hd_row.2.1 hd_row.2.2.1
  have hcol_gs : ∀ u ∈ colBasis, ∀ k : Fin 4, (k = k1 ∨ k = k2) → InSpan linXorMod gs (colEmbed u k) := by
    apply hQ_col (fun u => ∀ k : Fin 4, (k = k1 ∨ k = k2) → InSpan linXorMod gs (colEmbed u k))
    · intro k _; rw [colEmbed_zero]; exact inSpan_zero linXorMod gs
    · intro x y hx hy k hk; rw [colEmbed_add]; exact inSpan_add linXorMod gs (hx k hk) (hy k hk)
    · rintro _ ⟨y, _, hy0, j, rfl⟩ k hk
      rw [← iota_projQ_comb_col hk outs y j]
      exact hker_im y hy0 _
  have hrow_gs : ∀ v ∈ rowBasis, ∀ k : Fin 4, (k = k1 ∨ k = k2) → InSpan linXorMod gs (rowEmbed v k) := by
    apply hQ_row (fun v => ∀ k : Fin 4, (k = k1 ∨ k = k2) → InSpan linXorMod gs (rowEmbed v k))
    · intro k _; rw [rowEmbed_zero]; exact inSpan_zero linXorMod gs
    · intro x y hx hy k hk; rw [rowEmbed_add]; exact inSpan_add linXorMod gs (hx k hk) (hy k hk)
    · rintro _ ⟨y, _, hy0, i, rfl⟩ k hk
      rw [← iota_projQ_comb_row hk outs y i]
      exact hker_im y hy0 _
  let lwVecs : List LinVec := expand2 k1 k2 colEmbed colBasis ++ expand2 k1 k2 rowEmbed rowBasis
  let lwCoords : List Nat :=
    expand2 k1 k2 (fun p k => 4 * p + k.val) colPivs ++
    expand2 k1 k2 (fun p k => 16 + 4 * k.val + p) rowPivs
  have hlen_lw : lwVecs.length = 2 * a + 2 * b := by
    simp [lwVecs, expand2_len, a, b]
  have hcc_len : (expand2 k1 k2 (fun p k => 4 * p + k.val) colPivs).length = 2 * a := by
    rw [expand2_len, hd_col.1]
  have hcoords_lt32 : ∀ t, t < 2 * a + 2 * b → nthDef 0 lwCoords t < 32 := by
    intro t ht
    by_cases ht1 : t < 2 * a
    · rw [nthDef_append_left_cw 0 _ _ t (by rw [hcc_len]; exact ht1),
          nthDef_expand2 0 0 k1 k2 _ colPivs t (by rw [hd_col.1]; exact ht1)]
      have hp_lt : nthDef 0 colPivs (t / 2) < 4 :=
        hd_col.2.2.1 _ (nthDef_mem 0 colPivs (t / 2) (by rw [hd_col.1]; omega))
      have hk_lt : (if t % 2 == 0 then k1 else k2).val < 4 := (if t % 2 == 0 then k1 else k2).isLt
      omega
    · rw [nthDef_append_right_cw 0 _ _ t (by rw [hcc_len]; omega), hcc_len,
          nthDef_expand2 0 0 k1 k2 _ rowPivs (t - 2 * a) (by rw [hd_row.1]; omega)]
      have hp_lt : nthDef 0 rowPivs ((t - 2 * a) / 2) < 4 :=
        hd_row.2.2.1 _ (nthDef_mem 0 rowPivs ((t - 2 * a) / 2) (by rw [hd_row.1]; omega))
      have hk_lt : (if (t - 2 * a) % 2 == 0 then k1 else k2).val < 4 :=
        (if (t - 2 * a) % 2 == 0 then k1 else k2).isLt
      omega
  let evalLW2 (t : Nat) (v : LinVec) : Bool :=
    if ht : t < 2 * a + 2 * b then v ⟨nthDef 0 lwCoords t, hcoords_lt32 t ht⟩ else false
  have hk_sel_eq : ∀ r1 r2 : Nat,
      ((if r1 % 2 == 0 then k1 else k2).val == (if r2 % 2 == 0 then k1 else k2).val) =
      (r1 % 2 == r2 % 2) := by
    intro r1 r2
    have hne_val : k1.val ≠ k2.val := fun hv => hk12 (Fin.ext hv)
    by_cases h1 : r1 % 2 = 0 <;> by_cases h2 : r2 % 2 = 0
    · simp [h1, h2]
    · have h2' : r2 % 2 = 1 := by omega
      simp [h1, h2', beq_false_of_ne' hne_val]
    · have h1' : r1 % 2 = 1 := by omega
      simp [h1', h2, beq_false_of_ne' (Ne.symm hne_val)]
    · have h1' : r1 % 2 = 1 := by omega
      have h2' : r2 % 2 = 1 := by omega
      simp [h1', h2']
  have hpiv_lw2 : ∀ s t, s < lwVecs.length → t < lwVecs.length →
      evalLW2 t (nthDef vZero lwVecs s) = (s == t) := by
    intro s t hs ht
    rw [hlen_lw] at hs ht
    dsimp only [evalLW2]; rw [dif_pos ht]
    have hvc_len : (expand2 k1 k2 colEmbed colBasis).length = 2 * a := expand2_len _ _ _ _
    by_cases hs1 : s < 2 * a
    · rw [nthDef_append_left_cw vZero _ _ s (by rw [hvc_len]; exact hs1),
          nthDef_expand2 nvZero vZero k1 k2 colEmbed colBasis s hs1]
      by_cases ht1 : t < 2 * a
      · let kt := if t % 2 == 0 then k1 else k2
        have hkt_lt : kt.val < 4 := kt.isLt
        have hc_eq : nthDef 0 lwCoords t = 4 * nthDef 0 colPivs (t / 2) + kt.val := by
          rw [nthDef_append_left_cw 0 _ _ t (by rw [hcc_len]; exact ht1),
              nthDef_expand2 0 0 k1 k2 _ colPivs t (by rw [hd_col.1]; exact ht1)]
        have hp_lt : nthDef 0 colPivs (t / 2) < 4 :=
          hd_col.2.2.1 _ (nthDef_mem 0 colPivs (t / 2) (by rw [hd_col.1]; omega))
        dsimp only [colEmbed]
        rw [if_pos (by omega)]
        have hmod_c : (nthDef 0 lwCoords t) % 4 = kt.val := by rw [hc_eq]; omega
        have hdiv_c : (nthDef 0 lwCoords t) / 4 = nthDef 0 colPivs (t / 2) := by rw [hc_eq]; omega
        rw [hmod_c, hdiv_c, hd_col.2.2.2.2 (s / 2) (t / 2) (by omega) (by omega)]
        dsimp only [kt]
        rw [hk_sel_eq t s]
        by_cases hst : s = t
        · subst hst; simp
        · rw [beq_false_of_ne' hst]
          cases h1 : (t % 2 == s % 2)
          · rfl
          · cases h2 : (s / 2 == t / 2)
            · rfl
            · exfalso; apply hst; have e1 := eq_of_beq h1; have e2 := eq_of_beq h2; omega
      · let kt := if (t - 2 * a) % 2 == 0 then k1 else k2
        have hc_eq : nthDef 0 lwCoords t =
            16 + 4 * kt.val + nthDef 0 rowPivs ((t - 2 * a) / 2) := by
          rw [nthDef_append_right_cw 0 _ _ t (by rw [hcc_len]; omega), hcc_len,
              nthDef_expand2 0 0 k1 k2 _ rowPivs (t - 2 * a) (by rw [hd_row.1]; omega)]
        dsimp only [colEmbed]
        rw [if_neg (by omega), beq_false_of_ne' (by omega)]
    · rw [nthDef_append_right_cw vZero _ _ s (by rw [hvc_len]; omega), hvc_len,
          nthDef_expand2 nvZero vZero k1 k2 rowEmbed rowBasis (s - 2 * a) (by omega)]
      by_cases ht1 : t < 2 * a
      · let kt := if t % 2 == 0 then k1 else k2
        have hkt_lt : kt.val < 4 := kt.isLt
        have hc_eq : nthDef 0 lwCoords t = 4 * nthDef 0 colPivs (t / 2) + kt.val := by
          rw [nthDef_append_left_cw 0 _ _ t (by rw [hcc_len]; exact ht1),
              nthDef_expand2 0 0 k1 k2 _ colPivs t (by rw [hd_col.1]; exact ht1)]
        have hp_lt : nthDef 0 colPivs (t / 2) < 4 :=
          hd_col.2.2.1 _ (nthDef_mem 0 colPivs (t / 2) (by rw [hd_col.1]; omega))
        dsimp only [rowEmbed]
        rw [if_neg (by omega), beq_false_of_ne' (by omega)]
      · let kt := if (t - 2 * a) % 2 == 0 then k1 else k2
        have hkt_lt : kt.val < 4 := kt.isLt
        have hc_eq : nthDef 0 lwCoords t =
            16 + 4 * kt.val + nthDef 0 rowPivs ((t - 2 * a) / 2) := by
          rw [nthDef_append_right_cw 0 _ _ t (by rw [hcc_len]; omega), hcc_len,
              nthDef_expand2 0 0 k1 k2 _ rowPivs (t - 2 * a) (by rw [hd_row.1]; omega)]
        have hp_lt : nthDef 0 rowPivs ((t - 2 * a) / 2) < 4 :=
          hd_row.2.2.1 _ (nthDef_mem 0 rowPivs ((t - 2 * a) / 2) (by rw [hd_row.1]; omega))
        dsimp only [rowEmbed]
        rw [if_pos (by omega)]
        have hdiv_r : (nthDef 0 lwCoords t - 16) / 4 = kt.val := by rw [hc_eq]; omega
        have hmod_r : (nthDef 0 lwCoords t - 16) % 4 = nthDef 0 rowPivs ((t - 2 * a) / 2) := by rw [hc_eq]; omega
        rw [hdiv_r, hmod_r, hd_row.2.2.2.2 ((s - 2 * a) / 2) ((t - 2 * a) / 2) (by omega) (by omega)]
        dsimp only [kt]
        rw [hk_sel_eq (t - 2 * a) (s - 2 * a)]
        by_cases hst : s = t
        · subst hst; simp
        · rw [beq_false_of_ne' hst]
          cases h1 : ((t - 2 * a) % 2 == (s - 2 * a) % 2)
          · rfl
          · cases h2 : ((s - 2 * a) / 2 == (t - 2 * a) / 2)
            · rfl
            · exfalso; apply hst; have e1 := eq_of_beq h1; have e2 := eq_of_beq h2; omega
  have h2ab_le_gs : 2 * a + 2 * b ≤ gs.length := by
    rw [← hlen_lw]
    apply pivots_le_length linXorMod gs lwVecs evalLW2
    · intro t; dsimp [evalLW2]; by_cases ht : t < 2 * a + 2 * b; { rw [dif_pos ht]; rfl }; { rw [dif_neg ht] }
    · intro t x y; dsimp [evalLW2]; by_cases ht : t < 2 * a + 2 * b; { rw [dif_pos ht, dif_pos ht, dif_pos ht]; rfl }; { rw [dif_neg ht, dif_neg ht, dif_neg ht]; rfl }
    · exact hpiv_lw2
    · intro v hv
      rcases List.mem_append.mp hv with hc | hr
      · obtain ⟨u, hu, k, hk, rfl⟩ := expand2_mem k1 k2 colEmbed hc
        exact hcol_gs u hu k hk
      · obtain ⟨w, hw, k, hk, rfl⟩ := expand2_mem k1 k2 rowEmbed hr
        exact hrow_gs w hw k hk
  let rPairs := rectPairs colPivs rowPivs
  have hrPairs_len : rPairs.length = a * b := by
    rw [rectPairs_len, hd_col.1, hd_row.1]
  let phi (y : Nat) : Nat :=
    combMaskXor q_len ms y + pow2 q_len * encodePairs rPairs (matOfQuadNat (comb quadXorMod (outs.map cOutIdx) y))
  have hc_le : c ≤ q_len + a * b := by
    apply le_of_pow2_le
    apply inj_le (pow2 (q_len + a * b)) (pow2 c) phi
    · intro y _
      dsimp [phi]; rw [pow2_add]
      have h1 := combMaskXor_lt_pow2 q_len ms y
      have h2 := encodePairs_lt_pow2 rPairs (matOfQuadNat (comb quadXorMod (outs.map cOutIdx) y))
      rw [hrPairs_len] at h2
      have hle : pow2 q_len * (encodePairs rPairs (matOfQuadNat (comb quadXorMod (outs.map cOutIdx) y)) + 1) ≤
                 pow2 q_len * pow2 (a * b) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hle
      omega
    · intro y1 y2 hy1 hy2 heq
      obtain ⟨hf_eq, hr_eq⟩ := pair_code_inj (combMaskXor_lt_pow2 q_len ms y1)
        (combMaskXor_lt_pow2 q_len ms y2) heq
      let y := maskXor c y1 y2
      have hy_lt : y < pow2 c := maskXor_lt_pow2 c y1 y2
      have hfy0 : combMaskXor q_len ms y = 0 := by
        dsimp [y]; rw [← hms_len, combMaskXor_maskXor q_len ms hms_lt y1 y2, hf_eq, maskXor_self]
      have hq_xor : comb quadXorMod (outs.map cOutIdx) y =
          qAdd (comb quadXorMod (outs.map cOutIdx) y1) (comb quadXorMod (outs.map cOutIdx) y2) := by
        have hlen_m : (outs.map cOutIdx).length = c := by simp [c]
        dsimp [y]; rw [← hlen_m]; exact comb_maskXor quadXorMod (outs.map cOutIdx) y1 y2
      let My := matOfQuadNat (comb quadXorMod (outs.map cOutIdx) y)
      have hMy_rect0 : ∀ i ∈ colPivs, ∀ j ∈ rowPivs, My i j = false := by
        intro i hi j hj
        have hij := encodePairs_inj_on hr_eq (i, j) (mem_rectPairs hi hj)
        dsimp [My]; rw [hq_xor, matOfQuadNat_add, hij, bxor_self]
      have hproj_zero : ∀ (ps : List Nat) (bs : List NatVec) (v : NatVec) (k : Nat),
          (∀ p ∈ ps, v p = false) → projBasis ps bs v k = false := by
        intro ps bs v k hall
        induction ps generalizing bs with
        | nil => rfl
        | cons p ps ihp =>
          cases bs with
          | nil => rfl
          | cons b bs =>
            simp only [projBasis, hall p (List.Mem.head _)]
            exact ihp bs (fun q hq => hall q (List.Mem.tail _ hq))
      have hMy_colPivs_zero : ∀ i ∈ colPivs, ∀ j : Fin 4, My i j.val = false := by
        intro i hi j
        have hi_lt4 : i < 4 := hd_col.2.2.1 i hi
        have hrow_in : P_row (fun j' => My i j') := ⟨y, hy_lt, hfy0, ⟨i, hi_lt4⟩, rfl⟩
        rw [congrFun (hsp_row (fun j' => My i j') hrow_in) j.val]
        exact hproj_zero rowPivs rowBasis _ j.val (fun p hp => hMy_rect0 i hi p hp)
      have hMy_all_zero : ∀ i j : Fin 4, My i.val j.val = false := by
        intro i j
        have hcol_in : P_col (fun i' => My i' j.val) := ⟨y, hy_lt, hfy0, j, rfl⟩
        rw [congrFun (hsp_col (fun i' => My i' j.val) hcol_in) i.val]
        exact hproj_zero colPivs colBasis _ i.val (fun p hp => hMy_colPivs_zero p hp j)
      let evalOuts (t : Nat) (q : QuadForm) : Bool :=
        if t < c then evalCOutPivot (nthDef ⟨0, by omega⟩ outs t).val q else false
      have hlen_om : (outs.map cOutIdx).length = c := by simp [c]
      have henc_y : encodeBits evalOuts c (comb quadXorMod (outs.map cOutIdx) y) = y := by
        have hpiv_om : ∀ s t, s < (outs.map cOutIdx).length → t < (outs.map cOutIdx).length →
            evalOuts t (nthDef qZero (outs.map cOutIdx) s) = (s == t) := by
          intro s t hs ht
          rw [hlen_om] at hs ht
          rw [nthDef_map ⟨0, by omega⟩ qZero cOutIdx outs s hs]
          dsimp only [evalOuts]; rw [if_pos ht]
          let os := nthDef ⟨0, by omega⟩ outs s
          let ot := nthDef ⟨0, by omega⟩ outs t
          have hc_eq := evalCOutPivot_cOutList os.val ot.val os.isLt ot.isLt
          unfold cOutList at hc_eq
          rw [nthDef_finList_map qZero cOutIdx os] at hc_eq
          rw [hc_eq]
          by_cases hst : s = t
          · subst hst; dsimp [os, ot]; simp
          · rw [beq_false_of_ne' hst]
            apply beq_false_of_ne'
            intro hveq
            exact hst (nthDef_inj_of_noDup ⟨0, by omega⟩ outs hnd s t hs ht (Fin.ext hveq))
        have h := encodeBits_comb_pivots quadXorMod (outs.map cOutIdx) evalOuts
          (fun t => by dsimp only [evalOuts, quadXorMod]; by_cases ht : t < c; { rw [if_pos ht]; exact evalCOutPivot_zero _ }; { rw [if_neg ht] })
          (fun t x w => by dsimp only [evalOuts, quadXorMod]; by_cases ht : t < c; { rw [if_pos ht, if_pos ht, if_pos ht]; exact evalCOutPivot_add _ x w }; { rw [if_neg ht, if_neg ht, if_neg ht]; rfl })
          hpiv_om y (by rw [hlen_om]; exact hy_lt)
        rw [hlen_om] at h; exact h
      have henc_0 : encodeBits evalOuts c (comb quadXorMod (outs.map cOutIdx) y) = 0 := by
        have hall_f : ∀ t < c, evalOuts t (comb quadXorMod (outs.map cOutIdx) y) = false := by
          intro t ht
          dsimp only [evalOuts]; rw [if_pos ht]
          let ot := nthDef ⟨0, by omega⟩ outs t
          let i0 : Fin 4 := ⟨ot.val / 4, by omega⟩
          let j0 : Fin 4 := ⟨ot.val % 4, by omega⟩
          have hot_eq : ot.val = 4 * i0.val + j0.val := by dsimp [i0, j0]; omega
          rw [hot_eq]
          have h0 := hMy_all_zero i0 j0
          dsimp [My, matOfQuadNat] at h0
          rw [if_pos ⟨i0.isLt, j0.isLt⟩] at h0
          exact h0
        suffices ∀ (k : Nat) (f : Nat → QuadForm → Bool),
            (∀ j < k, f j (comb quadXorMod (outs.map cOutIdx) y) = false) →
            encodeBits f k (comb quadXorMod (outs.map cOutIdx) y) = 0 from
          this c evalOuts hall_f
        intro k f hf
        induction k generalizing f with
        | zero => rfl
        | succ k ihk =>
          have hf0 : f 0 (comb quadXorMod (outs.map cOutIdx) y) = false := hf 0 (by omega)
          simp [encodeBits, hf0, ihk (fun i => f (i + 1)) (fun j hj => hf (j + 1) (by omega))]
      have hy0 : y = 0 := by omega
      exact maskXor_eq_zero_imp_eq c y1 y2 hy1 hy2 hy0
  rw [hc16] at hc_le
  dsimp only [q_len] at hc_le
  have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  have hb_cases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
  rcases ha_cases with ha' | ha' | ha' | ha' | ha' <;>
    rcases hb_cases with hb' | hb' | hb' | hb' | hb' <;>
    (rw [ha', hb'] at hc_le h2ab_le_gs; omega)

/-! ### Part 2: Stopping Time `τ` (`u ∈ {1, 2}`) and Prefix + Suffix + Exit Read Counting -/

def allSrcs : List Inst → List Nat
  | [] => []
  | inst :: rest => instSrcs inst ++ allSrcs rest

theorem allSrcs_append (ops1 ops2 : List Inst) :
    allSrcs (ops1 ++ ops2) = allSrcs ops1 ++ allSrcs ops2 := by
  induction ops1 with
  | nil => rfl
  | cons inst rest ih => simp only [List.cons_append, allSrcs, ih, List.append_assoc]

theorem countGt_append (S : Nat) (xs ys : List Nat) :
    countGt S (xs ++ ys) = countGt S xs + countGt S ys :=
  sumList_append _ xs ys

theorem sumList_ops_eq_countGt_allSrcs (S : Nat) (ops : List Inst) :
    sumList (fun i => countGt S (instSrcs i)) ops = countGt S (allSrcs ops) := by
  induction ops with
  | nil => rfl
  | cons inst rest ih =>
    simp only [sumList_cons, allSrcs, countGt_append, ih]

theorem countGt_dedupNat_le (S : Nat) (xs : List Nat) :
    countGt S (dedupNat xs) ≤ countGt S xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x tl ih =>
    simp only [dedupNat]
    by_cases hx : x ∈ tl
    · rw [if_pos (decide_eq_true hx)]
      unfold countGt at ih ⊢; simp only [sumList_cons]; omega
    · have hneg : ¬ (decide (x ∈ tl) = true) := by rw [decide_eq_false hx]; simp
      rw [if_neg hneg]
      unfold countGt at ih ⊢; simp only [sumList_cons]; omega

noncomputable def unreadIdxs (ins : List Nat) (ops1 : List Inst) : List (Fin 32) :=
  (finList 32).filter (fun u => decide (nthDef 0 ins u.val ∉ allSrcs ops1))

theorem unreadIdxs_nil_len (ins : List Nat) : (unreadIdxs ins []).length = 32 := by
  unfold unreadIdxs allSrcs
  suffices ∀ xs : List (Fin 32), xs.filter (fun u => decide (nthDef 0 ins u.val ∉ ([] : List Nat))) = xs by
    rw [this (finList 32), length_finList]
  intro xs; induction xs with
  | nil => rfl
  | cons u tl ih =>
    have htr : decide (nthDef 0 ins u.val ∉ ([] : List Nat)) = true := decide_eq_true (fun h => by cases h)
    rw [filter_cons_pos _ u tl htr, ih]

theorem addrQZHits_eq_zero_of_not_mem {a : Nat} (mem : Mem) {srcs : List Nat} (hn : a ∉ srcs) :
    addrQZHits a mem srcs = 0 := by
  induction srcs with
  | nil => rfl
  | cons s tl ih =>
    have hne : s ≠ a := fun he => hn (he ▸ List.Mem.head _)
    have htl := ih (fun hm => hn (List.Mem.tail _ hm))
    unfold addrQZHits at htl ⊢
    simp only [sumList_cons]
    cases memGet mem s with
    | none => simpa using htl
    | some v =>
      dsimp only []
      rw [b2n_decide_neg (fun h : s = a ∧ isQZero v => hne h.1), Nat.zero_add, htl]

theorem traceQZHits_eq_zero_of_not_allSrcs {a : Nat} (ops : List Inst) (hn : a ∉ allSrcs ops) :
    ∀ mem : Mem, traceNonMulQZHits a mem ops = 0 ∧ traceMulQZHits a mem ops = 0 := by
  induction ops with
  | nil => intro _; exact ⟨rfl, rfl⟩
  | cons inst rest ih =>
    intro mem
    simp only [allSrcs, List.mem_append] at hn
    have hn_src : a ∉ instSrcs inst := fun h => hn (Or.inl h)
    have hn_tl : a ∉ allSrcs rest := fun h => hn (Or.inr h)
    have hz := addrQZHits_eq_zero_of_not_mem mem hn_src
    simp only [traceNonMulQZHits, traceMulQZHits, hz, ite_self, Nat.zero_add]
    cases stepInst mem 0 inst with
    | none => exact ⟨rfl, rfl⟩
    | some mc => exact ih hn_tl mc.1

theorem unreadIdxs_full_len_zero (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hlen_in : p.inputs.length = 32)
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    (unreadIdxs p.inputs p.ops).length = 0 := by
  cases h : unreadIdxs p.inputs p.ops with
  | nil => rfl
  | cons u _ =>
    exfalso
    have hu_in : u ∈ unreadIdxs p.inputs p.ops := by rw [h]; exact List.Mem.head _
    have hnin : nthDef 0 p.inputs u.val ∉ allSrcs p.ops :=
      of_decide_eq_true (mem_filter_imp _ hu_in).2
    have h4 := input_4read_amplification p hlen_in hrun hcol u
    obtain ⟨hz1, hz2⟩ := traceQZHits_eq_zero_of_not_allSrcs p.ops hnin (List.zip p.inputs (symbolicInputs 4))
    omega

theorem filter_ne_addr_step {ins : List Nat} (hlen : ins.length = 32) (hnd : NoDup ins)
    (s : Nat) {xs : List (Fin 32)} (hnd_x : NoDup xs) :
    xs.length ≤ (xs.filter (fun u => decide (nthDef 0 ins u.val ≠ s))).length + 1 := by
  let ys := xs.filter (fun u => decide (nthDef 0 ins u.val ≠ s))
  by_cases hex : ∃ u0 ∈ xs, nthDef 0 ins u0.val = s
  · obtain ⟨u0, _, heq0⟩ := hex
    have hle := noDup_sublist_le ⟨0, by omega⟩ hnd_x (ys := u0 :: ys) (fun u hu => by
      by_cases huu : u = u0
      · subst huu; exact List.Mem.head _
      · apply List.Mem.tail
        have hne_s : nthDef 0 ins u.val ≠ s := by
          intro he
          rw [← heq0] at he
          exact huu (Fin.ext (nthDef_inj_of_noDup 0 ins hnd u.val u0.val
            (by rw [hlen]; exact u.isLt) (by rw [hlen]; exact u0.isLt) he))
        exact mem_filter_of _ hu (decide_eq_true hne_s))
    simpa [ys] using hle
  · have hle := noDup_sublist_le ⟨0, by omega⟩ hnd_x (ys := ys) (fun u hu => by
      have hne_s : nthDef 0 ins u.val ≠ s := fun he => hex ⟨u, hu, he⟩
      exact mem_filter_of _ hu (decide_eq_true hne_s))
    exact Nat.le_trans hle (Nat.le_succ _)

theorem unreadIdxs_snoc_step {ins : List Nat} (hlen : ins.length = 32) (hnd : NoDup ins)
    (ops1 : List Inst) (inst : Inst) :
    (unreadIdxs ins ops1).length ≤ (unreadIdxs ins (ops1 ++ [inst])).length + 2 := by
  let U1 := unreadIdxs ins ops1
  let U2 := unreadIdxs ins (ops1 ++ [inst])
  have hnd1 : NoDup U1 := noDup_filter _ (noDup_finList 32)
  have hall_eq : allSrcs (ops1 ++ [inst]) = allSrcs ops1 ++ instSrcs inst := by
    rw [allSrcs_append]; simp [allSrcs]
  cases inst with
  | copy _ s =>
    have h1 := filter_ne_addr_step hlen hnd s hnd1
    have hsub : ∀ u ∈ U1.filter (fun u => decide (nthDef 0 ins u.val ≠ s)), u ∈ U2 := by
      intro u hu
      obtain ⟨hu1, hnes⟩ := mem_filter_imp _ hu
      obtain ⟨hfin, hnin1⟩ := mem_filter_imp _ hu1
      have h1' := of_decide_eq_true hnin1
      have h2' := of_decide_eq_true hnes
      apply mem_filter_of _ hfin
      apply decide_eq_true
      rw [hall_eq, List.mem_append]
      rintro (h | h)
      · exact h1' h
      · simp [instSrcs] at h; exact h2' h
    have hle2 := noDup_sublist_le ⟨0, by omega⟩ (noDup_filter _ hnd1) hsub
    dsimp [U1, U2] at h1 hle2 ⊢; omega
  | add _ s1 s2 | sub _ s1 s2 | mul _ s1 s2 =>
    let U_mid := U1.filter (fun u => decide (nthDef 0 ins u.val ≠ s1))
    have hnd_m : NoDup U_mid := noDup_filter _ hnd1
    have h1 := filter_ne_addr_step hlen hnd s1 hnd1
    have h2 := filter_ne_addr_step hlen hnd s2 hnd_m
    let U_end := U_mid.filter (fun u => decide (nthDef 0 ins u.val ≠ s2))
    have hsub : ∀ u ∈ U_end, u ∈ U2 := by
      intro u hu
      obtain ⟨hum, hne2⟩ := mem_filter_imp _ hu
      obtain ⟨hu1, hne1⟩ := mem_filter_imp _ hum
      obtain ⟨hfin, hnin1⟩ := mem_filter_imp _ hu1
      have h0' := of_decide_eq_true hnin1
      have h1' := of_decide_eq_true hne1
      have h2' := of_decide_eq_true hne2
      apply mem_filter_of _ hfin
      apply decide_eq_true
      rw [hall_eq, List.mem_append]
      rintro (h | h)
      · exact h0' h
      · simp [instSrcs] at h
        rcases h with rfl | rfl
        · exact h1' rfl
        · exact h2' rfl
    have hle2 := noDup_sublist_le ⟨0, by omega⟩ (noDup_filter _ hnd_m) hsub
    dsimp [U1, U2, U_mid, U_end] at h1 h2 hle2 ⊢; omega

theorem exists_unread_m1_split (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hlen_in : p.inputs.length = 32)
    (hnd_in : NoDup p.inputs)
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    ∃ ops1 ops2 : List Inst,
      p.ops = ops1 ++ ops2 ∧
      ((unreadIdxs p.inputs ops1).length = 1 ∨ (unreadIdxs p.inputs ops1).length = 2) := by
  have hz := unreadIdxs_full_len_zero p hlen_in hrun hcol
  have h32 := unreadIdxs_nil_len p.inputs
  suffices ∀ (sfx pfx : List Inst),
      p.ops = pfx ++ sfx →
      3 ≤ (unreadIdxs p.inputs pfx).length →
      ∃ ops1 ops2, p.ops = ops1 ++ ops2 ∧
        ((unreadIdxs p.inputs ops1).length = 1 ∨ (unreadIdxs p.inputs ops1).length = 2) by
    exact this p.ops [] rfl (by omega)
  intro sfx
  induction sfx with
  | nil =>
    intro pfx hpfx hge3
    rw [List.append_nil] at hpfx
    rw [← hpfx] at hge3
    omega
  | cons inst sfx' ih =>
    intro pfx hpfx hge3
    have hstep := unreadIdxs_snoc_step hlen_in hnd_in pfx inst
    have hpfx' : p.ops = (pfx ++ [inst]) ++ sfx' := by rw [List.append_assoc]; exact hpfx
    by_cases hle2 : (unreadIdxs p.inputs (pfx ++ [inst])).length ≤ 2
    · exact ⟨pfx ++ [inst], sfx', hpfx', by omega⟩
    · exact ih (pfx ++ [inst]) hpfx' (by omega)

noncomputable def readBeforeWrite : List Inst → List Nat
  | [] => []
  | inst :: rest => instSrcs inst ++ (readBeforeWrite rest).filter (fun a => decide (a ≠ instDst inst))

noncomputable def liveAt (ops : List Inst) (outs : List Nat) : List Nat :=
  readBeforeWrite ops ++ outs.filter (fun a => decide (a ∉ ops.map instDst))

noncomputable def liveTau (ops2 : List Inst) (outs : List Nat) : List Nat :=
  dedupNat (liveAt ops2 outs)

theorem readBeforeWrite_sub_allSrcs (ops : List Inst) :
    ∀ {a : Nat}, a ∈ readBeforeWrite ops → a ∈ allSrcs ops := by
  induction ops with
  | nil => intro _ h; cases h
  | cons inst rest ih =>
    intro a ha
    simp only [readBeforeWrite, allSrcs, List.mem_append] at ha ⊢
    rcases ha with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (ih (mem_filter_imp _ h2).1)

theorem liveAt_sub_allSrcs_append_outs (ops : List Inst) (outs : List Nat) :
    ∀ {a : Nat}, a ∈ liveAt ops outs → a ∈ allSrcs ops ++ outs := by
  intro a ha
  rcases List.mem_append.mp ha with h1 | h2
  · exact List.mem_append_left _ (readBeforeWrite_sub_allSrcs ops h1)
  · exact List.mem_append_right _ (mem_filter_imp _ h2).1

theorem mem_liveAt_of_src {inst : Inst} (rest : List Inst) (outs : List Nat) {s : Nat}
    (hs : s ∈ instSrcs inst) : s ∈ liveAt (inst :: rest) outs :=
  List.mem_append_left _ (List.mem_append_left _ hs)

theorem mem_liveAt_of_ne_dst {inst : Inst} (rest : List Inst) (outs : List Nat) {a : Nat}
    (ha : a ∈ liveAt rest outs) (hne : a ≠ instDst inst) :
    a ∈ liveAt (inst :: rest) outs := by
  rcases List.mem_append.mp ha with hrbw | hout
  · exact List.mem_append_left _ (List.mem_append_right _ (mem_filter_of _ hrbw (decide_eq_true hne)))
  · obtain ⟨ha_out, hnin_r⟩ := mem_filter_imp _ hout
    have hnin_tl : a ∉ rest.map instDst := of_decide_eq_true hnin_r
    have hnin_cons : a ∉ (inst :: rest).map instDst := by
      simp only [List.map_cons, List.mem_cons]
      rintro (he | hm)
      · exact hne he
      · exact hnin_tl hm
    exact List.mem_append_right _ (mem_filter_of _ ha_out (decide_eq_true hnin_cons))

theorem mem_liveAt_nil {outs : List Nat} {a : Nat} (ha : a ∈ outs) :
    a ∈ liveAt [] outs := by
  apply List.mem_append_right
  exact mem_filter_of _ ha (decide_eq_true (fun h => by cases h))

theorem noDup_map_inputs {ins : List Nat} (hlen : ins.length = 32) (hnd : NoDup ins) :
    ∀ (xs : List (Fin 32)), NoDup xs → NoDup (xs.map (fun u => nthDef 0 ins u.val))
  | [], _ => trivial
  | u :: xs, ⟨hu, htl⟩ =>
    ⟨fun hm => by
       rw [List.mem_map] at hm
       obtain ⟨w, hw, heq⟩ := hm
       have hv := nthDef_inj_of_noDup 0 ins hnd w.val u.val
         (by rw [hlen]; exact w.isLt) (by rw [hlen]; exact u.isLt) heq
       exact hu (Fin.ext hv ▸ hw),
     noDup_map_inputs hlen hnd xs htl⟩

theorem allSrcs_pos_of_runOps (ops : List Inst) {mem finalMem : Mem} {cost finalCost : Nat}
    (hrun : runOps mem cost ops = some (finalMem, finalCost)) :
    ∀ a ∈ allSrcs ops, a ≥ 1 := by
  have hops := runOps_srcs_pos ops hrun
  clear hrun
  induction ops with
  | nil => intro _ h; cases h
  | cons inst rest ih =>
    intro a ha
    rcases List.mem_append.mp ha with h1 | h2
    · exact hops inst (List.Mem.head _) a h1
    · exact ih (fun i hi => hops i (List.Mem.tail _ hi)) a h2

theorem prefix_reads_ge (S : Nat) {ins : List Nat} (hlen : ins.length = 32) (hnd : NoDup ins)
    (ops1 : List Inst) {mem memTau : Mem} {c0 c1 : Nat}
    (hrun1 : runOps mem c0 ops1 = some (memTau, c1)) :
    countGt S (allSrcs ops1) ≥ (32 - (unreadIdxs ins ops1).length) - S := by
  let readIdxs := (finList 32).filter (fun u => decide (nthDef 0 ins u.val ∈ allSrcs ops1))
  have hpart := filter_partition_length
    (fun (u : Fin 32) => decide (nthDef 0 ins u.val ∈ allSrcs ops1))
    (fun (u : Fin 32) => decide (nthDef 0 ins u.val ∉ allSrcs ops1))
    (finList 32)
    (fun u _ => by
      by_cases h : nthDef 0 ins u.val ∈ allSrcs ops1
      · rw [decide_eq_true h, decide_eq_false (fun hn => hn h)]; rfl
      · rw [decide_eq_false h, decide_eq_true h]; rfl)
  rw [length_finList] at hpart
  let readAddrs := readIdxs.map (fun u => nthDef 0 ins u.val)
  have hnd_ra : NoDup readAddrs :=
    noDup_map_inputs hlen hnd readIdxs (noDup_filter _ (noDup_finList 32))
  have hm_ra : readAddrs.length = readIdxs.length := by simp [readAddrs]
  have hp_eq : 32 = readIdxs.length + (unreadIdxs ins ops1).length := hpart
  have hra_len : readAddrs.length = 32 - (unreadIdxs ins ops1).length := by omega
  let dd := dedupNat (allSrcs ops1)
  have hsub : ∀ a ∈ readAddrs, a ∈ dd := by
    intro a ha
    rw [List.mem_map] at ha
    obtain ⟨u, hu, rfl⟩ := ha
    exact (mem_dedupNat _).mpr (of_decide_eq_true (mem_filter_imp _ hu).2)
  have hdd_len : readAddrs.length ≤ dd.length := noDup_sublist_le 0 hnd_ra hsub
  have hdd_pos : ∀ a ∈ dd, a ≥ 1 := fun a ha =>
    allSrcs_pos_of_runOps ops1 hrun1 a ((mem_dedupNat _).mp ha)
  have hc1 := countGt_ge_sub S dd hdd_pos (noDup_dedupNat _)
  have hc2 := countGt_dedupNat_le S (allSrcs ops1)
  dsimp [dd] at hc1 hc2 hdd_len; omega

theorem suffix_exit_reads_ge (S : Nat) (p : Program) (ops2 : List Inst)
    {memTau finalMem : Mem} {c1 opsCost : Nat}
    (hrun2 : runOps memTau c1 ops2 = some (finalMem, opsCost))
    (hout_pos : ∀ a ∈ p.outputs, a ≥ 1) :
    countGt S (allSrcs ops2) + exitReadsAbove S p ≥ (liveTau ops2 p.outputs).length - S := by
  unfold exitReadsAbove
  rw [← countGt_append]
  let combSrcs := allSrcs ops2 ++ p.outputs
  let dd := dedupNat combSrcs
  have hsub : ∀ a ∈ liveTau ops2 p.outputs, a ∈ dd := by
    intro a ha
    exact (mem_dedupNat combSrcs).mpr (liveAt_sub_allSrcs_append_outs ops2 p.outputs ((mem_dedupNat _).mp ha))
  have hdd_len : (liveTau ops2 p.outputs).length ≤ dd.length :=
    noDup_sublist_le 0 (noDup_dedupNat _) hsub
  have hdd_pos : ∀ a ∈ dd, a ≥ 1 := by
    intro a ha
    rcases List.mem_append.mp ((mem_dedupNat combSrcs).mp ha) with h1 | h2
    · exact allSrcs_pos_of_runOps ops2 hrun2 a h1
    · exact hout_pos a h2
  have hc1 := countGt_ge_sub S dd hdd_pos (noDup_dedupNat _)
  have hc2 := countGt_dedupNat_le S combSrcs
  dsimp [dd, combSrcs] at hc1 hc2 hdd_len ⊢; omega

/-! ### Part 3: Unread Isolation at `memTau` & Hybrid Clean Rank-Nullity (`liveRest.length ≥ 20`) -/

def noVar (u : Fin 32) (v : Poly) : Prop :=
  lOfPoly v u = false ∧ ∀ x : Fin 32, qOfPoly v u x = false

theorem noVar_initMem_ne {ins : List Nat} (hlen : ins.length = 32) (u : Fin 32)
    {b : Nat} (hne : b ≠ nthDef 0 ins u.val) {v : Poly}
    (hm : memGet (List.zip ins (symbolicInputs 4)) b = some v) :
    noVar u v := by
  have hsym : (symbolicInputs 4).length = 32 := rfl
  obtain ⟨idx, hidx_lt, hk_eq, hv_eq⟩ := memGet_zip_index (by omega) hm
  rw [hlen] at hidx_lt
  have hidx_ne : idx ≠ u.val := fun he => hne (by rw [← hk_eq, he])
  refine ⟨?_, ?_⟩
  · rw [← hv_eq, lOfPoly_symbolicInputs4 hidx_lt u]
    exact beq_false_of_ne' hidx_ne
  · intro x
    rw [(initMem_validDeg_and_qZero ins b v hm).2]; rfl

theorem noVar_step_dst {u : Fin 32} {mem mem' : Mem} {cost cost' : Nat} {inst : Inst}
    (hs : stepInst mem cost inst = some (mem', cost'))
    (hvd : ∀ a v, memGet mem a = some v → ValidDeg v)
    (hsrcs : ∀ s ∈ instSrcs inst, ∀ vs, memGet mem s = some vs → noVar u vs) :
    ∀ vd, memGet mem' (instDst inst) = some vd → noVar u vd := by
  cases inst with
  | copy d src =>
    obtain ⟨vs, hm, rfl⟩ := stepInst_copy_inv hs
    intro vd hget; simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hget; subst hget
    exact hsrcs src (by simp [instSrcs]) vs hm
  | add d s1 s2 =>
    obtain ⟨v1, v2, hm1, hm2, rfl⟩ := stepInst_add_inv hs
    obtain ⟨hl1, hq1⟩ := hsrcs s1 (by simp [instSrcs]) v1 hm1
    obtain ⟨hl2, hq2⟩ := hsrcs s2 (by simp [instSrcs]) v2 hm2
    intro vd hget; simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hget; subst hget
    refine ⟨by rw [lOfPoly_polyAdd]; dsimp [vAdd]; rw [hl1, hl2]; rfl, ?_⟩
    intro x; rw [qOfPoly_polyAdd]; dsimp [qAdd]; rw [hq1 x, hq2 x]; rfl
  | sub d s1 s2 =>
    obtain ⟨v1, v2, hm1, hm2, rfl⟩ := stepInst_sub_inv hs
    obtain ⟨hl1, hq1⟩ := hsrcs s1 (by simp [instSrcs]) v1 hm1
    obtain ⟨hl2, hq2⟩ := hsrcs s2 (by simp [instSrcs]) v2 hm2
    intro vd hget; simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hget; subst hget
    refine ⟨by rw [lOfPoly_polySub]; dsimp [vAdd]; rw [hl1, hl2]; rfl, ?_⟩
    intro x; rw [qOfPoly_polySub]; dsimp [qAdd]; rw [hq1 x, hq2 x]; rfl
  | mul d s1 s2 =>
    obtain ⟨v1, v2, prod, hm1, hm2, hpm, rfl⟩ := stepInst_mul_inv hs
    obtain ⟨_, hlz, hqw, _⟩ := polyMulChecked_props (hvd s1 v1 hm1) (hvd s2 v2 hm2) hpm
    obtain ⟨hl1, _⟩ := hsrcs s1 (by simp [instSrcs]) v1 hm1
    obtain ⟨hl2, _⟩ := hsrcs s2 (by simp [instSrcs]) v2 hm2
    intro vd hget; simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hget; subst hget
    refine ⟨by rw [hlz]; rfl, ?_⟩
    intro x; rw [hqw]; unfold wedge; rw [hl1, hl2]; simp [bxor]

theorem noVar_ops1_trace (u : Fin 32) (a_u : Nat) (ops1 : List Inst)
    (hnin_src : a_u ∉ allSrcs ops1) :
    ∀ {mem memTau : Mem} {c0 c1 : Nat},
      runOps mem c0 ops1 = some (memTau, c1) →
      (∀ a v, memGet mem a = some v → ValidDeg v) →
      (∀ b, b ≠ a_u → ∀ v, memGet mem b = some v → noVar u v) →
      (∀ b, b ≠ a_u → ∀ v, memGet memTau b = some v → noVar u v) ∧
      (a_u ∈ ops1.map instDst → ∀ v, memGet memTau a_u = some v → noVar u v) := by
  induction ops1 with
  | nil =>
    intro mem memTau _ _ hrun _ hne
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, _⟩
    exact ⟨hne, fun h => by cases h⟩
  | cons inst rest ih =>
    intro mem memTau c0 c1 hrun hvd hne
    unfold runOps at hrun
    cases hs : stepInst mem c0 inst with
    | none => rw [hs] at hrun; cases hrun
    | some mc =>
      rcases mc with ⟨mem', cost'⟩
      rw [hs] at hrun
      simp only [allSrcs, List.mem_append] at hnin_src
      have hn_inst : a_u ∉ instSrcs inst := fun h => hnin_src (Or.inl h)
      have hn_rest : a_u ∉ allSrcs rest := fun h => hnin_src (Or.inr h)
      have hsrcs_nv : ∀ s ∈ instSrcs inst, ∀ vs, memGet mem s = some vs → noVar u vs :=
        fun s hsm vs hvs => hne s (fun he => hn_inst (he ▸ hsm)) vs hvs
      have hdst_nv := noVar_step_dst hs hvd hsrcs_nv
      have hvd' := stepInst_preserves_validDeg hvd hs
      have hne' : ∀ b, b ≠ a_u → ∀ v, memGet mem' b = some v → noVar u v := by
        intro b hb v hm'
        by_cases hbd : b = instDst inst
        · subst hbd; exact hdst_nv v hm'
        · rw [stepInst_other_eq hs hbd] at hm'; exact hne b hb v hm'
      obtain ⟨ih_ne, ih_dst⟩ := ih hn_rest hrun hvd' hne'
      refine ⟨ih_ne, ?_⟩
      intro hmem_dst
      by_cases hin_rest : a_u ∈ rest.map instDst
      · exact ih_dst hin_rest
      · simp only [List.map_cons, List.mem_cons] at hmem_dst
        rcases hmem_dst with heq_d | hr
        · intro v hmt
          rw [runOps_not_dst_eq rest hrun hin_rest] at hmt
          rw [heq_d] at hmt
          exact hdst_nv v hmt
        · exact False.elim (hin_rest hr)

theorem noVar_liveAt_ops (u : Fin 32) (ops : List Inst) (outs : List Nat) :
    ∀ {mem finalMem : Mem} {c0 c1 : Nat},
      runOps mem c0 ops = some (finalMem, c1) →
      (∀ a v, memGet mem a = some v → ValidDeg v) →
      (∀ a ∈ liveAt ops outs, ∀ v, memGet mem a = some v → noVar u v) →
      ∀ a ∈ outs, ∀ v, memGet finalMem a = some v → noVar u v := by
  induction ops with
  | nil =>
    intro mem finalMem _ _ hrun _ hlive a ha v hm
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hrun
    rw [← hrun.1] at hm
    exact hlive a (mem_liveAt_nil ha) v hm
  | cons inst rest ih =>
    intro mem finalMem c0 c1 hrun hvd hlive
    unfold runOps at hrun
    cases hs : stepInst mem c0 inst with
    | none => rw [hs] at hrun; cases hrun
    | some mc =>
      rcases mc with ⟨mem', cost'⟩
      rw [hs] at hrun
      have hsrcs_nv : ∀ s ∈ instSrcs inst, ∀ vs, memGet mem s = some vs → noVar u vs :=
        fun s hsm vs hvs => hlive s (mem_liveAt_of_src rest outs hsm) vs hvs
      have hdst_nv := noVar_step_dst hs hvd hsrcs_nv
      have hlive' : ∀ a ∈ liveAt rest outs, ∀ v, memGet mem' a = some v → noVar u v := by
        intro a ha v hm'
        by_cases had : a = instDst inst
        · subst had; exact hdst_nv v hm'
        · rw [stepInst_other_eq hs had] at hm'
          exact hlive a (mem_liveAt_of_ne_dst rest outs ha had) v hm'
      exact ih hrun (stepInst_preserves_validDeg hvd hs) hlive'

theorem unread_isolation_at_tau (p : Program) (ops1 ops2 : List Inst)
    {memTau finalMem : Mem} {c1 opsCost : Nat}
    (hlen_in : p.inputs.length = 32)
    (hrun1 : runOps (List.zip p.inputs (symbolicInputs 4)) 0 ops1 = some (memTau, c1))
    (hrun2 : runOps memTau c1 ops2 = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost))
    {u : Fin 32} (hu : u ∈ unreadIdxs p.inputs ops1) :
    let a_u := nthDef 0 p.inputs u.val
    a_u ∉ ops1.map instDst ∧
    a_u ∈ liveTau ops2 p.outputs ∧
    (∀ b, b ≠ a_u → ∀ v, memGet memTau b = some v → noVar u v) := by
  let initMem := List.zip p.inputs (symbolicInputs 4)
  let a_u := nthDef 0 p.inputs u.val
  have hnin_src : a_u ∉ allSrcs ops1 := of_decide_eq_true (mem_filter_imp _ hu).2
  have hvd0 : ∀ a v, memGet initMem a = some v → ValidDeg v :=
    fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1
  have hvd_tau : ∀ a v, memGet memTau a = some v → ValidDeg v :=
    runOps_preserves_validDeg ops1 hrun1 hvd0
  obtain ⟨hne_tau, hdst_imp⟩ := noVar_ops1_trace u a_u ops1 hnin_src hrun1 hvd0
    (fun b hb v hm => noVar_initMem_ne hlen_in u hb hm)
  have hnot_all_live_nv : ¬ (∀ b ∈ liveAt ops2 p.outputs, ∀ v, memGet memTau b = some v → noVar u v) := by
    intro hall_nv
    have hfin_nv := noVar_liveAt_ops u ops2 p.outputs hrun2 hvd_tau hall_nv
    obtain ⟨hlen_out, _, hnth_out⟩ := collectOutputs_props p.outputs hcol
    rw [expectedMatmulOutputs4_len] at hlen_out
    obtain ⟨idx, x, hcx⟩ := cOutIdx_has_partner u
    have hidx : idx.val < p.outputs.length := by rw [hlen_out]; exact idx.isLt
    have hget := hnth_out idx.val hidx
    have hnv_out := hfin_nv _ (nthDef_mem 0 p.outputs idx.val hidx) _ hget
    have hq_exp : qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val) = cOutIdx idx := by
      have : idx.val = 4 * (idx.val / 4) + idx.val % 4 := by omega
      conv => lhs; rw [this]
      exact qOfPoly_expected ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩
    have hf := hnv_out.2 x
    rw [hq_exp, hcx] at hf
    cases hf
  refine ⟨?_, ?_, hne_tau⟩
  · intro hmem_dst
    apply hnot_all_live_nv
    intro b _ v hm
    by_cases hba : b = a_u
    · subst hba; exact hdst_imp hmem_dst v hm
    · exact hne_tau b hba v hm
  · rw [liveTau, mem_dedupNat]
    by_cases hin : a_u ∈ liveAt ops2 p.outputs
    · exact hin
    · exfalso; apply hnot_all_live_nv
      intro b hb v hm
      exact hne_tau b (fun he => hin (he ▸ hb)) v hm

def linToNat (v : LinVec) : NatVec :=
  fun i => if h : i < 32 then v ⟨i, h⟩ else false

def natToLin (u : NatVec) : LinVec :=
  fun c => u c.val

theorem suppLt_linToNat (v : LinVec) : SuppLt 32 (linToNat v) := by
  intro i hi; unfold linToNat; rw [dif_neg (by omega)]

theorem natToLin_linToNat (v : LinVec) : natToLin (linToNat v) = v := by
  funext c; unfold natToLin linToNat; rw [dif_pos c.isLt]

theorem natToLin_zero : natToLin nvZero = vZero := rfl

theorem natToLin_add (x y : NatVec) : natToLin (nvAdd x y) = vAdd (natToLin x) (natToLin y) := rfl

theorem natToLin_inSpan_map (bs : List NatVec) {u : NatVec} (hsp : InSpan nvXorMod bs u) :
    InSpan linXorMod (bs.map natToLin) (natToLin u) := by
  induction bs generalizing u with
  | nil =>
    obtain ⟨m, _, rfl⟩ := hsp
    exact inSpan_zero linXorMod []
  | cons b bs ih =>
    obtain ⟨m, hlt, rfl⟩ := hsp
    simp only [List.length_cons, pow2_succ] at hlt
    simp only [List.map_cons, comb]
    have hrest : InSpan linXorMod (natToLin b :: bs.map natToLin)
        (natToLin (comb nvXorMod bs (m / 2))) :=
      inSpan_mono linXorMod (bs.map natToLin)
        (fun g hg => inSpan_mem linXorMod _ (List.Mem.tail _ hg))
        (ih ⟨m / 2, by omega, rfl⟩)
    by_cases hm : (m % 2 == 1) = true
    · rw [if_pos hm]
      change InSpan linXorMod _ (natToLin (nvAdd b _))
      rw [natToLin_add]
      exact inSpan_add linXorMod _ (inSpan_mem linXorMod _ (List.Mem.head _)) hrest
    · rw [if_neg hm]; exact hrest

/-- Clean 2-Panel Echelon + 4 Forced Neighbors Rank Bound (`4 + gs_clean.length ≤ W_ker.length`):
    Builds an echelon basis `gs_clean` of `W_ker.map (cleanVec k1 k2)` on `Fin 32` and combines its
    diagonal pivots (inside `inClean12 k1 k2`) with `unitVec f_0..f_3` (outside `inClean12 k1 k2`)! -/
theorem clean_echelon_plus_f4 (k1 k2 : Fin 4) (W_ker : List LinVec)
    (f0 f1 f2 f3 : Fin 32)
    (hnd_f : NoDup [f0, f1, f2, f3])
    (hfc0 : inClean12 k1 k2 f0 = false)
    (hfc1 : inClean12 k1 k2 f1 = false)
    (hfc2 : inClean12 k1 k2 f2 = false)
    (hfc3 : inClean12 k1 k2 f3 = false)
    (hf_sp0 : InSpan linXorMod W_ker (unitVec f0))
    (hf_sp1 : InSpan linXorMod W_ker (unitVec f1))
    (hf_sp2 : InSpan linXorMod W_ker (unitVec f2))
    (hf_sp3 : InSpan linXorMod W_ker (unitVec f3)) :
    ∃ gs_clean : List LinVec,
      4 + gs_clean.length ≤ W_ker.length ∧
      (∀ w ∈ W_ker, InSpan linXorMod gs_clean (cleanVec k1 k2 w)) := by
  let P_clean (u : NatVec) : Prop := ∃ w ∈ W_ker, u = linToNat (cleanVec k1 k2 w)
  have hP_supp : ∀ u, P_clean u → SuppLt 32 u := by
    rintro _ ⟨w, _, rfl⟩; exact suppLt_linToNat _
  obtain ⟨hd_cl, hQ_cl, hsp_cl⟩ := buildEchelon_props 32 P_clean hP_supp
  let cleanPivs := (extendEchelon 32 P_clean 32 [] []).1
  let cleanBasisNV := (extendEchelon 32 P_clean 32 [] []).2
  change IsDiagBasis 32 cleanPivs cleanBasisNV at hd_cl
  let gs_clean := cleanBasisNV.map natToLin
  let d_clean := cleanBasisNV.length
  have hgs_len : gs_clean.length = d_clean := by simp [gs_clean, d_clean]
  have hw_span : ∀ w ∈ W_ker, InSpan linXorMod gs_clean (cleanVec k1 k2 w) := by
    intro w hw
    let u := linToNat (cleanVec k1 k2 w)
    have hu_eq : u = projBasis cleanPivs cleanBasisNV u := hsp_cl u ⟨w, hw, rfl⟩
    have hu_sp : InSpan nvXorMod cleanBasisNV u := by rw [hu_eq]; exact projBasis_inSpan _ _ _
    have hlin := natToLin_inSpan_map cleanBasisNV hu_sp
    dsimp only [u] at hlin
    rw [natToLin_linToNat] at hlin
    exact hlin
  have hb_outside0 : ∀ b ∈ cleanBasisNV, ∀ i (hi : i < 32), inClean12 k1 k2 ⟨i, hi⟩ = false → b i = false := by
    apply hQ_cl (fun b => ∀ i (hi : i < 32), inClean12 k1 k2 ⟨i, hi⟩ = false → b i = false)
    · intro _ _ _; rfl
    · intro x y hx hy i hi hfc; dsimp [nvAdd]; rw [hx i hi hfc, hy i hi hfc]; rfl
    · rintro _ ⟨w, _, rfl⟩ i hi hfc
      unfold linToNat cleanVec; rw [dif_pos hi, if_neg (by rw [hfc]; simp)]
  have hpiv_inClean : ∀ t, (ht : t < d_clean) →
      inClean12 k1 k2 ⟨nthDef 0 cleanPivs t, hd_cl.2.2.1 _ (nthDef_mem 0 cleanPivs t (by rw [hd_cl.1]; exact ht))⟩ = true := by
    intro t ht
    let pt := nthDef 0 cleanPivs t
    have hpt32 : pt < 32 := hd_cl.2.2.1 _ (nthDef_mem 0 cleanPivs t (by rw [hd_cl.1]; exact ht))
    cases hcc : inClean12 k1 k2 ⟨pt, hpt32⟩
    · exfalso
      have hb_mem : nthDef nvZero cleanBasisNV t ∈ cleanBasisNV := nthDef_mem nvZero cleanBasisNV t ht
      have hbf := hb_outside0 _ hb_mem pt hpt32 hcc
      have hbt := hd_cl.2.2.2.2 t t ht ht
      simp only [beq_self_eq_true] at hbt
      dsimp [pt] at hbf
      rw [hbt] at hbf; cases hbf
    · rfl
  have hb_lift : ∀ b ∈ cleanBasisNV, ∃ v, InSpan linXorMod W_ker v ∧ b = linToNat (cleanVec k1 k2 v) := by
    apply hQ_cl (fun b => ∃ v, InSpan linXorMod W_ker v ∧ b = linToNat (cleanVec k1 k2 v))
    · refine ⟨vZero, inSpan_zero linXorMod W_ker, ?_⟩
      funext i; unfold nvZero linToNat
      by_cases hi : i < 32
      · rw [dif_pos hi, cleanVec_zero]; rfl
      · rw [dif_neg hi]
    · rintro x y ⟨vx, hsx, rfl⟩ ⟨vy, hsy, rfl⟩
      refine ⟨vAdd vx vy, inSpan_add linXorMod W_ker hsx hsy, ?_⟩
      funext i; unfold nvAdd linToNat
      by_cases hi : i < 32
      · rw [dif_pos hi, dif_pos hi, dif_pos hi, cleanVec_add]; rfl
      · rw [dif_neg hi, dif_neg hi, dif_neg hi]; rfl
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨w, inSpan_mem linXorMod W_ker hw, rfl⟩
  have hex_vs : ∀ s, s < d_clean → ∃ v, InSpan linXorMod W_ker v ∧
      linToNat (cleanVec k1 k2 v) = nthDef nvZero cleanBasisNV s := by
    intro s hs
    obtain ⟨v, hsv, heq⟩ := hb_lift _ (nthDef_mem nvZero cleanBasisNV s hs)
    exact ⟨v, hsv, heq.symm⟩
  let clearF (v : LinVec) : LinVec :=
    vAdd v (vAdd (vAdd (vScale (v f0) (unitVec f0)) (vScale (v f1) (unitVec f1)))
                 (vAdd (vScale (v f2) (unitVec f2)) (vScale (v f3) (unitVec f3))))
  have hclearF_span : ∀ {v : LinVec}, InSpan linXorMod W_ker v → InSpan linXorMod W_ker (clearF v) := by
    intro v hv
    apply inSpan_add linXorMod W_ker hv
    apply inSpan_add linXorMod W_ker
    · exact inSpan_add linXorMod W_ker (inSpan_vScale W_ker _ hf_sp0) (inSpan_vScale W_ker _ hf_sp1)
    · exact inSpan_add linXorMod W_ker (inSpan_vScale W_ker _ hf_sp2) (inSpan_vScale W_ker _ hf_sp3)
  rcases hnd_f with ⟨hf0_nin, hf1_nin, hf2_nin, hf3_nin, _⟩
  have hf01 : f0 ≠ f1 := fun h => hf0_nin (by simp [h])
  have hf02 : f0 ≠ f2 := fun h => hf0_nin (by simp [h])
  have hf03 : f0 ≠ f3 := fun h => hf0_nin (by simp [h])
  have hf12 : f1 ≠ f2 := fun h => hf1_nin (by simp [h])
  have hf13 : f1 ≠ f3 := fun h => hf1_nin (by simp [h])
  have hf23 : f2 ≠ f3 := fun h => hf2_nin (by simp [h])
  have hclearF_evalF : ∀ v : LinVec,
      clearF v f0 = false ∧ clearF v f1 = false ∧ clearF v f2 = false ∧ clearF v f3 = false := by
    intro v
    dsimp [clearF, vAdd, vScale, unitVec]
    rw [beq_true_of_eq' (rfl : f0 = f0), beq_false_of_ne' hf01, beq_false_of_ne' hf02, beq_false_of_ne' hf03,
        beq_false_of_ne' (Ne.symm hf01), beq_true_of_eq' (rfl : f1 = f1), beq_false_of_ne' hf12, beq_false_of_ne' hf13,
        beq_false_of_ne' (Ne.symm hf02), beq_false_of_ne' (Ne.symm hf12), beq_true_of_eq' (rfl : f2 = f2), beq_false_of_ne' hf23,
        beq_false_of_ne' (Ne.symm hf03), beq_false_of_ne' (Ne.symm hf13), beq_false_of_ne' (Ne.symm hf23), beq_true_of_eq' (rfl : f3 = f3)]
    simp [Bool.and_true, Bool.and_false, bxor_false, false_bxor, bxor_self]
  have hclearF_evalClean : ∀ (v : LinVec) (c : Fin 32), inClean12 k1 k2 c = true → clearF v c = v c := by
    intro v c hc
    have hcf0 : c ≠ f0 := fun he => by rw [he, hfc0] at hc; cases hc
    have hcf1 : c ≠ f1 := fun he => by rw [he, hfc1] at hc; cases hc
    have hcf2 : c ≠ f2 := fun he => by rw [he, hfc2] at hc; cases hc
    have hcf3 : c ≠ f3 := fun he => by rw [he, hfc3] at hc; cases hc
    dsimp [clearF, vAdd, vScale, unitVec]
    rw [beq_false_of_ne' hcf0, beq_false_of_ne' hcf1, beq_false_of_ne' hcf2, beq_false_of_ne' hcf3]
    simp [Bool.and_false, bxor_self, bxor_false]
  let clVecs : List LinVec := (List.range d_clean).map (fun s =>
    if hs : s < d_clean then clearF (Classical.choose (hex_vs s hs)) else vZero)
  let allVecs : List LinVec := [unitVec f0, unitVec f1, unitVec f2, unitVec f3] ++ clVecs
  have hall_len : allVecs.length = 4 + d_clean := by simp [allVecs, clVecs]; omega
  have hnth_range_cl : ∀ s (hs : s < d_clean),
      nthDef vZero clVecs s = clearF (Classical.choose (hex_vs s hs)) := by
    suffices ∀ (n : Nat) (g : Nat → LinVec) (i : Nat), i < n → nthDef vZero ((List.range n).map g) i = g i by
      intro s hs; rw [this d_clean _ s hs, dif_pos hs]
    intro n g i hi
    induction n generalizing i with
    | zero => omega
    | succ n ihn =>
      rw [List.range_succ, List.map_append]
      by_cases hin : i < n
      · rw [nthDef_append_left_cw vZero _ _ i (by simp [hin]), ihn i hin]
      · have hieq : i = n := by omega
        rw [hieq]
        have hlr : ((List.range n).map g).length = n := by simp
        rw [nthDef_append_right_cw vZero _ _ n (by simp), hlr, Nat.sub_self]; rfl
  let fList := [f0, f1, f2, f3]
  let evalAll (j : Nat) (v : LinVec) : Bool :=
    if j < 4 then v (nthDef f0 fList j)
    else if hjd : j - 4 < d_clean then
      v ⟨nthDef 0 cleanPivs (j - 4), hd_cl.2.2.1 _ (nthDef_mem 0 cleanPivs (j - 4) (by rw [hd_cl.1]; omega))⟩
    else false
  have hpiv_all : ∀ s t, s < allVecs.length → t < allVecs.length →
      evalAll t (nthDef vZero allVecs s) = (s == t) := by
    intro s t hs ht
    rw [hall_len] at hs ht
    by_cases hs4 : s < 4
    · rw [nthDef_append_left_cw vZero _ _ s (by simp; exact hs4)]
      have hs_eq : nthDef vZero [unitVec f0, unitVec f1, unitVec f2, unitVec f3] s = unitVec (nthDef f0 fList s) := by
        have hc : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
        rcases hc with rfl | rfl | rfl | rfl <;> rfl
      rw [hs_eq]
      by_cases ht4 : t < 4
      · dsimp only [evalAll]; rw [if_pos ht4]; unfold unitVec
        have hsc : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
        have htc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
        rcases hsc with rfl | rfl | rfl | rfl <;> rcases htc with rfl | rfl | rfl | rfl <;>
          simp [fList, beq_false_of_ne', hf01, hf02, hf03, hf12, hf13, hf23,
                Ne.symm hf01, Ne.symm hf02, Ne.symm hf03, Ne.symm hf12, Ne.symm hf13, Ne.symm hf23]
      · have htd : t - 4 < d_clean := by omega
        dsimp only [evalAll]; rw [if_neg ht4, dif_pos htd]
        let pt : Fin 32 := ⟨nthDef 0 cleanPivs (t - 4), hd_cl.2.2.1 _ (nthDef_mem 0 cleanPivs (t - 4) (by rw [hd_cl.1]; omega))⟩
        have hpt_clean : inClean12 k1 k2 pt = true := hpiv_inClean (t - 4) htd
        have hfs_clean : inClean12 k1 k2 (nthDef f0 fList s) = false := by
          have hsc : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
          rcases hsc with rfl | rfl | rfl | rfl
          · exact hfc0
          · exact hfc1
          · exact hfc2
          · exact hfc3
        have hne_pt : pt ≠ nthDef f0 fList s := fun he => by rw [he, hfs_clean] at hpt_clean; cases hpt_clean
        rw [beq_false_of_ne' (by omega : s ≠ t)]
        exact beq_false_of_ne' hne_pt
    · have hsd : s - 4 < d_clean := by omega
      rw [nthDef_append_right_cw vZero _ _ s (by simp; omega)]
      change evalAll t (nthDef vZero clVecs (s - 4)) = (s == t)
      rw [hnth_range_cl (s - 4) hsd]
      let vs := Classical.choose (hex_vs (s - 4) hsd)
      obtain ⟨_, hvs_eq⟩ := Classical.choose_spec (hex_vs (s - 4) hsd)
      by_cases ht4 : t < 4
      · dsimp only [evalAll]; rw [if_pos ht4, beq_false_of_ne' (by omega : s ≠ t)]
        obtain ⟨e0, e1, e2, e3⟩ := hclearF_evalF vs
        have htc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
        rcases htc with rfl | rfl | rfl | rfl
        · exact e0
        · exact e1
        · exact e2
        · exact e3
      · have htd : t - 4 < d_clean := by omega
        dsimp only [evalAll]; rw [if_neg ht4, dif_pos htd]
        let pt : Fin 32 := ⟨nthDef 0 cleanPivs (t - 4), hd_cl.2.2.1 _ (nthDef_mem 0 cleanPivs (t - 4) (by rw [hd_cl.1]; omega))⟩
        have hpt_clean : inClean12 k1 k2 pt = true := hpiv_inClean (t - 4) htd
        rw [hclearF_evalClean vs pt hpt_clean]
        have hcv : cleanVec k1 k2 vs pt = vs pt := by unfold cleanVec; rw [if_pos hpt_clean]
        have hln : linToNat (cleanVec k1 k2 vs) pt.val = cleanVec k1 k2 vs pt := by
          unfold linToNat; rw [dif_pos pt.isLt]
        rw [← hcv, ← hln, hvs_eq]
        have hd_eq := hd_cl.2.2.2.2 (s - 4) (t - 4) hsd htd
        dsimp [pt]; rw [hd_eq]
        by_cases hst : s = t
        · subst hst; simp
        · rw [beq_false_of_ne' hst, beq_false_of_ne' (by omega)]
  have h4d_le : allVecs.length ≤ W_ker.length := by
    apply pivots_le_length linXorMod W_ker allVecs evalAll
    · intro j; dsimp [evalAll]
      by_cases hj4 : j < 4
      · rw [if_pos hj4]; rfl
      · rw [if_neg hj4]
        by_cases hjd : j - 4 < d_clean
        · rw [dif_pos hjd]; rfl
        · rw [dif_neg hjd]
    · intro j x y; dsimp [evalAll]
      by_cases hj4 : j < 4
      · rw [if_pos hj4, if_pos hj4, if_pos hj4]; rfl
      · rw [if_neg hj4, if_neg hj4, if_neg hj4]
        by_cases hjd : j - 4 < d_clean
        · rw [dif_pos hjd, dif_pos hjd, dif_pos hjd]; rfl
        · rw [dif_neg hjd, dif_neg hjd, dif_neg hjd]; rfl
    · exact hpiv_all
    · intro v hv
      rcases List.mem_append.mp hv with hf4 | hcl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf4
        rcases hf4 with rfl | rfl | rfl | rfl
        · exact hf_sp0
        · exact hf_sp1
        · exact hf_sp2
        · exact hf_sp3
      · rw [List.mem_map] at hcl
        obtain ⟨s, hs_mem, rfl⟩ := hcl
        rw [List.mem_range] at hs_mem
        rw [dif_pos hs_mem]
        exact hclearF_span (Classical.choose_spec (hex_vs s hs_mem)).1
  rw [hall_len, ← hgs_len] at h4d_le
  exact ⟨gs_clean, h4d_le, hw_span⟩

theorem iota_comb_masked_inSpan {u0 u1 us : Fin 32}
    (initQs : List QuadForm) (wedges : List (LinVec × LinVec)) (W_ker : List LinVec)
    (hinit0 : ∀ q ∈ initQs, ∀ x : Fin 32, q us x = false)
    (hw_sp : ∀ uv ∈ wedges, InSpan linXorMod W_ker (maskNoU u0 u1 uv.1) ∧
                            InSpan linXorMod W_ker (maskNoU u0 u1 uv.2)) :
    ∀ mask : Nat,
      InSpan linXorMod W_ker
        (maskNoU u0 u1 (iota (comb quadXorMod (initQs ++ wedges.map (fun uv => wedge uv.1 uv.2)) mask) us)) := by
  let allQs := initQs ++ wedges.map (fun uv => wedge uv.1 uv.2)
  have hgen : ∀ q ∈ allQs, InSpan linXorMod W_ker (maskNoU u0 u1 (iota q us)) := by
    intro q hq
    rcases List.mem_append.mp hq with hi | hw
    · have hz : maskNoU u0 u1 (iota q us) = vZero := by
        funext c; unfold maskNoU iota
        rw [hinit0 q hi c]; split <;> rfl
      rw [hz]; exact inSpan_zero linXorMod W_ker
    · rw [List.mem_map] at hw
      obtain ⟨uv, huv, rfl⟩ := hw
      obtain ⟨h1, h2⟩ := hw_sp uv huv
      rw [iota_wedge, maskNoU_add, maskNoU_vScale, maskNoU_vScale]
      exact inSpan_add linXorMod W_ker (inSpan_vScale W_ker _ h2) (inSpan_vScale W_ker _ h1)
  suffices ∀ (qs : List QuadForm) (m : Nat),
      (∀ q ∈ qs, InSpan linXorMod W_ker (maskNoU u0 u1 (iota q us))) →
      InSpan linXorMod W_ker (maskNoU u0 u1 (iota (comb quadXorMod qs m) us)) by
    intro mask; exact this allQs mask hgen
  intro qs m hqs
  induction qs generalizing m with
  | nil =>
    change InSpan linXorMod W_ker (maskNoU u0 u1 vZero)
    rw [maskNoU_zero]; exact inSpan_zero linXorMod W_ker
  | cons q tl ih =>
    simp only [comb]
    have htl := ih (m / 2) (fun x hx => hqs x (List.Mem.tail _ hx))
    by_cases hm : (m % 2 == 1) = true
    · rw [if_pos hm]
      have hiota_add : iota (qAdd q (comb quadXorMod tl (m / 2))) us =
          vAdd (iota q us) (iota (comb quadXorMod tl (m / 2)) us) := rfl
      change InSpan linXorMod W_ker (maskNoU u0 u1 (iota (qAdd q _) us))
      rw [hiota_add, maskNoU_add]
      exact inSpan_add linXorMod W_ker (hqs q (List.Mem.head _)) htl
    · rw [if_neg hm]; exact htl

theorem myFilterMap_qOfPoly_mem_imp {mem : Mem} {xs : List Nat} {q : QuadForm}
    (hq : q ∈ myFilterMap (fun a => (memGet mem a).map qOfPoly) xs) :
    ∃ a ∈ xs, ∃ v, memGet mem a = some v ∧ q = qOfPoly v := by
  induction xs with
  | nil => cases hq
  | cons a tl ih =>
    simp only [myFilterMap] at hq
    cases hm : memGet mem a with
    | none =>
      rw [hm] at hq; simp at hq
      obtain ⟨b, hb, v, hv, rfl⟩ := ih hq
      exact ⟨b, List.Mem.tail _ hb, v, hv, rfl⟩
    | some v =>
      rw [hm] at hq; simp only [Option.map_some, List.mem_cons] at hq
      rcases hq with rfl | hrest
      · exact ⟨a, List.Mem.head _, v, hm, rfl⟩
      · obtain ⟨b, hb, w, hw, rfl⟩ := ih hrest
        exact ⟨b, List.Mem.tail _ hb, w, hw, rfl⟩

/-- Core `liveTau` Lower Bound: whenever `U_tau := unreadIdxs p.inputs ops1` has length `u ∈ {1, 2}`,
    `liveTau ops2 p.outputs` has length `≥ u + 20`! -/
theorem liveTau_len_ge_add_20 (p : Program) (ops1 ops2 : List Inst)
    {memTau finalMem : Mem} {c1 opsCost : Nat}
    (hlen_in : p.inputs.length = 32)
    (hnd_in : NoDup p.inputs)
    (hrun1 : runOps (List.zip p.inputs (symbolicInputs 4)) 0 ops1 = some (memTau, c1))
    (hrun2 : runOps memTau c1 ops2 = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (hu_len : (unreadIdxs p.inputs ops1).length = 1 ∨ (unreadIdxs p.inputs ops1).length = 2) :
    (liveTau ops2 p.outputs).length ≥ (unreadIdxs p.inputs ops1).length + 20 := by
  let initMem := List.zip p.inputs (symbolicInputs 4)
  let U_tau := unreadIdxs p.inputs ops1
  let U_addrs := U_tau.map (fun u => nthDef 0 p.inputs u.val)
  let lt := liveTau ops2 p.outputs
  let liveInU := lt.filter (fun a => decide (a ∈ U_addrs))
  let liveRest := lt.filter (fun a => decide (a ∉ U_addrs))
  have hpart_lt : lt.length = liveInU.length + liveRest.length :=
    filter_partition_length
      (fun a => decide (a ∈ U_addrs))
      (fun a => decide (a ∉ U_addrs))
      lt
      (fun a _ => by
        by_cases h : a ∈ U_addrs
        · rw [decide_eq_true h, decide_eq_false (fun hn => hn h)]; rfl
        · rw [decide_eq_false h, decide_eq_true h]; rfl)
  have hnd_U : NoDup U_addrs :=
    noDup_map_inputs hlen_in hnd_in U_tau (noDup_filter _ (noDup_finList 32))
  have hU_sub : ∀ a ∈ U_addrs, a ∈ liveInU := by
    intro a ha
    rw [List.mem_map] at ha
    obtain ⟨u, hu, rfl⟩ := ha
    have hiso := unread_isolation_at_tau p ops1 ops2 hlen_in hrun1 hrun2 hcol hu
    exact mem_filter_of _ hiso.2.1 (decide_eq_true (List.mem_map.mpr ⟨u, hu, rfl⟩))
  have hu_le_inU : U_tau.length ≤ liveInU.length := by
    have h := noDup_sublist_le 0 hnd_U hU_sub
    simpa [U_addrs] using h
  -- Extract `(u0, u1)` representing `U_tau`:
  have hex_pair : ∃ u0 u1 : Fin 32,
      u0 ∈ U_tau ∧ u1 ∈ U_tau ∧ (∀ u ∈ U_tau, u = u0 ∨ u = u1) := by
    have hu_len' : U_tau.length = 1 ∨ U_tau.length = 2 := hu_len
    rcases hu_len' with h1 | h2
    · cases hU : U_tau with
      | nil => rw [hU] at h1; simp at h1
      | cons x0 tl =>
        cases tl with
        | nil =>
          refine ⟨x0, x0, List.Mem.head _, List.Mem.head _, ?_⟩
          intro u hu; simp at hu; exact Or.inl hu
        | cons _ _ => rw [hU] at h1; simp at h1
    · cases hU : U_tau with
      | nil => rw [hU] at h2; simp at h2
      | cons x0 tl =>
        cases tl with
        | nil => rw [hU] at h2; simp at h2
        | cons x1 tl2 =>
          cases tl2 with
          | nil =>
            refine ⟨x0, x1, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), ?_⟩
            intro u hu; simp at hu; exact hu
          | cons _ _ => rw [hU] at h2; simp at h2
  obtain ⟨u0, u1, hu0_in, hu1_in, hU_cover⟩ := hex_pair
  obtain ⟨hk12, hu0_nc, hu1_nc, htrs_len, hnd_f, htrs_props⟩ := pickCleanConfig_props u0 u1
  let k1 := (pickCleanConfig u0 u1).1
  let k2 := (pickCleanConfig u0 u1).2.1
  let trs := (pickCleanConfig u0 u1).2.2
  change k1 ≠ k2 at hk12
  change inClean12 k1 k2 u0 = false at hu0_nc
  change inClean12 k1 k2 u1 = false at hu1_nc
  change trs.length = 4 at htrs_len
  -- Hybrid cells on `liveRest` (`H = liveRest.length`):
  let hybEntry (a : Nat) : QuadForm × LinVec :=
    match memGet memTau a with
    | some v => (projQ k1 k2 (qOfPoly v), maskNoU u0 u1 (lOfPoly v))
    | none => (qZero, vZero)
  let hyb : List (QuadForm × LinVec) := liveRest.map hybEntry
  let H := hyb.length
  have hH_eq : H = liveRest.length := by simp [H, hyb]
  let initQs : List QuadForm := myFilterMap (fun a => (memGet memTau a).map qOfPoly) liveRest
  have hvd_tau : ∀ a v, memGet memTau a = some v → ValidDeg v :=
    runOps_preserves_validDeg ops1 hrun1 (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1)
  -- Initial invariant at `memTau` for every `a ∈ liveAt ops2 p.outputs`:
  have hcell_tau : ∀ a ∈ liveAt ops2 p.outputs, ∀ v, memGet memTau a = some v →
      InSpan quadXorMod initQs (qOfPoly v) ∧
      ∃ μ, SuppLt H μ ∧
        maskNoU u0 u1 (lOfPoly v) = hybLin hyb μ ∧
        InSpan quadXorMod ([] : List QuadForm) (qAdd (projQ k1 k2 (qOfPoly v)) (hybQuad hyb μ)) := by
    intro a ha v hm
    have ha_lt : a ∈ lt := (mem_dedupNat _).mpr ha
    by_cases haU : a ∈ U_addrs
    · rw [List.mem_map] at haU
      obtain ⟨x, hxU, rfl⟩ := haU
      have hiso := unread_isolation_at_tau p ops1 ops2 hlen_in hrun1 hrun2 hcol hxU
      have hm_init : memGet initMem (nthDef 0 p.inputs x.val) = some v := by
        rw [← runOps_not_dst_eq ops1 hrun1 hiso.1]; exact hm
      have hqz : qOfPoly v = qZero := (initMem_validDeg_and_qZero p.inputs _ v hm_init).2
      have hsym : (symbolicInputs 4).length = 32 := rfl
      obtain ⟨idx, hidx_lt, hk_eq, hv_eq⟩ := memGet_zip_index (by omega) hm_init
      rw [hlen_in] at hidx_lt
      have hidx_eq : idx = x.val :=
        nthDef_inj_of_noDup 0 p.inputs hnd_in idx x.val (by omega) (by omega) hk_eq
      subst hidx_eq
      have hmask0 : maskNoU u0 u1 (lOfPoly v) = vZero := by
        funext c; unfold maskNoU
        by_cases hc : ((c == u0) || (c == u1)) = true
        · rw [if_pos hc]; rfl
        · rw [if_neg hc]
          rw [← hv_eq, lOfPoly_symbolicInputs4 x.isLt c]
          rcases hU_cover x hxU with rfl | rfl
          · have hne : x.val ≠ c.val := fun hv => hc (by rw [Fin.ext hv.symm]; simp)
            exact beq_false_of_ne' hne
          · have hne : x.val ≠ c.val := fun hv => hc (by rw [Fin.ext hv.symm]; simp)
            exact beq_false_of_ne' hne
      refine ⟨by rw [hqz]; exact inSpan_zero quadXorMod initQs,
              nvZero, suppLt_zero H,
              by rw [hmask0, hybLin_zero],
              by rw [hqz, projQ_zero, hybQuad_zero, qAdd_zero_cw]; exact inSpan_zero quadXorMod []⟩
    · have ha_rest : a ∈ liveRest := mem_filter_of _ ha_lt (decide_eq_true haU)
      obtain ⟨k, hk_lt, hk_eq⟩ := exists_nthDef_of_mem 0 liveRest ha_rest
      have hk_H : k < H := by rw [hH_eq]; exact hk_lt
      have hnth_hyb : nthDef (qZero, vZero) hyb k = (projQ k1 k2 (qOfPoly v), maskNoU u0 u1 (lOfPoly v)) := by
        rw [nthDef_map 0 (qZero, vZero) hybEntry liveRest k hk_lt, hk_eq]
        dsimp [hybEntry]; rw [hm]
      obtain ⟨hq_u, hl_u⟩ := hyb_unit hyb k hk_H
      rw [hnth_hyb] at hq_u hl_u
      refine ⟨inSpan_mem quadXorMod initQs (mem_myFilterMap_of _ ha_rest (by simp [hm])),
              nvUnit k, suppLt_unit hk_H, hl_u.symm, ?_⟩
      rw [hq_u, qAdd_self_cw]; exact inSpan_zero quadXorMod []
  -- Forward trace across `ops2`:
  have htrace : ∃ (mulWedges2 : List (LinVec × LinVec)) (mulKerMasks : List NatVec),
      (∀ μ ∈ mulKerMasks, SuppLt H μ ∧
        InSpan quadXorMod (mulWedges2.map (fun uv => projQ k1 k2 (wedge uv.1 uv.2))) (hybQuad hyb μ)) ∧
      (∀ uv ∈ mulWedges2,
        (∃ μ1 ∈ mulKerMasks, maskNoU u0 u1 uv.1 = hybLin hyb μ1) ∧
        (∃ μ2 ∈ mulKerMasks, maskNoU u0 u1 uv.2 = hybLin hyb μ2)) ∧
      (∀ a ∈ p.outputs, ∀ v, memGet finalMem a = some v →
        InSpan quadXorMod (initQs ++ mulWedges2.map (fun uv => wedge uv.1 uv.2)) (qOfPoly v) ∧
        ∃ μ, SuppLt H μ ∧
          InSpan quadXorMod (mulWedges2.map (fun uv => projQ k1 k2 (wedge uv.1 uv.2)))
            (qAdd (projQ k1 k2 (qOfPoly v)) (hybQuad hyb μ))) := by
    suffices ∀ (ops : List Inst) (mem : Mem) (cost : Nat)
        (wedges : List (LinVec × LinVec)) (kerMasks : List NatVec),
        runOps mem cost ops = some (finalMem, opsCost) →
        (∀ a v, memGet mem a = some v → ValidDeg v) →
        (∀ μ ∈ kerMasks, SuppLt H μ ∧
          InSpan quadXorMod (wedges.map (fun uv => projQ k1 k2 (wedge uv.1 uv.2))) (hybQuad hyb μ)) →
        (∀ uv ∈ wedges,
          (∃ μ1 ∈ kerMasks, maskNoU u0 u1 uv.1 = hybLin hyb μ1) ∧
          (∃ μ2 ∈ kerMasks, maskNoU u0 u1 uv.2 = hybLin hyb μ2)) →
        (∀ a ∈ liveAt ops p.outputs, ∀ v, memGet mem a = some v →
          InSpan quadXorMod (initQs ++ wedges.map (fun uv => wedge uv.1 uv.2)) (qOfPoly v) ∧
          ∃ μ, SuppLt H μ ∧
            maskNoU u0 u1 (lOfPoly v) = hybLin hyb μ ∧
            InSpan quadXorMod (wedges.map (fun uv => projQ k1 k2 (wedge uv.1 uv.2)))
              (qAdd (projQ k1 k2 (qOfPoly v)) (hybQuad hyb μ))) →
        ∃ (mulWedges2 : List (LinVec × LinVec)) (mulKerMasks : List NatVec),
          (∀ μ ∈ mulKerMasks, SuppLt H μ ∧
            InSpan quadXorMod (mulWedges2.map (fun uv => projQ k1 k2 (wedge uv.1 uv.2))) (hybQuad hyb μ)) ∧
          (∀ uv ∈ mulWedges2,
            (∃ μ1 ∈ mulKerMasks, maskNoU u0 u1 uv.1 = hybLin hyb μ1) ∧
            (∃ μ2 ∈ mulKerMasks, maskNoU u0 u1 uv.2 = hybLin hyb μ2)) ∧
          (∀ a ∈ p.outputs, ∀ v, memGet finalMem a = some v →
            InSpan quadXorMod (initQs ++ mulWedges2.map (fun uv => wedge uv.1 uv.2)) (qOfPoly v) ∧
            ∃ μ, SuppLt H μ ∧
              InSpan quadXorMod (mulWedges2.map (fun uv => projQ k1 k2 (wedge uv.1 uv.2)))
                (qAdd (projQ k1 k2 (qOfPoly v)) (hybQuad hyb μ))) by
      apply this ops2 memTau c1 [] [] hrun2 hvd_tau
        (fun _ h => by cases h) (fun _ h => by cases h)
      intro a ha v hm
      obtain ⟨hq_i, μ, hs, hl, hq_p⟩ := hcell_tau a ha v hm
      simp only [List.map_nil, List.append_nil]
      exact ⟨hq_i, μ, hs, hl, hq_p⟩
    intro ops
    induction ops with
    | nil =>
      intro mem _ wedges kerMasks hrun _ hker hwed hcell
      simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hrun
      rcases hrun with ⟨rfl, _⟩
      refine ⟨wedges, kerMasks, hker, hwed, ?_⟩
      intro a ha v hm
      obtain ⟨hq_f, μ, hs, _, hq_p⟩ := hcell a (mem_liveAt_nil ha) v hm
      exact ⟨hq_f, μ, hs, hq_p⟩
    | cons inst rest ih =>
      intro mem cost wedges kerMasks hrun hvd hker hwed hcell
      unfold runOps at hrun
      cases hs : stepInst mem cost inst with
      | none => rw [hs] at hrun; cases hrun
      | some mc =>
        rcases mc with ⟨mem', cost'⟩
        rw [hs] at hrun
        have hvd' := stepInst_preserves_validDeg hvd hs
        cases inst with
        | copy dst src =>
          obtain ⟨vs, hm, hmem_eq⟩ := stepInst_copy_inv hs
          obtain ⟨hq_s, μs, hsup_s, hl_s, hqp_s⟩ := hcell src (mem_liveAt_of_src rest p.outputs (by simp [instSrcs])) vs hm
          apply ih mem' cost' wedges kerMasks hrun hvd' hker hwed
          intro a ha v hm'
          by_cases had : a = dst
          · subst had; rw [hmem_eq, memGet_memSet_eq] at hm'; injection hm' with hveq; subst hveq
            exact ⟨hq_s, μs, hsup_s, hl_s, hqp_s⟩
          · rw [stepInst_other_eq hs had] at hm'
            exact hcell a (mem_liveAt_of_ne_dst rest p.outputs ha had) v hm'
        | add dst s1 s2 =>
          obtain ⟨v1, v2, hm1, hm2, hmem_eq⟩ := stepInst_add_inv hs
          obtain ⟨hq1, μ1, hsup1, hl1, hqp1⟩ := hcell s1 (mem_liveAt_of_src rest p.outputs (by simp [instSrcs])) v1 hm1
          obtain ⟨hq2, μ2, hsup2, hl2, hqp2⟩ := hcell s2 (mem_liveAt_of_src rest p.outputs (by simp [instSrcs])) v2 hm2
          apply ih mem' cost' wedges kerMasks hrun hvd' hker hwed
          intro a ha v hm'
          by_cases had : a = dst
          · subst had; rw [hmem_eq, memGet_memSet_eq] at hm'; injection hm' with hveq; subst hveq
            refine ⟨by rw [qOfPoly_polyAdd]; exact inSpan_add quadXorMod _ hq1 hq2,
                    nvAdd μ1 μ2, suppLt_add hsup1 hsup2,
                    by rw [lOfPoly_polyAdd, maskNoU_add, hl1, hl2, hybLin_add], ?_⟩
            rw [qOfPoly_polyAdd, projQ_add, hybQuad_add, qAdd_four_cw]
            exact inSpan_add quadXorMod _ hqp1 hqp2
          · rw [stepInst_other_eq hs had] at hm'
            exact hcell a (mem_liveAt_of_ne_dst rest p.outputs ha had) v hm'
        | sub dst s1 s2 =>
          obtain ⟨v1, v2, hm1, hm2, hmem_eq⟩ := stepInst_sub_inv hs
          obtain ⟨hq1, μ1, hsup1, hl1, hqp1⟩ := hcell s1 (mem_liveAt_of_src rest p.outputs (by simp [instSrcs])) v1 hm1
          obtain ⟨hq2, μ2, hsup2, hl2, hqp2⟩ := hcell s2 (mem_liveAt_of_src rest p.outputs (by simp [instSrcs])) v2 hm2
          apply ih mem' cost' wedges kerMasks hrun hvd' hker hwed
          intro a ha v hm'
          by_cases had : a = dst
          · subst had; rw [hmem_eq, memGet_memSet_eq] at hm'; injection hm' with hveq; subst hveq
            refine ⟨by rw [qOfPoly_polySub]; exact inSpan_add quadXorMod _ hq1 hq2,
                    nvAdd μ1 μ2, suppLt_add hsup1 hsup2,
                    by rw [lOfPoly_polySub, maskNoU_add, hl1, hl2, hybLin_add], ?_⟩
            rw [qOfPoly_polySub, projQ_add, hybQuad_add, qAdd_four_cw]
            exact inSpan_add quadXorMod _ hqp1 hqp2
          · rw [stepInst_other_eq hs had] at hm'
            exact hcell a (mem_liveAt_of_ne_dst rest p.outputs ha had) v hm'
        | mul dst s1 s2 =>
          obtain ⟨v1, v2, prod, hm1, hm2, hpm, hmem_eq⟩ := stepInst_mul_inv hs
          obtain ⟨_, hlz, hqw, hqz_imp⟩ := polyMulChecked_props (hvd s1 v1 hm1) (hvd s2 v2 hm2) hpm
          obtain ⟨_, μ1, hsup1, hl1, hqp1⟩ := hcell s1 (mem_liveAt_of_src rest p.outputs (by simp [instSrcs])) v1 hm1
          obtain ⟨_, μ2, hsup2, hl2, hqp2⟩ := hcell s2 (mem_liveAt_of_src rest p.outputs (by simp [instSrcs])) v2 hm2
          by_cases hqpz : qOfPoly prod = qZero
          · apply ih mem' cost' wedges kerMasks hrun hvd' hker hwed
            intro a ha v hm'
            by_cases had : a = dst
            · subst had; rw [hmem_eq, memGet_memSet_eq] at hm'; injection hm' with hveq; subst hveq
              refine ⟨by rw [hqpz]; exact inSpan_zero quadXorMod _,
                      nvZero, suppLt_zero H,
                      by rw [hlz, maskNoU_zero, hybLin_zero],
                      by rw [hqpz, projQ_zero, hybQuad_zero, qAdd_zero_cw]; exact inSpan_zero quadXorMod _⟩
            · rw [stepInst_other_eq hs had] at hm'
              exact hcell a (mem_liveAt_of_ne_dst rest p.outputs ha had) v hm'
          · obtain ⟨hqv1, hqv2⟩ := hqz_imp hqpz
            rw [hqv1, projQ_zero, zero_qAdd_cw] at hqp1
            rw [hqv2, projQ_zero, zero_qAdd_cw] at hqp2
            let wedges' := wedges ++ [(lOfPoly v1, lOfPoly v2)]
            let kerMasks' := μ1 :: μ2 :: kerMasks
            have hmono_p : ∀ {q : QuadForm},
                InSpan quadXorMod (wedges.map (fun uv => projQ k1 k2 (wedge uv.1 uv.2))) q →
                InSpan quadXorMod (wedges'.map (fun uv => projQ k1 k2 (wedge uv.1 uv.2))) q :=
              fun hq => inSpan_mono quadXorMod _
                (fun g hg => inSpan_mem quadXorMod _ (by rw [List.map_append]; exact List.mem_append_left _ hg)) hq
            have hmono_f : ∀ {q : QuadForm},
                InSpan quadXorMod (initQs ++ wedges.map (fun uv => wedge uv.1 uv.2)) q →
                InSpan quadXorMod (initQs ++ wedges'.map (fun uv => wedge uv.1 uv.2)) q :=
              fun hq => inSpan_mono quadXorMod _
                (fun g hg => inSpan_mem quadXorMod _ (by
                  rw [List.map_append, ← List.append_assoc]
                  exact List.mem_append_left _ hg)) hq
            have hker' : ∀ μ ∈ kerMasks', SuppLt H μ ∧
                InSpan quadXorMod (wedges'.map (fun uv => projQ k1 k2 (wedge uv.1 uv.2))) (hybQuad hyb μ) := by
              intro μ hμ; dsimp only [kerMasks'] at hμ
              cases hμ with
              | head => exact ⟨hsup1, hmono_p hqp1⟩
              | tail _ htl =>
                cases htl with
                | head => exact ⟨hsup2, hmono_p hqp2⟩
                | tail _ hr => obtain ⟨hs_r, hq_r⟩ := hker μ hr; exact ⟨hs_r, hmono_p hq_r⟩
            have hwed' : ∀ uv ∈ wedges',
                (∃ m1 ∈ kerMasks', maskNoU u0 u1 uv.1 = hybLin hyb m1) ∧
                (∃ m2 ∈ kerMasks', maskNoU u0 u1 uv.2 = hybLin hyb m2) := by
              intro uv huv
              rcases List.mem_append.mp huv with hold | hnew
              · obtain ⟨⟨m1, hm1k, e1⟩, ⟨m2, hm2k, e2⟩⟩ := hwed uv hold
                exact ⟨⟨m1, List.Mem.tail _ (List.Mem.tail _ hm1k), e1⟩,
                       ⟨m2, List.Mem.tail _ (List.Mem.tail _ hm2k), e2⟩⟩
              · simp at hnew; subst hnew
                exact ⟨⟨μ1, List.Mem.head _, hl1⟩, ⟨μ2, List.Mem.tail _ (List.Mem.head _), hl2⟩⟩
            apply ih mem' cost' wedges' kerMasks' hrun hvd' hker' hwed'
            intro a ha v hm'
            by_cases had : a = dst
            · subst had; rw [hmem_eq, memGet_memSet_eq] at hm'; injection hm' with hveq; subst hveq
              refine ⟨by rw [hqw]; apply inSpan_mem quadXorMod
                         dsimp [wedges']; rw [List.map_append]
                         exact List.mem_append_right _ (List.mem_append_right _ (List.Mem.head _)),
                      nvZero, suppLt_zero H,
                      by rw [hlz, maskNoU_zero, hybLin_zero],
                      by rw [hqw, hybQuad_zero, qAdd_zero_cw]; apply inSpan_mem quadXorMod
                         dsimp [wedges']; rw [List.map_append]
                         exact List.mem_append_right _ (List.Mem.head _)⟩
            · rw [stepInst_other_eq hs had] at hm'
              obtain ⟨hq_a, μa, hsup_a, hl_a, hqp_a⟩ := hcell a (mem_liveAt_of_ne_dst rest p.outputs ha had) v hm'
              exact ⟨hmono_f hq_a, μa, hsup_a, hl_a, hmono_p hqp_a⟩
  -- Apply `buildEchelon H` on `mulKerMasks`:
  obtain ⟨mulWedges2, mulKerMasks, hker_sp, hwedges_sp, hfin_sp⟩ := htrace
  let P_ker (μ : NatVec) : Prop := μ ∈ mulKerMasks
  obtain ⟨hd_ker, hQ_ker, hsp_ker⟩ := buildEchelon_props H P_ker (fun μ hμ => (hker_sp μ hμ).1)
  let kerPivs := (extendEchelon H P_ker H [] []).1
  let kerBasis := (extendEchelon H P_ker H [] []).2
  change IsDiagBasis H kerPivs kerBasis at hd_ker
  let nonPivs := (finList H).filter (fun i => decide (i.val ∉ kerPivs))
  let inPivs := (finList H).filter (fun i => decide (i.val ∈ kerPivs))
  let q_eff := nonPivs.length
  let W_ker : List LinVec := kerBasis.map (hybLin hyb)
  have hpart_H : inPivs.length + nonPivs.length = H := by
    have hp := filter_partition_length
      (fun (i : Fin H) => decide (i.val ∈ kerPivs))
      (fun (i : Fin H) => decide (i.val ∉ kerPivs))
      (finList H)
      (fun i _ => by
        by_cases h : i.val ∈ kerPivs
        · rw [decide_eq_true h, decide_eq_false (fun hn => hn h)]; rfl
        · rw [decide_eq_false h, decide_eq_true h]; rfl)
    rw [length_finList] at hp; exact hp.symm
  have hinPivs_eq : inPivs.length = W_ker.length := by
    simp only [W_ker, List.length_map]
    rw [← hd_ker.1]
    have hnd_in : NoDup inPivs := noDup_filter _ (noDup_finList H)
    have hnd_map : NoDup (inPivs.map Fin.val) := by
      suffices ∀ xs : List (Fin H), NoDup xs → NoDup (xs.map Fin.val) from this inPivs hnd_in
      intro xs hnd_x
      induction xs with
      | nil => trivial
      | cons x xtl ihx =>
        rcases hnd_x with ⟨hx, htl⟩
        refine ⟨?_, ihx htl⟩
        intro hm; rw [List.mem_map] at hm
        obtain ⟨y, hy, heq⟩ := hm
        exact hx (Fin.ext heq.symm ▸ hy)
    have hle1 : (inPivs.map Fin.val).length ≤ kerPivs.length :=
      noDup_sublist_le 0 hnd_map (fun p hp => by
        rw [List.mem_map] at hp; obtain ⟨i, hi, rfl⟩ := hp
        exact of_decide_eq_true (mem_filter_imp _ hi).2)
    have hle2 : kerPivs.length ≤ (inPivs.map Fin.val).length :=
      noDup_sublist_le 0 hd_ker.2.1 (fun p hp => by
        have hpH : p < H := hd_ker.2.2.1 p hp
        rw [List.mem_map]
        exact ⟨⟨p, hpH⟩, mem_filter_of _ (mem_finList ⟨p, hpH⟩) (decide_eq_true hp), rfl⟩)
    simp only [List.length_map] at hle1 hle2; omega
  have hw_in_Wker : ∀ uv ∈ mulWedges2,
      InSpan linXorMod W_ker (maskNoU u0 u1 uv.1) ∧ InSpan linXorMod W_ker (maskNoU u0 u1 uv.2) := by
    intro uv huv
    obtain ⟨⟨μ1, hm1, e1⟩, ⟨μ2, hm2, e2⟩⟩ := hwedges_sp uv huv
    refine ⟨?_, ?_⟩
    · rw [e1]; apply hybLin_inSpan_map hyb kerBasis
      rw [hsp_ker μ1 hm1]; exact projBasis_inSpan _ _ _
    · rw [e2]; apply hybLin_inSpan_map hyb kerBasis
      rw [hsp_ker μ2 hm2]; exact projBasis_inSpan _ _ _
  obtain ⟨hlen_out, _, hnth_out⟩ := collectOutputs_props p.outputs hcol
  rw [expectedMatmulOutputs4_len] at hlen_out
  have hcout_out : ∀ idx : Fin 16,
      InSpan quadXorMod (initQs ++ mulWedges2.map (fun uv => wedge uv.1 uv.2)) (cOutIdx idx) ∧
      ∃ μ, SuppLt H μ ∧
        InSpan quadXorMod (mulWedges2.map (fun uv => projQ k1 k2 (wedge uv.1 uv.2)))
          (qAdd (projQ k1 k2 (cOutIdx idx)) (hybQuad hyb μ)) := by
    intro idx
    have hidx : idx.val < p.outputs.length := by rw [hlen_out]; exact idx.isLt
    have hm := hnth_out idx.val hidx
    have hq_exp : qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val) = cOutIdx idx := by
      have : idx.val = 4 * (idx.val / 4) + idx.val % 4 := by omega
      conv => lhs; rw [this]
      exact qOfPoly_expected ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩
    rw [← hq_exp]
    exact hfin_sp _ (nthDef_mem 0 p.outputs idx.val hidx) _ hm
  -- Unpack the 4 forced triples `trs = [tr0, tr1, tr2, tr3]`:
  have htrs_4 : ∃ tr0 tr1 tr2 tr3, trs = [tr0, tr1, tr2, tr3] := by
    cases h0 : trs with
    | nil => rw [h0] at htrs_len; simp at htrs_len
    | cons tr0 t1 =>
      cases t1 with
      | nil => rw [h0] at htrs_len; simp at htrs_len
      | cons tr1 t2 =>
        cases t2 with
        | nil => rw [h0] at htrs_len; simp at htrs_len
        | cons tr2 t3 =>
          cases t3 with
          | nil => rw [h0] at htrs_len; simp at htrs_len
          | cons tr3 t4 =>
            cases t4 with
            | nil => exact ⟨tr0, tr1, tr2, tr3, rfl⟩
            | cons _ _ => rw [h0] at htrs_len; simp at htrs_len
  obtain ⟨tr0, tr1, tr2, tr3, htrs_eq⟩ := htrs_4
  have htr_unit_in_Wker : ∀ tr ∈ trs, InSpan linXorMod W_ker (unitVec tr.1) := by
    intro tr htr
    obtain ⟨hf0, hf1, _, hus_or, hiota_eq⟩ := htrs_props tr htr
    have hus_in : tr.2.2 ∈ U_tau := by
      rcases hus_or with h | h <;> (rw [h]; assumption)
    have hiso_us := unread_isolation_at_tau p ops1 ops2 hlen_in hrun1 hrun2 hcol hus_in
    have hinit0 : ∀ q ∈ initQs, ∀ x : Fin 32, q tr.2.2 x = false := by
      intro q hq x
      obtain ⟨a, ha_rest, v, hm, rfl⟩ := myFilterMap_qOfPoly_mem_imp hq
      have ha_nin : a ∉ U_addrs := of_decide_eq_true (mem_filter_imp _ ha_rest).2
      have hne_us : a ≠ nthDef 0 p.inputs tr.2.2.val :=
        fun he => ha_nin (List.mem_map.mpr ⟨tr.2.2, hus_in, he.symm⟩)
      exact (hiso_us.2.2 a hne_us v hm).2 x
    obtain ⟨mask, _, hcomb⟩ := (hcout_out tr.2.1).1
    have hsp := iota_comb_masked_inSpan initQs mulWedges2 W_ker hinit0 hw_in_Wker mask
    rw [hcomb, hiota_eq, maskNoU_unitVec hf0 hf1] at hsp
    exact hsp
  have hnd_f4 : NoDup [tr0.1, tr1.1, tr2.1, tr3.1] := by
    change NoDup (trs.map Prod.fst) at hnd_f
    simpa [htrs_eq] using hnd_f
  have htrs_props' : ∀ tr ∈ trs,
      tr.1 ≠ u0 ∧ tr.1 ≠ u1 ∧ inClean12 k1 k2 tr.1 = false ∧
      (tr.2.2 = u0 ∨ tr.2.2 = u1) ∧ iota (cOutIdx tr.2.1) tr.2.2 = unitVec tr.1 := htrs_props
  have hp0 := htrs_props' tr0 (by rw [htrs_eq]; simp)
  have hp1 := htrs_props' tr1 (by rw [htrs_eq]; simp)
  have hp2 := htrs_props' tr2 (by rw [htrs_eq]; simp)
  have hp3 := htrs_props' tr3 (by rw [htrs_eq]; simp)
  obtain ⟨gs_clean, h4d_le, hcl_span⟩ := clean_echelon_plus_f4 k1 k2 W_ker tr0.1 tr1.1 tr2.1 tr3.1
    hnd_f4 hp0.2.2.1 hp1.2.2.1 hp2.2.2.1 hp3.2.2.1
    (htr_unit_in_Wker tr0 (by rw [htrs_eq]; simp))
    (htr_unit_in_Wker tr1 (by rw [htrs_eq]; simp))
    (htr_unit_in_Wker tr2 (by rw [htrs_eq]; simp))
    (htr_unit_in_Wker tr3 (by rw [htrs_eq]; simp))
  -- Lift `W_ker` span to `cleanVec k1 k2` span inside `gs_clean`:
  have hclean_in_gs : ∀ {w : LinVec}, InSpan linXorMod W_ker w → InSpan linXorMod gs_clean (cleanVec k1 k2 w) := by
    suffices ∀ (ws : List LinVec) (m : Nat),
        (∀ w ∈ ws, InSpan linXorMod gs_clean (cleanVec k1 k2 w)) →
        InSpan linXorMod gs_clean (cleanVec k1 k2 (comb linXorMod ws m)) by
      rintro _ ⟨m, _, rfl⟩; exact this W_ker m hcl_span
    intro ws m hws
    induction ws generalizing m with
    | nil =>
      change InSpan linXorMod gs_clean (cleanVec k1 k2 vZero)
      rw [cleanVec_zero]; exact inSpan_zero linXorMod gs_clean
    | cons w tl ih =>
      simp only [comb]
      have htl := ih (m / 2) (fun x hx => hws x (List.Mem.tail _ hx))
      by_cases hm : (m % 2 == 1) = true
      · rw [if_pos hm]
        change InSpan linXorMod gs_clean (cleanVec k1 k2 (vAdd w _))
        rw [cleanVec_add]
        exact inSpan_add linXorMod gs_clean (hws w (List.Mem.head _)) htl
      · rw [if_neg hm]; exact htl
  have hproj_wedges_im : ∀ uv ∈ mulWedges2, ImInSpan gs_clean (projQ k1 k2 (wedge uv.1 uv.2)) := by
    intro uv huv
    obtain ⟨hm1, hm2⟩ := hw_in_Wker uv huv
    have hc1 : InSpan linXorMod gs_clean (cleanVec k1 k2 uv.1) := by
      rw [← cleanVec_maskNoU hu0_nc hu1_nc uv.1]; exact hclean_in_gs hm1
    have hc2 : InSpan linXorMod gs_clean (cleanVec k1 k2 uv.2) := by
      rw [← cleanVec_maskNoU hu0_nc hu1_nc uv.2]; exact hclean_in_gs hm2
    intro r; rw [projQ_wedge, iota_wedge]
    exact inSpan_add linXorMod gs_clean (inSpan_vScale gs_clean _ hc2) (inSpan_vScale gs_clean _ hc1)
  have hspan_proj_im : ∀ {q : QuadForm},
      InSpan quadXorMod (mulWedges2.map (fun uv => projQ k1 k2 (wedge uv.1 uv.2))) q →
      ImInSpan gs_clean q := by
    suffices ∀ (ws : List (LinVec × LinVec)) (m : Nat),
        (∀ uv ∈ ws, ImInSpan gs_clean (projQ k1 k2 (wedge uv.1 uv.2))) →
        ImInSpan gs_clean (comb quadXorMod (ws.map (fun uv => projQ k1 k2 (wedge uv.1 uv.2))) m) by
      rintro _ ⟨m, _, rfl⟩; exact this mulWedges2 m hproj_wedges_im
    intro ws m hws
    induction ws generalizing m with
    | nil => intro _; exact inSpan_zero linXorMod gs_clean
    | cons uv tl ih =>
      simp only [List.map_cons, comb]
      have htl := ih (m / 2) (fun x hx => hws x (List.Mem.tail _ hx))
      by_cases hm : (m % 2 == 1) = true
      · rw [if_pos hm]; exact imInSpan_qAdd (hws uv (List.Mem.head _)) htl
      · rw [if_neg hm]; exact htl
  have hkerBasis_im : ∀ b ∈ kerBasis, ImInSpan gs_clean (hybQuad hyb b) := by
    apply hQ_ker (fun b => ImInSpan gs_clean (hybQuad hyb b))
    · rw [hybQuad_zero]; intro _; exact inSpan_zero linXorMod gs_clean
    · intro x y hx hy; rw [hybQuad_add]; exact imInSpan_qAdd hx hy
    · intro μ hμ; exact hspan_proj_im (hker_sp μ hμ).2
  let qs2 : List QuadForm := nonPivs.map (fun i => (nthDef (qZero, vZero) hyb i.val).1)
  have hqs2_len : qs2.length = q_eff := by simp [qs2, q_eff]
  have him_2panel : ∀ idx : Fin 16, ∃ q_ext, InSpan quadXorMod qs2 q_ext ∧
      ImInSpan gs_clean (qAdd (projQ k1 k2 (cOutIdx idx)) q_ext) := by
    intro idx
    obtain ⟨μ, hμ_supp, hq_sp⟩ := (hcout_out idx).2
    have him1 : ImInSpan gs_clean (qAdd (projQ k1 k2 (cOutIdx idx)) (hybQuad hyb μ)) :=
      hspan_proj_im hq_sp
    let proj := projBasis kerPivs kerBasis μ
    let rem := nvAdd μ proj
    have him_proj : ImInSpan gs_clean (hybQuad hyb proj) :=
      projBasis_subspace (by rw [hybQuad_zero]; intro _; exact inSpan_zero linXorMod gs_clean)
        (fun x y hx hy => by rw [hybQuad_add]; exact imInSpan_qAdd hx hy)
        kerPivs kerBasis hkerBasis_im μ
    have hq_rearr : qAdd (qAdd (projQ k1 k2 (cOutIdx idx)) (hybQuad hyb μ)) (hybQuad hyb proj) =
                    qAdd (projQ k1 k2 (cOutIdx idx)) (hybQuad hyb rem) := by
      dsimp [rem]; rw [hybQuad_add]
      funext x y; dsimp [qAdd]
      cases projQ k1 k2 (cOutIdx idx) x y <;> cases hybQuad hyb μ x y <;> cases hybQuad hyb proj x y <;> rfl
    have him_rem : ImInSpan gs_clean (qAdd (projQ k1 k2 (cOutIdx idx)) (hybQuad hyb rem)) := by
      rw [← hq_rearr]; exact imInSpan_qAdd him1 him_proj
    have hrem_supp : SuppLt H rem := suppLt_add hμ_supp
      (projBasis_subspace (suppLt_zero H) (fun _ _ hx hy => suppLt_add hx hy) kerPivs kerBasis hd_ker.2.2.2.1 μ)
    have hrem_sum : rem = sumUnits nonPivs rem := by
      apply eq_sumUnits_of_supp (noDup_filter _ (noDup_finList H)) hrem_supp
      intro j hj hrj
      apply mem_filter_of _ (mem_finList ⟨j, hj⟩)
      apply decide_eq_true
      intro hmem_piv
      obtain ⟨t, ht, rfl⟩ := exists_nthDef_of_mem 0 kerPivs hmem_piv
      dsimp [rem, proj, nvAdd] at hrj
      rw [projBasis_eval_piv hd_ker μ t ht, bxor_self] at hrj
      cases hrj
    refine ⟨hybQuad hyb rem, ?_, him_rem⟩
    rw [hrem_sum]
    exact hybQuad_sumUnits_inSpan hyb nonPivs rem
  have h16_le := loomis_whitney_2panel k1 k2 hk12 qs2 gs_clean him_2panel
  rw [hqs2_len] at h16_le
  dsimp only [U_tau, lt, q_eff, H] at *
  omega

/-! ### Part 4: Master `m = 1` Input-Arrival Cutwidth Tier Inequalities -/

theorem cutwidth_m1_tier_bound (S : Nat) (hS : S ≤ 21) (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hlen_in : p.inputs.length = 32)
    (hnd_in : NoDup p.inputs)
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    opsReadsAbove S p + exitReadsAbove S p ≥ 52 - 2 * S := by
  obtain ⟨ops1, ops2, hops_eq, hu_len⟩ := exists_unread_m1_split p hlen_in hnd_in hrun hcol
  have hrun_sp : runOps (List.zip p.inputs (symbolicInputs 4)) 0 (ops1 ++ ops2) = some (finalMem, opsCost) := by
    rw [← hops_eq]; exact hrun
  obtain ⟨memTau, c1, hrun1, hrun2⟩ := runOps_append ops1 ops2 hrun_sp
  have hout_pos := (collectOutputs_props p.outputs hcol).2.1
  have hpfx := prefix_reads_ge S hlen_in hnd_in ops1 hrun1
  have hsfx := suffix_exit_reads_ge S p ops2 hrun2 hout_pos
  have hlive := liveTau_len_ge_add_20 p ops1 ops2 hlen_in hnd_in hrun1 hrun2 hcol hu_len
  have hops_sum : opsReadsAbove S p = countGt S (allSrcs ops1) + countGt S (allSrcs ops2) := by
    unfold opsReadsAbove
    rw [hops_eq, sumList_append, sumList_ops_eq_countGt_allSrcs, sumList_ops_eq_countGt_allSrcs]
  rcases hu_len with hu1 | hu2 <;> omega

theorem cutwidth_tier4_ge_44 (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hlen_in : p.inputs.length = 32)
    (hnd_in : NoDup p.inputs)
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    opsReadsAbove 4 p + exitReadsAbove 4 p ≥ 44 :=
  cutwidth_m1_tier_bound 4 (by omega) p hlen_in hnd_in hrun hcol

theorem cutwidth_tier9_ge_34 (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hlen_in : p.inputs.length = 32)
    (hnd_in : NoDup p.inputs)
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    opsReadsAbove 9 p + exitReadsAbove 9 p ≥ 34 :=
  cutwidth_m1_tier_bound 9 (by omega) p hlen_in hnd_in hrun hcol

theorem cutwidth_tier16_ge_20 (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hlen_in : p.inputs.length = 32)
    (hnd_in : NoDup p.inputs)
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    opsReadsAbove 16 p + exitReadsAbove 16 p ≥ 20 :=
  cutwidth_m1_tier_bound 16 (by omega) p hlen_in hnd_in hrun hcol

end Matmul4x4.Proofs.CutwidthM1
