/-
  Wave 4 Exterior Loomis-Whitney Capacity & Deduplicated Output-Finalization Bounds (`LB ≥ 366`):
  1. Generic Diagonal Echelon Basis `extendEchelon` over `Nat → Bool` (`SuppLt N`).
  2. Exterior Loomis-Whitney Quotient Lemma (`loomis_whitney_quotient`):
     For any `NoDup` output subset `outs : List (Fin 16)` modulo `qs : List QuadForm`, if every
     `idx ∈ outs` has `cOutIdx idx + q_ext` (`q_ext ∈ Span(qs)`) with `ImInSpan gs`, then
     `∃ a b ≤ 4, outs.length ≤ qs.length + a * b ∧ 4 * a + 4 * b ≤ gs.length`,
     forcing `minDimLW (outs.length - qs.length) ≤ gs.length`.
  3. Discrete IVT Output-Finalization Split (`exists_output_split`) + Unwritten Input Deduplication:
     Splitting `p.ops = seg1 ++ seg2` right when `k` outputs are finalized (`k = 7` and `k = 5`),
     combining Segment 1 deduplicated scratchpad span (`0` QNZ slack) with Segment 2 hybrid `(q, l)`
     Rank-Nullity echelon projection and `FourUse` unwritten 4-mul-read amplification yields:
       - `3 * N_4 + M_4 + 4 * QNZ_4 ≥ 95` (hence `≥ 94`, and `+ 5 * QNZ_4 ≥ 95`)
       - `3 * N_4 + M_4 + 3 * QNZ_4 ≥ 93`
       - `3 * N_1 + M_1 + 3 * QNZ_1 ≥ 108` (hence `+ 4 * QNZ_1 ≥ 108`)
  4. Master Unconditional Lower Bound: `ValidMatmul4x4 p → p.cost ≥ 366`.
-/
import Matmul4x4.Locked.Spec
import Matmul4x4.Proofs.Pigeonhole
import Matmul4x4.Proofs.TierDecomp
import Matmul4x4.Proofs.Algebra
import Matmul4x4.Proofs.SpaceTime
import Matmul4x4.Proofs.FourUse

namespace Matmul4x4.Proofs.LoomisWhitney

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse

/-! ### Part 0: Computable Finite Pivot & Capacity Checks (Before `open Classical`) -/

def matOfQuadNat (q : QuadForm) (i j : Nat) : Bool :=
  if i < 4 ∧ j < 4 then evalCOutPivot (4 * i + j) q else false

def colEmbed (u : Nat → Bool) (k : Fin 4) : LinVec :=
  fun c => if c.val < 16 then (c.val % 4 == k.val) && u (c.val / 4) else false

def rowEmbed (v : Nat → Bool) (k : Fin 4) : LinVec :=
  fun c => if 16 ≤ c.val then ((c.val - 16) / 4 == k.val) && v ((c.val - 16) % 4) else false

private theorem iota_cOutIdx_col_all :
    (finList 16).all (fun idx =>
      (finList 4).all (fun k =>
        (finList 4).all (fun j =>
          (finList 32).all (fun c =>
            iota (cOutIdx idx) ⟨16 + 4 * k.val + j.val, by omega⟩ c ==
            colEmbed (fun i => matOfQuadNat (cOutIdx idx) i j.val) k c)))) = true := by
  decide

private theorem iota_cOutIdx_row_all :
    (finList 16).all (fun idx =>
      (finList 4).all (fun k =>
        (finList 4).all (fun i =>
          (finList 32).all (fun c =>
            iota (cOutIdx idx) ⟨4 * i.val + k.val, by omega⟩ c ==
            rowEmbed (fun j => matOfQuadNat (cOutIdx idx) i.val j) k c)))) = true := by
  decide

theorem iota_cOutIdx_col (idx : Fin 16) (k j : Fin 4) :
    iota (cOutIdx idx) ⟨16 + 4 * k.val + j.val, by omega⟩ =
    colEmbed (fun i => matOfQuadNat (cOutIdx idx) i j.val) k := by
  funext c
  exact eq_of_beq (forall_fin_of_all _ (forall_fin_of_all _
    (forall_fin_of_all _ (forall_fin_of_all _ iota_cOutIdx_col_all idx) k) j) c)

theorem iota_cOutIdx_row (idx : Fin 16) (k i : Fin 4) :
    iota (cOutIdx idx) ⟨4 * i.val + k.val, by omega⟩ =
    rowEmbed (fun j => matOfQuadNat (cOutIdx idx) i.val j) k := by
  funext c
  exact eq_of_beq (forall_fin_of_all _ (forall_fin_of_all _
    (forall_fin_of_all _ (forall_fin_of_all _ iota_cOutIdx_row_all idx) k) i) c)

def minDimLW (req : Nat) : Nat :=
  if req == 0 then 0
  else if req == 1 then 8
  else if req == 2 then 12
  else if req ≤ 4 then 16
  else if req ≤ 6 then 20
  else if req ≤ 9 then 24
  else if req ≤ 12 then 28
  else 32

private theorem minDimLW_le_rect_all :
    (finList 5).all (fun a =>
      (finList 5).all (fun b =>
        (finList 17).all (fun req =>
          !(decide (req.val ≤ a.val * b.val)) ||
          decide (minDimLW req.val ≤ 4 * a.val + 4 * b.val)))) = true := by
  decide

theorem minDimLW_le_rect {a b req : Nat} (ha : a ≤ 4) (hb : b ≤ 4) (hreq : req ≤ 16)
    (hab : req ≤ a * b) : minDimLW req ≤ 4 * a + 4 * b := by
  let fa : Fin 5 := ⟨a, by omega⟩
  let fb : Fin 5 := ⟨b, by omega⟩
  let fr : Fin 17 := ⟨req, by omega⟩
  have h := forall_fin_of_all _ (forall_fin_of_all _ (forall_fin_of_all _ minDimLW_le_rect_all fa) fb) fr
  dsimp only [fa, fb, fr] at h
  rw [decide_eq_true hab] at h
  simp only [Bool.not_true, Bool.false_or] at h
  exact of_decide_eq_true h

/-! ### Part 1: Generic Diagonal Echelon Basis on `Nat → Bool` (`extendEchelon`) -/

open Classical

abbrev NatVec := Nat → Bool

def nvZero : NatVec := fun _ => false
def nvAdd (x y : NatVec) : NatVec := fun i => bxor (x i) (y i)
def nvUnit (k : Nat) : NatVec := fun i => i == k

def nvXorMod : XorMod NatVec where
  zero := nvZero
  add := nvAdd
  add_zero x := by funext i; exact bxor_false (x i)
  zero_add x := by funext i; exact false_bxor (x i)
  add_comm x y := by funext i; exact bxor_comm (x i) (y i)
  add_assoc x y z := by funext i; exact bxor_assoc (x i) (y i) (z i)
  add_self x := by funext i; exact bxor_self (x i)

private theorem qAdd_zero_lw (x : QuadForm) : qAdd x qZero = x := by funext a b; exact bxor_false (x a b)
private theorem zero_qAdd_lw (x : QuadForm) : qAdd qZero x = x := by funext a b; exact false_bxor (x a b)
private theorem qAdd_self_lw (x : QuadForm) : qAdd x x = qZero := by funext a b; exact bxor_self (x a b)
private theorem vAdd_zero_lw (x : LinVec) : vAdd x vZero = x := by funext i; exact bxor_false (x i)
private theorem zero_vAdd_lw (x : LinVec) : vAdd vZero x = x := by funext i; exact false_bxor (x i)
private theorem vAdd_self_lw (x : LinVec) : vAdd x x = vZero := by funext i; exact bxor_self (x i)

theorem nthDef_map_lw {α β : Type} (da : α) (db : β) (f : α → β) (xs : List α) :
    ∀ i, i < xs.length → nthDef db (xs.map f) i = f (nthDef da xs i) := by
  induction xs with
  | nil => intro i hi; simp at hi
  | cons _ _ ih =>
    intro i hi
    cases i with
    | zero => rfl
    | succ i' => simp only [List.length_cons] at hi; exact ih i' (by omega)

private theorem qAdd_four_rearr (x1 x2 y1 y2 : QuadForm) :
    qAdd (qAdd x1 x2) (qAdd y1 y2) = qAdd (qAdd x1 y1) (qAdd x2 y2) := by
  funext a b; dsimp [qAdd]; cases x1 a b <;> cases x2 a b <;> cases y1 a b <;> cases y2 a b <;> rfl

private theorem vAdd_four_rearr (x1 x2 y1 y2 : LinVec) :
    vAdd (vAdd x1 x2) (vAdd y1 y2) = vAdd (vAdd x1 y1) (vAdd x2 y2) := by
  funext i; dsimp [vAdd]; cases x1 i <;> cases x2 i <;> cases y1 i <;> cases y2 i <;> rfl

def SuppLt (N : Nat) (v : NatVec) : Prop :=
  ∀ i, i ≥ N → v i = false

theorem suppLt_zero (N : Nat) : SuppLt N nvZero := fun _ _ => rfl

theorem suppLt_add {N : Nat} {x y : NatVec} (hx : SuppLt N x) (hy : SuppLt N y) :
    SuppLt N (nvAdd x y) := by
  intro i hi; unfold nvAdd; rw [hx i hi, hy i hi]; rfl

theorem suppLt_unit {N k : Nat} (hk : k < N) : SuppLt N (nvUnit k) := by
  intro i hi; unfold nvUnit; exact beq_false_of_ne' (by omega)

theorem exists_lt_true_of_ne_zero {N : Nat} {v : NatVec} (hs : SuppLt N v) (hne : v ≠ nvZero) :
    ∃ p, p < N ∧ v p = true := by
  by_cases hex : ∃ p, p < N ∧ v p = true
  · exact hex
  · exfalso; apply hne; funext i
    by_cases hi : i < N
    · cases hv : v i
      · rfl
      · exact False.elim (hex ⟨i, hi, hv⟩)
    · exact hs i (by omega)

def projBasis : List Nat → List NatVec → NatVec → NatVec
  | [], _, _ => nvZero
  | p :: ps, b :: bs, v =>
    let rest := projBasis ps bs v
    if v p then nvAdd b rest else rest
  | _, [], _ => nvZero

theorem projBasis_inSpan (ps : List Nat) (bs : List NatVec) (v : NatVec) :
    InSpan nvXorMod bs (projBasis ps bs v) := by
  induction ps generalizing bs with
  | nil => exact inSpan_zero nvXorMod bs
  | cons p ps ih =>
    cases bs with
    | nil => exact inSpan_zero nvXorMod []
    | cons b bs =>
      simp only [projBasis]
      have hrest : InSpan nvXorMod (b :: bs) (projBasis ps bs v) :=
        inSpan_mono nvXorMod bs (fun g hg => inSpan_mem nvXorMod (b :: bs) (List.Mem.tail _ hg)) (ih bs)
      cases v p
      · simp; exact hrest
      · simp; exact inSpan_add nvXorMod (b :: bs) (inSpan_mem nvXorMod (b :: bs) (List.Mem.head _)) hrest

theorem projBasis_subspace {Q : NatVec → Prop} (hz : Q nvZero)
    (hadd : ∀ x y, Q x → Q y → Q (nvAdd x y))
    (ps : List Nat) (bs : List NatVec) (hbs : ∀ b ∈ bs, Q b) (v : NatVec) :
    Q (projBasis ps bs v) := by
  induction ps generalizing bs with
  | nil => exact hz
  | cons p ps ih =>
    cases bs with
    | nil => exact hz
    | cons b bs =>
      simp only [projBasis]
      have hr := ih bs (fun x hx => hbs x (List.Mem.tail _ hx))
      cases v p
      · simp; exact hr
      · simp; exact hadd b _ (hbs b (List.Mem.head _)) hr

def IsDiagBasis (N : Nat) (ps : List Nat) (bs : List NatVec) : Prop :=
  ps.length = bs.length ∧
  NoDup ps ∧
  (∀ p ∈ ps, p < N) ∧
  (∀ b ∈ bs, SuppLt N b) ∧
  (∀ s t, s < bs.length → t < bs.length → nthDef nvZero bs s (nthDef 0 ps t) = (s == t))

theorem projBasis_eval_piv {N : Nat} {ps : List Nat} {bs : List NatVec}
    (hd : IsDiagBasis N ps bs) (v : NatVec) :
    ∀ t, t < ps.length → projBasis ps bs v (nthDef 0 ps t) = v (nthDef 0 ps t) := by
  induction ps generalizing bs with
  | nil => intro t ht; simp at ht
  | cons p ps ih =>
    rcases hd with ⟨hlen, hnd, hlt, hsupp, hpiv⟩
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons] at hlen
      rcases hnd with ⟨_, hnd_tl⟩
      have hd_tl : IsDiagBasis N ps bs := ⟨by omega, hnd_tl,
        fun x hx => hlt x (List.Mem.tail _ hx),
        fun x hx => hsupp x (List.Mem.tail _ hx),
        fun s t hs ht => by
          have h := hpiv (s + 1) (t + 1) (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
          simpa using h⟩
      intro t ht
      simp only [List.length_cons] at ht
      have hb0 : b p = true := by
        have h := hpiv 0 0 (by simp) (by simp)
        simpa using h
      have hrest_p : projBasis ps bs v p = false := by
        suffices ∀ (ps' : List Nat) (bs' : List NatVec),
            (∀ x ∈ bs', x p = false) → projBasis ps' bs' v p = false by
          apply this ps bs
          intro x hx
          obtain ⟨s, hs, rfl⟩ := exists_nthDef_of_mem nvZero bs hx
          have h := hpiv (s + 1) 0 (by simp only [List.length_cons]; omega) (by simp)
          simpa using h
        intro ps' bs' hall
        induction ps' generalizing bs' with
        | nil => rfl
        | cons q qs ihq =>
          cases bs' with
          | nil => rfl
          | cons y ys =>
            simp only [projBasis]
            have hry := ihq ys (fun z hz => hall z (List.Mem.tail _ hz))
            cases v q
            · simp; exact hry
            · simp [nvAdd, hall y (List.Mem.head _), hry, false_bxor]
      cases t with
      | zero =>
        simp only [nthDef_zero, projBasis]
        cases hvp : v p
        · simp [hrest_p]
        · simp [nvAdd, hb0, hrest_p, bxor]
      | succ t' =>
        have ht' : t' < ps.length := by omega
        have hb_hi : b (nthDef 0 ps t') = false := by
          have h := hpiv 0 (t' + 1) (by simp) (by simp only [List.length_cons]; omega)
          simpa using h
        have iht := ih hd_tl t' ht'
        simp only [nthDef_succ, projBasis]
        cases v p
        · simp; exact iht
        · simp [nvAdd, hb_hi, false_bxor, iht]

theorem noDup_lt_len_le (N : Nat) {ps : List Nat} (hnd : NoDup ps) (hlt : ∀ p ∈ ps, p < N) :
    ps.length ≤ N := by
  apply inj_le N ps.length (nthDef 0 ps)
  · intro i hi; exact hlt _ (nthDef_mem 0 ps i hi)
  · intro i j hi hj heq; exact nthDef_inj_of_noDup 0 ps hnd i j hi hj heq

theorem mem_of_noDup_len_eq (N : Nat) {ps : List Nat} (hnd : NoDup ps)
    (hlt : ∀ p ∈ ps, p < N) (hlen : ps.length = N) {i : Nat} (hi : i < N) : i ∈ ps := by
  by_cases him : i ∈ ps
  · exact him
  · exfalso
    have hnd' : NoDup (i :: ps) := ⟨him, hnd⟩
    have hlt' : ∀ p ∈ i :: ps, p < N := fun p hp => by
      cases hp with | head => exact hi | tail _ h => exact hlt p h
    have hle := noDup_lt_len_le N hnd' hlt'
    simp only [List.length_cons] at hle
    omega

noncomputable def extendEchelon (N : Nat) (P : NatVec → Prop) :
     Nat → List Nat → List NatVec → List Nat × List NatVec
  | 0, ps, bs => (ps, bs)
  | fuel + 1, ps, bs =>
    if hex : ∃ v, P v ∧ nvAdd v (projBasis ps bs v) ≠ nvZero then
      let v := Classical.choose hex
      let w := nvAdd v (projBasis ps bs v)
      if hp : ∃ p, p < N ∧ w p = true then
        let p_new := Classical.choose hp
        let bs' := w :: bs.map (fun b => if b p_new then nvAdd b w else b)
        extendEchelon N P fuel (p_new :: ps) bs'
      else (ps, bs)
    else (ps, bs)

theorem buildEchelon_props (N : Nat) (P : NatVec → Prop) (hP_supp : ∀ v, P v → SuppLt N v) :
    let res := extendEchelon N P N [] []
    IsDiagBasis N res.1 res.2 ∧
    (∀ Q : NatVec → Prop, Q nvZero → (∀ x y, Q x → Q y → Q (nvAdd x y)) →
      (∀ v, P v → Q v) → ∀ b ∈ res.2, Q b) ∧
    (∀ v, P v → v = projBasis res.1 res.2 v) := by
  suffices ∀ (fuel : Nat) (ps : List Nat) (bs : List NatVec),
      ps.length + fuel = N →
      IsDiagBasis N ps bs →
      let res := extendEchelon N P fuel ps bs
      IsDiagBasis N res.1 res.2 ∧
      (∀ Q : NatVec → Prop, Q nvZero → (∀ x y, Q x → Q y → Q (nvAdd x y)) →
        (∀ v, P v → Q v) → (∀ b ∈ bs, Q b) → ∀ b ∈ res.2, Q b) ∧
      (∀ v, P v → v = projBasis res.1 res.2 v) by
    have h0 : IsDiagBasis N [] [] := ⟨rfl, trivial, (fun _ h => by cases h),
      (fun _ h => by cases h), (fun _ _ hs _ => by simp at hs)⟩
    obtain ⟨hd, hQ, hsp⟩ := this N [] [] (by simp) h0
    exact ⟨hd, fun Q hz ha hp => hQ Q hz ha hp (fun _ h => by cases h), hsp⟩
  intro fuel
  induction fuel with
  | zero =>
    intro ps bs hsum hd
    simp only [extendEchelon]
    refine ⟨hd, (fun _ _ _ _ hbs => hbs), ?_⟩
    intro v hv
    have hlenN : ps.length = N := by omega
    have hsupp_proj : SuppLt N (projBasis ps bs v) :=
      projBasis_subspace (suppLt_zero N) (fun _ _ hx hy => suppLt_add hx hy) ps bs hd.2.2.2.1 v
    funext i
    by_cases hi : i < N
    · have him : i ∈ ps := mem_of_noDup_len_eq N hd.2.1 hd.2.2.1 hlenN hi
      obtain ⟨t, ht, rfl⟩ := exists_nthDef_of_mem 0 ps him
      exact (projBasis_eval_piv hd v t ht).symm
    · rw [hP_supp v hv i (by omega), hsupp_proj i (by omega)]
  | succ fuel ih =>
    intro ps bs hsum hd
    simp only [extendEchelon]
    by_cases hex : ∃ v, P v ∧ nvAdd v (projBasis ps bs v) ≠ nvZero
    · rw [dif_pos hex]
      let v := Classical.choose hex
      obtain ⟨hvP, hw_ne⟩ := Classical.choose_spec hex
      let w := nvAdd v (projBasis ps bs v)
      have hw_supp : SuppLt N w := suppLt_add (hP_supp v hvP)
        (projBasis_subspace (suppLt_zero N) (fun _ _ hx hy => suppLt_add hx hy) ps bs hd.2.2.2.1 v)
      have hp : ∃ p, p < N ∧ w p = true := exists_lt_true_of_ne_zero hw_supp hw_ne
      rw [dif_pos hp]
      let p_new := Classical.choose hp
      obtain ⟨hp_lt, hwp⟩ := Classical.choose_spec hp
      change p_new < N at hp_lt
      change w p_new = true at hwp
      have hw_old : ∀ t, t < ps.length → w (nthDef 0 ps t) = false := by
        intro t ht
        dsimp [w, nvAdd]
        rw [projBasis_eval_piv hd v t ht, bxor_self]
      have hp_nin : p_new ∉ ps := by
        intro hin
        obtain ⟨t, ht, heq⟩ := exists_nthDef_of_mem 0 ps hin
        have h1 := hw_old t ht
        rw [heq, hwp] at h1; cases h1
      let bs' := w :: bs.map (fun b => if b p_new then nvAdd b w else b)
      have hd' : IsDiagBasis N (p_new :: ps) bs' := by
        rcases hd with ⟨hlen, hnd, hlt, hsupp, hpiv⟩
        refine ⟨by simp [bs', hlen], ⟨hp_nin, hnd⟩, ?_, ?_, ?_⟩
        · intro p hp_in; cases hp_in with | head => exact hp_lt | tail _ h => exact hlt p h
        · intro b hb_in
          dsimp only [bs'] at hb_in
          cases hb_in with
          | head => exact hw_supp
          | tail _ h =>
            obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp h
            cases b0 p_new
            · simp; exact hsupp b0 hb0
            · simp; exact suppLt_add (hsupp b0 hb0) hw_supp
        · intro s t hs ht
          simp only [bs', List.length_cons, List.length_map] at hs ht
          cases s with
          | zero =>
            cases t with
            | zero => simpa [bs'] using hwp
            | succ t' =>
              have ht' : t' < ps.length := by omega
              simpa [bs'] using hw_old t' ht'
          | succ s' =>
            have hs' : s' < bs.length := by omega
            have hnth_map := nthDef_map_lw nvZero nvZero (fun b => if b p_new then nvAdd b w else b) bs s' hs'
            simp only [bs', nthDef_succ, hnth_map]
            cases t with
            | zero =>
              simp only [nthDef_zero]
              cases hbp : nthDef nvZero bs s' p_new
              · simp [hbp]
              · simp [nvAdd, hbp, hwp, bxor]
            | succ t' =>
              have ht' : t' < bs.length := by omega
              have hwt : w (nthDef 0 ps t') = false := hw_old t' (by omega)
              have hbt : nthDef nvZero bs s' (nthDef 0 ps t') = (s' == t') := hpiv s' t' hs' ht'
              simp only [nthDef_succ]
              cases hbp : nthDef nvZero bs s' p_new
              · simp [hbt]
              · simp [nvAdd, hwt, bxor_false, hbt]
      obtain ⟨ih_d, ih_Q, ih_sp⟩ := ih (p_new :: ps) bs' (by simp only [List.length_cons]; omega) hd'
      refine ⟨ih_d, ?_, ih_sp⟩
      intro Q hz ha hPQ hbsQ
      apply ih_Q Q hz ha hPQ
      intro b hb
      have hwQ : Q w := ha v _ (hPQ v hvP) (projBasis_subspace hz ha ps bs hbsQ v)
      dsimp only [bs'] at hb
      cases hb with
      | head => exact hwQ
      | tail _ hm =>
        obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hm
        cases b0 p_new
        · simp; exact hbsQ b0 hb0
        · simp; exact ha b0 w (hbsQ b0 hb0) hwQ
    · rw [dif_neg hex]
      refine ⟨hd, (fun _ _ _ _ hbs => hbs), ?_⟩
      intro v hv
      have hnot : ¬ (nvAdd v (projBasis ps bs v) ≠ nvZero) := fun hne => hex ⟨v, hv, hne⟩
      have heq0 : nvAdd v (projBasis ps bs v) = nvZero := by
        by_cases h : nvAdd v (projBasis ps bs v) = nvZero
        · exact h
        · exact False.elim (hnot h)
      funext i
      have hi := congrFun heq0 i
      dsimp [nvAdd, nvZero] at hi
      cases hv_i : v i <;> cases hp_i : projBasis ps bs v i <;> rw [hv_i, hp_i] at hi <;> simp [bxor] at hi ⊢

/-! ### Part 2: Exterior Loomis-Whitney Quotient Theorem (`loomis_whitney_quotient`) -/

def combMaskXor (q_len : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | m :: ms, y =>
    let rest := combMaskXor q_len ms (y / 2)
    if y % 2 == 1 then maskXor q_len m rest else rest

theorem combMaskXor_lt_pow2 (q_len : Nat) (ms : List Nat) (y : Nat) :
    combMaskXor q_len ms y < pow2 q_len := by
  induction ms generalizing y with
  | nil => exact pow2_pos q_len
  | cons m ms ih =>
    simp only [combMaskXor]
    by_cases hy : (y % 2 == 1) = true
    · rw [if_pos hy]; exact maskXor_lt_pow2 q_len m _
    · rw [if_neg hy]; exact ih (y / 2)

theorem maskXor_zero_right (k m : Nat) (hm : m < pow2 k) : maskXor k m 0 = m := by
  induction k generalizing m with
  | zero => simp only [pow2_zero] at hm; simp [maskXor]; omega
  | succ k ih =>
    simp only [pow2_succ] at hm
    simp only [maskXor]
    have ihr := ih (m / 2) (by omega)
    have h0 : (0 % 2 == 1) = false := rfl
    have hd0 : 0 / 2 = 0 := rfl
    rw [h0, hd0, bxor_false, ihr]
    by_cases hm1 : m % 2 = 1
    · simp [hm1]; omega
    · have hm0 : m % 2 = 0 := by omega
      simp [hm0]; omega

theorem maskXor_zero_left (k m : Nat) (hm : m < pow2 k) : maskXor k 0 m = m := by
  induction k generalizing m with
  | zero => simp only [pow2_zero] at hm; simp [maskXor]; omega
  | succ k ih =>
    simp only [pow2_succ] at hm
    simp only [maskXor]
    have ihr := ih (m / 2) (by omega)
    have h0 : (0 % 2 == 1) = false := rfl
    have hd0 : 0 / 2 = 0 := rfl
    rw [h0, hd0, false_bxor, ihr]
    by_cases hm1 : m % 2 = 1
    · simp [hm1]; omega
    · have hm0 : m % 2 = 0 := by omega
      simp [hm0]; omega

theorem maskXor_self (k m : Nat) : maskXor k m m = 0 := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    simp only [maskXor, bxor_self, ih (m / 2)]
    rfl

theorem maskXor_assoc (k a b c : Nat) :
    maskXor k (maskXor k a b) c = maskXor k a (maskXor k b c) := by
  induction k generalizing a b c with
  | zero => rfl
  | succ k ih =>
    have hmod : ∀ (u : Bool) (r : Nat), (((if u then 1 else 0) + 2 * r) % 2 == 1) = u := by
      intro u r; cases u <;> simp <;> omega
    have hdiv : ∀ (u : Bool) (r : Nat), ((if u then 1 else 0) + 2 * r) / 2 = r := by
      intro u r; cases u <;> simp <;> omega
    let bab := bxor (a % 2 == 1) (b % 2 == 1)
    let bbc := bxor (b % 2 == 1) (c % 2 == 1)
    let rab := maskXor k (a / 2) (b / 2)
    let rbc := maskXor k (b / 2) (c / 2)
    change (let bit := if bxor (((if bab then 1 else 0) + 2 * rab) % 2 == 1) (c % 2 == 1) then 1 else 0
            bit + 2 * maskXor k (((if bab then 1 else 0) + 2 * rab) / 2) (c / 2)) =
           (let bit := if bxor (a % 2 == 1) (((if bbc then 1 else 0) + 2 * rbc) % 2 == 1) then 1 else 0
            bit + 2 * maskXor k (a / 2) (((if bbc then 1 else 0) + 2 * rbc) / 2))
    dsimp only []
    rw [hmod bab rab, hdiv bab rab, hmod bbc rbc, hdiv bbc rbc, bxor_assoc, ih (a / 2) (b / 2) (c / 2)]

theorem maskXor_comm (k a b : Nat) : maskXor k a b = maskXor k b a := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    simp only [maskXor, bxor_comm (a % 2 == 1) (b % 2 == 1), ih (a / 2) (b / 2)]

theorem maskXor_eq_zero_imp_eq (k a b : Nat) (ha : a < pow2 k) (hb : b < pow2 k)
    (hz : maskXor k a b = 0) : a = b := by
  have h1 : maskXor k (maskXor k a b) b = maskXor k 0 b := by rw [hz]
  rw [maskXor_assoc, maskXor_self, maskXor_zero_right k a ha, maskXor_zero_left k b hb] at h1
  exact h1

theorem combMaskXor_maskXor (q_len : Nat) (ms : List Nat) (hms : ∀ m ∈ ms, m < pow2 q_len) :
    ∀ y1 y2 : Nat,
      combMaskXor q_len ms (maskXor ms.length y1 y2) =
      maskXor q_len (combMaskXor q_len ms y1) (combMaskXor q_len ms y2) := by
  induction ms with
  | nil => intro _ _; simp only [combMaskXor]; rw [maskXor_self]
  | cons m ms ih =>
    intro y1 y2
    have hm : m < pow2 q_len := hms m (List.Mem.head _)
    have ihr := ih (fun x hx => hms x (List.Mem.tail _ hx)) (y1 / 2) (y2 / 2)
    let b1 := (y1 % 2 == 1)
    let b2 := (y2 % 2 == 1)
    let r := maskXor ms.length (y1 / 2) (y2 / 2)
    let bit := if bxor b1 b2 then 1 else 0
    have hmod : ((bit + 2 * r) % 2 == 1) = bxor b1 b2 := by dsimp [bit]; cases bxor b1 b2 <;> simp <;> omega
    have hdiv : (bit + 2 * r) / 2 = r := by dsimp [bit]; cases bxor b1 b2 <;> simp <;> omega
    simp only [List.length_cons, maskXor, combMaskXor]
    change (if (bit + 2 * r) % 2 == 1 then maskXor q_len m (combMaskXor q_len ms ((bit + 2 * r) / 2))
            else combMaskXor q_len ms ((bit + 2 * r) / 2)) =
           maskXor q_len (if b1 then maskXor q_len m (combMaskXor q_len ms (y1 / 2)) else combMaskXor q_len ms (y1 / 2))
                         (if b2 then maskXor q_len m (combMaskXor q_len ms (y2 / 2)) else combMaskXor q_len ms (y2 / 2))
    rw [hmod, hdiv]
    dsimp [r]
    rw [ihr]
    let x := combMaskXor q_len ms (y1 / 2)
    let y := combMaskXor q_len ms (y2 / 2)
    cases b1 <;> cases b2 <;> simp [bxor]
    · rw [← maskXor_assoc, maskXor_comm q_len m x, maskXor_assoc]
    · rw [maskXor_assoc]
    · rw [maskXor_assoc q_len m x (maskXor q_len m y), ← maskXor_assoc q_len x m y,
          maskXor_comm q_len x m, maskXor_assoc q_len m x y,
          ← maskXor_assoc q_len m m (maskXor q_len x y), maskXor_self,
          maskXor_zero_left q_len _ (maskXor_lt_pow2 q_len x y)]

theorem comb_combMaskXor (qs : List QuadForm) (ms : List Nat) (y : Nat) :
    comb quadXorMod qs (combMaskXor qs.length ms y) =
    comb quadXorMod (ms.map (comb quadXorMod qs)) y := by
  induction ms generalizing y with
  | nil => simp only [combMaskXor, comb_zero, List.map_nil]; rfl
  | cons m ms ih =>
    simp only [combMaskXor, List.map_cons, comb]
    rw [← ih (y / 2)]
    by_cases hy : (y % 2 == 1) = true
    · rw [if_pos hy, if_pos hy, comb_maskXor]
    · rw [if_neg hy, if_neg hy]

theorem imInSpan_qAdd {gs : List LinVec} {q1 q2 : QuadForm}
    (h1 : ImInSpan gs q1) (h2 : ImInSpan gs q2) : ImInSpan gs (qAdd q1 q2) := by
  intro r
  exact inSpan_add linXorMod gs (h1 r) (h2 r)

theorem matOfQuadNat_zero (i j : Nat) : matOfQuadNat qZero i j = false := by
  unfold matOfQuadNat
  by_cases h : i < 4 ∧ j < 4
  · rw [if_pos h]; exact evalCOutPivot_zero _
  · rw [if_neg h]

theorem matOfQuadNat_add (q1 q2 : QuadForm) (i j : Nat) :
    matOfQuadNat (qAdd q1 q2) i j = bxor (matOfQuadNat q1 i j) (matOfQuadNat q2 i j) := by
  unfold matOfQuadNat
  by_cases h : i < 4 ∧ j < 4
  · rw [if_pos h, if_pos h, if_pos h]; exact evalCOutPivot_add _ q1 q2
  · rw [if_neg h, if_neg h, if_neg h]; rfl

theorem colEmbed_zero (k : Fin 4) : colEmbed nvZero k = vZero := by
  funext c; unfold colEmbed nvZero vZero
  by_cases h : c.val < 16
  · rw [if_pos h, Bool.and_false]
  · rw [if_neg h]

theorem colEmbed_add (u1 u2 : NatVec) (k : Fin 4) :
    colEmbed (nvAdd u1 u2) k = vAdd (colEmbed u1 k) (colEmbed u2 k) := by
  funext c; dsimp only [colEmbed, nvAdd, vAdd]
  by_cases h : c.val < 16
  · rw [if_pos h, if_pos h, if_pos h]; exact and_bxor_distrib_left _ _ _
  · rw [if_neg h, if_neg h, if_neg h]; rfl

theorem rowEmbed_zero (k : Fin 4) : rowEmbed nvZero k = vZero := by
  funext c; unfold rowEmbed nvZero vZero
  by_cases h : 16 ≤ c.val
  · rw [if_pos h, Bool.and_false]
  · rw [if_neg h]

theorem rowEmbed_add (v1 v2 : NatVec) (k : Fin 4) :
    rowEmbed (nvAdd v1 v2) k = vAdd (rowEmbed v1 k) (rowEmbed v2 k) := by
  funext c; dsimp only [rowEmbed, nvAdd, vAdd]
  by_cases h : 16 ≤ c.val
  · rw [if_pos h, if_pos h, if_pos h]; exact and_bxor_distrib_left _ _ _
  · rw [if_neg h, if_neg h, if_neg h]; rfl

theorem iota_comb_outs_col (outs : List (Fin 16)) (y : Nat) (k j : Fin 4) :
    iota (comb quadXorMod (outs.map cOutIdx) y) ⟨16 + 4 * k.val + j.val, by omega⟩ =
    colEmbed (fun i => matOfQuadNat (comb quadXorMod (outs.map cOutIdx) y) i j.val) k := by
  induction outs generalizing y with
  | nil =>
    change iota qZero _ = colEmbed (fun i => matOfQuadNat qZero i j.val) k
    have h0 : (fun i => matOfQuadNat qZero i j.val) = nvZero := by funext i; exact matOfQuadNat_zero i j.val
    rw [h0, colEmbed_zero]; rfl
  | cons idx tl ih =>
    simp only [List.map_cons, comb]
    by_cases hy : (y % 2 == 1) = true
    · rw [if_pos hy]
      have h1 : iota (qAdd (cOutIdx idx) (comb quadXorMod (tl.map cOutIdx) (y / 2)))
                  ⟨16 + 4 * k.val + j.val, by omega⟩ =
                vAdd (iota (cOutIdx idx) ⟨16 + 4 * k.val + j.val, by omega⟩)
                     (iota (comb quadXorMod (tl.map cOutIdx) (y / 2)) ⟨16 + 4 * k.val + j.val, by omega⟩) := rfl
      have h2 : (fun i => matOfQuadNat (qAdd (cOutIdx idx) (comb quadXorMod (tl.map cOutIdx) (y / 2))) i j.val) =
                nvAdd (fun i => matOfQuadNat (cOutIdx idx) i j.val)
                      (fun i => matOfQuadNat (comb quadXorMod (tl.map cOutIdx) (y / 2)) i j.val) := by
        funext i; exact matOfQuadNat_add _ _ i j.val
      change iota (qAdd (cOutIdx idx) _) _ = colEmbed (fun i => matOfQuadNat (qAdd (cOutIdx idx) _) i j.val) k
      rw [h1, h2, colEmbed_add, iota_cOutIdx_col, ih (y / 2)]
    · rw [if_neg hy]; exact ih (y / 2)

theorem iota_comb_outs_row (outs : List (Fin 16)) (y : Nat) (k i : Fin 4) :
    iota (comb quadXorMod (outs.map cOutIdx) y) ⟨4 * i.val + k.val, by omega⟩ =
    rowEmbed (fun j => matOfQuadNat (comb quadXorMod (outs.map cOutIdx) y) i.val j) k := by
  induction outs generalizing y with
  | nil =>
    change iota qZero _ = rowEmbed (fun j => matOfQuadNat qZero i.val j) k
    have h0 : (fun j => matOfQuadNat qZero i.val j) = nvZero := by funext j; exact matOfQuadNat_zero i.val j
    rw [h0, rowEmbed_zero]; rfl
  | cons idx tl ih =>
    simp only [List.map_cons, comb]
    by_cases hy : (y % 2 == 1) = true
    · rw [if_pos hy]
      have h1 : iota (qAdd (cOutIdx idx) (comb quadXorMod (tl.map cOutIdx) (y / 2)))
                  ⟨4 * i.val + k.val, by omega⟩ =
                vAdd (iota (cOutIdx idx) ⟨4 * i.val + k.val, by omega⟩)
                     (iota (comb quadXorMod (tl.map cOutIdx) (y / 2)) ⟨4 * i.val + k.val, by omega⟩) := rfl
      have h2 : (fun j => matOfQuadNat (qAdd (cOutIdx idx) (comb quadXorMod (tl.map cOutIdx) (y / 2))) i.val j) =
                nvAdd (fun j => matOfQuadNat (cOutIdx idx) i.val j)
                      (fun j => matOfQuadNat (comb quadXorMod (tl.map cOutIdx) (y / 2)) i.val j) := by
        funext j; exact matOfQuadNat_add _ _ i.val j
      change iota (qAdd (cOutIdx idx) _) _ = rowEmbed (fun j => matOfQuadNat (qAdd (cOutIdx idx) _) i.val j) k
      rw [h1, h2, rowEmbed_add, iota_cOutIdx_row, ih (y / 2)]
    · rw [if_neg hy]; exact ih (y / 2)

def expand4 {α β : Type} (f : α → Fin 4 → β) : List α → List β
  | [] => []
  | x :: xs => f x ⟨0, by omega⟩ :: f x ⟨1, by omega⟩ :: f x ⟨2, by omega⟩ :: f x ⟨3, by omega⟩ :: expand4 f xs

theorem expand4_len {α β : Type} (f : α → Fin 4 → β) (xs : List α) :
    (expand4 f xs).length = 4 * xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp only [expand4, List.length_cons, ih]; omega

theorem expand4_mem {α β : Type} (f : α → Fin 4 → β) {xs : List α} {y : β}
    (hy : y ∈ expand4 f xs) : ∃ x ∈ xs, ∃ k : Fin 4, y = f x k := by
  induction xs with
  | nil => cases hy
  | cons x xs ih =>
    simp only [expand4, List.mem_cons] at hy
    rcases hy with rfl | rfl | rfl | rfl | hrest
    · exact ⟨x, List.Mem.head _, ⟨0, by omega⟩, rfl⟩
    · exact ⟨x, List.Mem.head _, ⟨1, by omega⟩, rfl⟩
    · exact ⟨x, List.Mem.head _, ⟨2, by omega⟩, rfl⟩
    · exact ⟨x, List.Mem.head _, ⟨3, by omega⟩, rfl⟩
    · obtain ⟨x', hx', k, rfl⟩ := ih hrest
      exact ⟨x', List.Mem.tail _ hx', k, rfl⟩

theorem nthDef_expand4 {α β : Type} (da : α) (db : β) (f : α → Fin 4 → β) (xs : List α) :
    ∀ s, s < 4 * xs.length →
      nthDef db (expand4 f xs) s = f (nthDef da xs (s / 4)) ⟨s % 4, by omega⟩ := by
  induction xs with
  | nil => intro s hs; simp at hs
  | cons x xs ih =>
    intro s hs
    simp only [List.length_cons] at hs
    by_cases hs4 : s < 4
    · have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;> rfl
    · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 4 := ⟨s - 4, by omega⟩
      have hs' : s' < 4 * xs.length := by omega
      have hdiv : (s' + 4) / 4 = s' / 4 + 1 := by omega
      have hmod : (s' + 4) % 4 = s' % 4 := by omega
      have hnth : nthDef db (expand4 f (x :: xs)) (s' + 4) = nthDef db (expand4 f xs) s' := rfl
      rw [hnth, ih s' hs', hdiv]
      simp only [nthDef_succ]
      congr 1; exact Fin.ext hmod.symm

def rectPairs : List Nat → List Nat → List (Nat × Nat)
  | [], _ => []
  | i :: is, js => js.map (fun j => (i, j)) ++ rectPairs is js

theorem rectPairs_len (is js : List Nat) :
    (rectPairs is js).length = is.length * js.length := by
  induction is with
  | nil => simp [rectPairs]
  | cons i is ih => simp only [rectPairs, List.length_append, List.length_map, List.length_cons, ih, Nat.add_mul, Nat.one_mul]; omega

theorem mem_rectPairs {is js : List Nat} {i j : Nat} (hi : i ∈ is) (hj : j ∈ js) :
    (i, j) ∈ rectPairs is js := by
  induction is with
  | nil => cases hi
  | cons x xs ih =>
    simp only [rectPairs]
    cases hi with
    | head => exact List.mem_append_left _ (by rw [List.mem_map]; exact ⟨j, hj, rfl⟩)
    | tail _ h => exact List.mem_append_right _ (ih h)

def encodePairs : List (Nat × Nat) → (Nat → Nat → Bool) → Nat
  | [], _ => 0
  | (i, j) :: rest, M => (if M i j then 1 else 0) + 2 * encodePairs rest M

theorem encodePairs_lt_pow2 (ps : List (Nat × Nat)) (M : Nat → Nat → Bool) :
    encodePairs ps M < pow2 ps.length := by
  induction ps with
  | nil => simp [encodePairs]
  | cons ij rest ih =>
    rcases ij with ⟨i, j⟩
    simp only [encodePairs, List.length_cons, pow2_succ]
    cases M i j <;> simp <;> omega

theorem encodePairs_inj_on {ps : List (Nat × Nat)} {M1 M2 : Nat → Nat → Bool}
    (heq : encodePairs ps M1 = encodePairs ps M2) :
    ∀ ij ∈ ps, M1 ij.1 ij.2 = M2 ij.1 ij.2 := by
  induction ps with
  | nil => intro _ h; cases h
  | cons hd rest ih =>
    rcases hd with ⟨i, j⟩
    simp only [encodePairs] at heq
    have h12 : M1 i j = M2 i j := by
      cases h1 : M1 i j <;> cases h2 : M2 i j <;> rw [h1, h2] at heq <;> simp at heq <;> omega
    have hrest : encodePairs rest M1 = encodePairs rest M2 := by
      rw [h12] at heq
      cases M2 i j <;> simp at heq <;> omega
    intro ij hij
    cases hij with
    | head => exact h12
    | tail _ hm => exact ih hrest ij hm

theorem pow2_add (a b : Nat) : pow2 (a + b) = pow2 a * pow2 b := by
  induction a with
  | zero => simp
  | succ a ih => simp only [Nat.succ_add, pow2_succ, ih, Nat.mul_assoc]

theorem pair_code_inj {P n1 n2 r1 r2 : Nat} (hn1 : n1 < P) (hn2 : n2 < P)
    (heq : n1 + P * r1 = n2 + P * r2) : n1 = n2 ∧ r1 = r2 := by
  have hr : r1 = r2 := by
    by_cases hlt : r1 < r2
    · have : P * r2 ≥ P * (r1 + 1) := Nat.mul_le_mul_left P (by omega)
      rw [Nat.mul_add, Nat.mul_one] at this; omega
    · by_cases hgt : r2 < r1
      · have : P * r1 ≥ P * (r2 + 1) := Nat.mul_le_mul_left P (by omega)
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      · omega
  subst hr
  exact ⟨by omega, rfl⟩

theorem nthDef_map {α β : Type} (da : α) (db : β) (f : α → β) (xs : List α) :
    ∀ i, i < xs.length → nthDef db (xs.map f) i = f (nthDef da xs i) := by
  induction xs with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    intro i hi
    cases i with
    | zero => rfl
    | succ i' => simp only [List.length_cons] at hi; exact ih i' (by omega)

/-- Coefficient positions from the output list inside the pivot rectangle. -/
def targetPairs (outs : List (Fin 16)) (rows cols : List Nat) : List (Nat × Nat) :=
  (rectPairs rows cols).filter (fun ij => (outs.map Fin.val).contains (4 * ij.1 + ij.2))

private theorem matOfQuadNat_comb_off {i j : Nat} (hi : i < 4) (hj : j < 4)
    (outs : List (Fin 16)) (y : Nat) (hoff : 4*i+j ∉ outs.map Fin.val) :
    matOfQuadNat (comb quadXorMod (outs.map cOutIdx) y) i j = false := by
  induction outs generalizing y with
  | nil => exact matOfQuadNat_zero _ _
  | cons o os ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hoff
    have hb : matOfQuadNat (cOutIdx o) i j = false := by
      unfold matOfQuadNat
      rw [ite_eq_left ⟨hi,hj⟩]
      have h := evalCOutPivot_cOutList o.val (4*i+j) o.isLt (by omega)
      unfold cOutList at h
      rw [nthDef_finList_map qZero cOutIdx o, beq_false_of_ne' (Ne.symm hoff.1)] at h
      exact h
    simp only [List.map_cons, comb]
    by_cases h : (y % 2 == 1) = true
    · rw [ite_eq_left h]
      change matOfQuadNat (qAdd (cOutIdx o) _) i j = false
      rw [matOfQuadNat_add, hb, ih _ hoff.2]
      rfl
    · rw [ite_eq_right h, ih _ hoff.2]

theorem loomis_whitney_target_quotient (outs : List (Fin 16)) (qs : List QuadForm) (gs : List LinVec)
    (hnd : NoDup outs)
    (him : ∀ idx ∈ outs, ∃ q_ext, InSpan quadXorMod qs q_ext ∧ ImInSpan gs (qAdd (cOutIdx idx) q_ext)) :
    ∃ rows cols : List Nat, rows.length ≤ 4 ∧ cols.length ≤ 4 ∧
      NoDup rows ∧ NoDup cols ∧ (∀ i ∈ rows, i < 4) ∧ (∀ j ∈ cols, j < 4) ∧
      outs.length ≤ qs.length + (targetPairs outs rows cols).length ∧
      4 * rows.length + 4 * cols.length ≤ gs.length := by
  let c := outs.length
  let q_len := qs.length
  have hex_mask : ∀ r, r < c → ∃ m, m < pow2 q_len ∧
      ImInSpan gs (qAdd (cOutIdx (nthDef ⟨0, by omega⟩ outs r)) (comb quadXorMod qs m)) := by
    intro r hr
    obtain ⟨q_ext, ⟨m, hmlt, hmeq⟩, him_r⟩ := him _ (nthDef_mem ⟨0, by omega⟩ outs r hr)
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
  have hnth_append_left : ∀ {α : Type} (d : α) (xs ys : List α) (i : Nat),
      i < xs.length → nthDef d (xs ++ ys) i = nthDef d xs i := by
    intro α d xs ys i hi
    induction xs generalizing i with
    | nil => simp at hi
    | cons _ xtl ih => cases i with | zero => rfl | succ i' => simp only [List.length_cons] at hi; exact ih i' (by omega)
  have hnth_append_right : ∀ {α : Type} (d : α) (xs ys : List α) (i : Nat),
      xs.length ≤ i → nthDef d (xs ++ ys) i = nthDef d ys (i - xs.length) := by
    intro α d xs ys i hi
    induction xs generalizing i with
    | nil => simp
    | cons _ xtl ih =>
      cases i with
      | zero => simp at hi
      | succ i' =>
        simp only [List.length_cons, List.cons_append, nthDef_succ] at hi ⊢
        have hsub : i' + 1 - (xtl.length + 1) = i' - xtl.length := by omega
        rw [hsub, ih i' (by omega)]
  have hcomb_im : ∀ y : Nat,
      ImInSpan gs (qAdd (comb quadXorMod (outs.map cOutIdx) y)
                        (comb quadXorMod qs (combMaskXor q_len ms y))) := by
    intro y
    rw [comb_combMaskXor qs ms y]
    suffices ∀ (k : Nat) (os : List (Fin 16)) (μs : List Nat) (z : Nat),
        os.length = k → μs.length = k →
        (∀ r < k, ImInSpan gs (qAdd (cOutIdx (nthDef ⟨0, by omega⟩ os r))
                                    (comb quadXorMod qs (nthDef 0 μs r)))) →
        ImInSpan gs (qAdd (comb quadXorMod (os.map cOutIdx) z)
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
          · rw [hnth_append_left 0 _ _ i (by simp [hin]), ihn i hin]
          · have hieq : i = n := by omega
            rw [hieq]
            have hlen_r : ((List.range n).map f).length = n := by simp
            rw [hnth_append_right 0 _ _ n (by simp), hlen_r, Nat.sub_self]; rfl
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
        have h := hall (r + 1) (by omega)
        simpa using h)
      simp only [List.map_cons, comb]
      by_cases hz : (z % 2 == 1) = true
      · rw [if_pos hz, if_pos hz]
        change ImInSpan gs (qAdd (qAdd (cOutIdx o0) (comb quadXorMod (otl.map cOutIdx) (z / 2)))
                                 (qAdd (comb quadXorMod qs μ0) (comb quadXorMod (μtl.map (comb quadXorMod qs)) (z / 2))))
        rw [qAdd_four_rearr]
        exact imInSpan_qAdd h0 htl
      · rw [if_neg hz, if_neg hz]; exact htl
  have hker_im : ∀ y, combMaskXor q_len ms y = 0 → ImInSpan gs (comb quadXorMod (outs.map cOutIdx) y) := by
    intro y hy0
    have h := hcomb_im y
    rw [hy0, comb_zero] at h
    change ImInSpan gs (qAdd _ qZero) at h
    rw [qAdd_zero_lw] at h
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
  have hcol_gs : ∀ u ∈ colBasis, ∀ k : Fin 4, InSpan linXorMod gs (colEmbed u k) := by
    apply hQ_col (fun u => ∀ k : Fin 4, InSpan linXorMod gs (colEmbed u k))
    · intro k; rw [colEmbed_zero]; exact inSpan_zero linXorMod gs
    · intro x y hx hy k; rw [colEmbed_add]; exact inSpan_add linXorMod gs (hx k) (hy k)
    · rintro _ ⟨y, _, hy0, j, rfl⟩ k
      rw [← iota_comb_outs_col outs y k j]
      exact hker_im y hy0 _
  have hrow_gs : ∀ v ∈ rowBasis, ∀ k : Fin 4, InSpan linXorMod gs (rowEmbed v k) := by
    apply hQ_row (fun v => ∀ k : Fin 4, InSpan linXorMod gs (rowEmbed v k))
    · intro k; rw [rowEmbed_zero]; exact inSpan_zero linXorMod gs
    · intro x y hx hy k; rw [rowEmbed_add]; exact inSpan_add linXorMod gs (hx k) (hy k)
    · rintro _ ⟨y, _, hy0, i, rfl⟩ k
      rw [← iota_comb_outs_row outs y k i]
      exact hker_im y hy0 _
  let lwVecs : List LinVec := expand4 colEmbed colBasis ++ expand4 rowEmbed rowBasis
  let lwCoords : List Nat :=
    expand4 (fun p k => 4 * p + k.val) colPivs ++
    expand4 (fun p k => 16 + 4 * k.val + p) rowPivs
  have hlen_lw : lwVecs.length = 4 * a + 4 * b := by
    simp [lwVecs, expand4_len, a, b]
  have hcc_len : (expand4 (fun p k => 4 * p + k.val) colPivs).length = 4 * a := by
    rw [expand4_len, hd_col.1]
  have hcoords_lt32 : ∀ t, t < 4 * a + 4 * b → nthDef 0 lwCoords t < 32 := by
    intro t ht
    by_cases ht1 : t < 4 * a
    · rw [hnth_append_left 0 _ _ t (by rw [hcc_len]; exact ht1),
          nthDef_expand4 0 0 _ colPivs t (by rw [hd_col.1]; exact ht1)]
      have hp_lt : nthDef 0 colPivs (t / 4) < 4 :=
        hd_col.2.2.1 _ (nthDef_mem 0 colPivs (t / 4) (by rw [hd_col.1]; omega))
      omega
    · rw [hnth_append_right 0 _ _ t (by rw [hcc_len]; omega), hcc_len,
          nthDef_expand4 0 0 _ rowPivs (t - 4 * a) (by rw [hd_row.1]; omega)]
      have hp_lt : nthDef 0 rowPivs ((t - 4 * a) / 4) < 4 :=
        hd_row.2.2.1 _ (nthDef_mem 0 rowPivs ((t - 4 * a) / 4) (by rw [hd_row.1]; omega))
      omega
  let evalLW (t : Nat) (v : LinVec) : Bool :=
    if ht : t < 4 * a + 4 * b then v ⟨nthDef 0 lwCoords t, hcoords_lt32 t ht⟩ else false
  have hpiv_lw : ∀ s t, s < lwVecs.length → t < lwVecs.length →
      evalLW t (nthDef vZero lwVecs s) = (s == t) := by
    intro s t hs ht
    rw [hlen_lw] at hs ht
    dsimp only [evalLW]; rw [dif_pos ht]
    have hvc_len : (expand4 colEmbed colBasis).length = 4 * a := expand4_len _ _
    by_cases hs1 : s < 4 * a
    · rw [hnth_append_left vZero _ _ s (by rw [hvc_len]; exact hs1),
          nthDef_expand4 nvZero vZero colEmbed colBasis s hs1]
      by_cases ht1 : t < 4 * a
      · have hc_eq : nthDef 0 lwCoords t = 4 * nthDef 0 colPivs (t / 4) + (t % 4) := by
          rw [hnth_append_left 0 _ _ t (by rw [hcc_len]; exact ht1),
              nthDef_expand4 0 0 _ colPivs t (by rw [hd_col.1]; exact ht1)]
        have hp_lt : nthDef 0 colPivs (t / 4) < 4 :=
          hd_col.2.2.1 _ (nthDef_mem 0 colPivs (t / 4) (by rw [hd_col.1]; omega))
        dsimp only [colEmbed]
        rw [if_pos (by omega)]
        have hmod_c : (nthDef 0 lwCoords t) % 4 = t % 4 := by rw [hc_eq]; omega
        have hdiv_c : (nthDef 0 lwCoords t) / 4 = nthDef 0 colPivs (t / 4) := by rw [hc_eq]; omega
        rw [hmod_c, hdiv_c, hd_col.2.2.2.2 (s / 4) (t / 4) (by omega) (by omega)]
        by_cases hst : s = t
        · subst hst; simp
        · rw [beq_false_of_ne' hst]
          cases h1 : (t % 4 == s % 4)
          · rfl
          · cases h2 : (s / 4 == t / 4)
            · rfl
            · exfalso; apply hst; have e1 := eq_of_beq h1; have e2 := eq_of_beq h2; omega
      · have hc_eq : nthDef 0 lwCoords t =
            16 + 4 * ((t - 4 * a) % 4) + nthDef 0 rowPivs ((t - 4 * a) / 4) := by
          rw [hnth_append_right 0 _ _ t (by rw [hcc_len]; omega), hcc_len,
              nthDef_expand4 0 0 _ rowPivs (t - 4 * a) (by rw [hd_row.1]; omega)]
        dsimp only [colEmbed]
        rw [if_neg (by omega), beq_false_of_ne' (by omega)]
    · rw [hnth_append_right vZero _ _ s (by rw [hvc_len]; omega), hvc_len,
          nthDef_expand4 nvZero vZero rowEmbed rowBasis (s - 4 * a) (by omega)]
      by_cases ht1 : t < 4 * a
      · have hc_eq : nthDef 0 lwCoords t = 4 * nthDef 0 colPivs (t / 4) + (t % 4) := by
          rw [hnth_append_left 0 _ _ t (by rw [hcc_len]; exact ht1),
              nthDef_expand4 0 0 _ colPivs t (by rw [hd_col.1]; exact ht1)]
        have hp_lt : nthDef 0 colPivs (t / 4) < 4 :=
          hd_col.2.2.1 _ (nthDef_mem 0 colPivs (t / 4) (by rw [hd_col.1]; omega))
        dsimp only [rowEmbed]
        rw [if_neg (by omega), beq_false_of_ne' (by omega)]
      · have hc_eq : nthDef 0 lwCoords t =
            16 + 4 * ((t - 4 * a) % 4) + nthDef 0 rowPivs ((t - 4 * a) / 4) := by
          rw [hnth_append_right 0 _ _ t (by rw [hcc_len]; omega), hcc_len,
              nthDef_expand4 0 0 _ rowPivs (t - 4 * a) (by rw [hd_row.1]; omega)]
        have hp_lt : nthDef 0 rowPivs ((t - 4 * a) / 4) < 4 :=
          hd_row.2.2.1 _ (nthDef_mem 0 rowPivs ((t - 4 * a) / 4) (by rw [hd_row.1]; omega))
        dsimp only [rowEmbed]
        rw [if_pos (by omega)]
        have hdiv_r : (nthDef 0 lwCoords t - 16) / 4 = (t - 4 * a) % 4 := by rw [hc_eq]; omega
        have hmod_r : (nthDef 0 lwCoords t - 16) % 4 = nthDef 0 rowPivs ((t - 4 * a) / 4) := by rw [hc_eq]; omega
        rw [hdiv_r, hmod_r, hd_row.2.2.2.2 ((s - 4 * a) / 4) ((t - 4 * a) / 4) (by omega) (by omega)]
        by_cases hst : s = t
        · subst hst; simp
        · rw [beq_false_of_ne' hst]
          cases h1 : ((t - 4 * a) % 4 == (s - 4 * a) % 4)
          · rfl
          · cases h2 : ((s - 4 * a) / 4 == (t - 4 * a) / 4)
            · rfl
            · exfalso; apply hst; have e1 := eq_of_beq h1; have e2 := eq_of_beq h2; omega
  have h4ab_le_gs : 4 * a + 4 * b ≤ gs.length := by
    rw [← hlen_lw]
    apply pivots_le_length linXorMod gs lwVecs evalLW
    · intro t; dsimp [evalLW]; by_cases ht : t < 4 * a + 4 * b; { rw [dif_pos ht]; rfl }; { rw [dif_neg ht] }
    · intro t x y; dsimp [evalLW]; by_cases ht : t < 4 * a + 4 * b; { rw [dif_pos ht, dif_pos ht, dif_pos ht]; rfl }; { rw [dif_neg ht, dif_neg ht, dif_neg ht]; rfl }
    · exact hpiv_lw
    · intro v hv
      rcases List.mem_append.mp hv with hc | hr
      · obtain ⟨u, hu, k, rfl⟩ := expand4_mem colEmbed hc
        exact hcol_gs u hu k
      · obtain ⟨w, hw, k, rfl⟩ := expand4_mem rowEmbed hr
        exact hrow_gs w hw k
  let rPairs := targetPairs outs colPivs rowPivs
  let phi (y : Nat) : Nat :=
    combMaskXor q_len ms y + pow2 q_len * encodePairs rPairs (matOfQuadNat (comb quadXorMod (outs.map cOutIdx) y))
  have hc_le : c ≤ q_len + rPairs.length := by
    apply le_of_pow2_le
    apply inj_le (pow2 (q_len + rPairs.length)) (pow2 c) phi
    · intro y _
      dsimp [phi]
      rw [pow2_add]
      have h1 := combMaskXor_lt_pow2 q_len ms y
      have h2 := encodePairs_lt_pow2 rPairs (matOfQuadNat (comb quadXorMod (outs.map cOutIdx) y))
      have hle : pow2 q_len * (encodePairs rPairs (matOfQuadNat (comb quadXorMod (outs.map cOutIdx) y)) + 1) ≤
                 pow2 q_len * pow2 (rPairs.length) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hle
      omega
    · intro y1 y2 hy1 hy2 heq
      obtain ⟨hf_eq, hr_eq⟩ := pair_code_inj (combMaskXor_lt_pow2 q_len ms y1)
        (combMaskXor_lt_pow2 q_len ms y2) heq
      let y := maskXor c y1 y2
      have hy_lt : y < pow2 c := maskXor_lt_pow2 c y1 y2
      have hfy0 : combMaskXor q_len ms y = 0 := by
        dsimp [y]
        rw [← hms_len, combMaskXor_maskXor q_len ms hms_lt y1 y2, hf_eq, maskXor_self]
      have hq_xor : comb quadXorMod (outs.map cOutIdx) y =
          qAdd (comb quadXorMod (outs.map cOutIdx) y1) (comb quadXorMod (outs.map cOutIdx) y2) := by
        have hlen_m : (outs.map cOutIdx).length = c := by simp [c]
        dsimp [y]; rw [← hlen_m]; exact comb_maskXor quadXorMod (outs.map cOutIdx) y1 y2
      let My := matOfQuadNat (comb quadXorMod (outs.map cOutIdx) y)
      have hMy_rect0 : ∀ i ∈ colPivs, ∀ j ∈ rowPivs, My i j = false := by
        intro i hi j hj
        by_cases hon : 4*i+j ∈ outs.map Fin.val
        · have hp : (i,j) ∈ rPairs := by
            apply List.mem_filter.mpr
            exact ⟨mem_rectPairs hi hj, List.contains_iff_mem.mpr hon⟩
          have hij := encodePairs_inj_on hr_eq (i, j) hp
          dsimp [My]; rw [hq_xor, matOfQuadNat_add, hij, bxor_self]
        · exact matOfQuadNat_comb_off (hd_col.2.2.1 i hi) (hd_row.2.2.1 j hj) _ _ hon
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
  exact ⟨colPivs,rowPivs,hd_col.1 ▸ ha4,hd_row.1 ▸ hb4,
    hd_col.2.1,hd_row.2.1,hd_col.2.2.1,hd_row.2.2.1,hc_le,
    hd_col.1 ▸ hd_row.1 ▸ h4ab_le_gs⟩

theorem loomis_whitney_quotient (outs : List (Fin 16)) (qs : List QuadForm) (gs : List LinVec)
    (hnd : NoDup outs)
    (him : ∀ idx ∈ outs, ∃ q_ext, InSpan quadXorMod qs q_ext ∧ ImInSpan gs (qAdd (cOutIdx idx) q_ext)) :
    ∃ a b : Nat, a ≤ 4 ∧ b ≤ 4 ∧ outs.length ≤ qs.length + a * b ∧ 4 * a + 4 * b ≤ gs.length := by
  obtain ⟨rows,cols,hr,hc,_,_,_,_,ho,hg⟩ := loomis_whitney_target_quotient outs qs gs hnd him
  have hp := List.length_filter_le (fun ij : Nat × Nat =>
    (outs.map Fin.val).contains (4 * ij.1 + ij.2)) (rectPairs rows cols)
  rw [rectPairs_len] at hp
  exact ⟨rows.length,cols.length,hr,hc,
    Nat.le_trans ho (Nat.add_le_add_left hp _),hg⟩

theorem loomis_whitney_minDim (outs : List (Fin 16)) (qs : List QuadForm) (gs : List LinVec)
    (hnd : NoDup outs)
    (him : ∀ idx ∈ outs, ∃ q_ext, InSpan quadXorMod qs q_ext ∧ ImInSpan gs (qAdd (cOutIdx idx) q_ext)) :
    minDimLW (outs.length - qs.length) ≤ gs.length := by
  obtain ⟨a, b, ha, hb, hc_le, hd_le⟩ := loomis_whitney_quotient outs qs gs hnd him
  have hout16 : outs.length ≤ 16 := by
    apply inj_le 16 outs.length (fun i => (nthDef ⟨0, by omega⟩ outs i).val)
    · intro i _; exact (nthDef ⟨0, by omega⟩ outs i).isLt
    · intro i j hi hj heq
      exact nthDef_inj_of_noDup ⟨0, by omega⟩ outs hnd i j hi hj (Fin.ext heq)
  exact Nat.le_trans (minDimLW_le_rect ha hb (by omega) (by omega)) hd_le

/-! ### Part 3: Discrete IVT Output-Finalization Split (`exists_output_split`) -/

theorem noDup_map_fin_succ {n : Nat} : ∀ (xs : List (Fin n)), NoDup xs → NoDup (xs.map Fin.succ)
  | [], _ => trivial
  | x :: xs, ⟨hx, htl⟩ =>
    ⟨fun hm => by
       rw [List.mem_map] at hm
       obtain ⟨y, hy, heq⟩ := hm
       have hval : y.val + 1 = x.val + 1 := congrArg Fin.val heq
       have hxy : y = x := Fin.ext (by omega)
       subst hxy; exact hx hy,
     noDup_map_fin_succ xs htl⟩

theorem noDup_finList (n : Nat) : NoDup (finList n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_, noDup_map_fin_succ (finList n) ih⟩
    intro hm
    rw [List.mem_map] at hm
    obtain ⟨_, _, heq⟩ := hm
    cases heq

noncomputable def unwrittenOutIdxs (outs : List Nat) (seg2 : List Inst) : List (Fin 16) :=
  (finList 16).filter (fun idx => decide (nthDef 0 outs idx.val ∉ seg2.map instDst))

noncomputable def writtenOutIdxs (outs : List Nat) (seg2 : List Inst) : List (Fin 16) :=
  (finList 16).filter (fun idx => decide (nthDef 0 outs idx.val ∈ seg2.map instDst))

theorem outIdxs_partition_len (outs : List Nat) (seg2 : List Inst) :
    (unwrittenOutIdxs outs seg2).length + (writtenOutIdxs outs seg2).length = 16 := by
  have hp := filter_partition_length
    (fun (idx : Fin 16) => decide (nthDef 0 outs idx.val ∉ seg2.map instDst))
    (fun (idx : Fin 16) => decide (nthDef 0 outs idx.val ∈ seg2.map instDst))
    (finList 16)
    (fun idx _ => by
      by_cases h : nthDef 0 outs idx.val ∈ seg2.map instDst
      · rw [decide_eq_true h, decide_eq_false (fun hn => hn h)]; rfl
      · rw [decide_eq_false h, decide_eq_true h]; rfl)
  rw [length_finList] at hp
  exact hp.symm

theorem runOps_not_dst_eq (ops : List Inst) :
    ∀ {mem finalMem : Mem} {cost finalCost a : Nat},
      runOps mem cost ops = some (finalMem, finalCost) →
      a ∉ ops.map instDst →
      memGet finalMem a = memGet mem a := by
  induction ops with
  | nil =>
    intro mem finalMem _ _ _ hrun _
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hrun
    rw [hrun.1]
  | cons inst rest ih =>
    intro mem finalMem cost finalCost a hrun hnin
    unfold runOps at hrun
    cases hs : stepInst mem cost inst with
    | none => rw [hs] at hrun; cases hrun
    | some mc =>
      rcases mc with ⟨mem', cost'⟩
      rw [hs] at hrun
      have hne : a ≠ instDst inst := fun he => hnin (by simp [he])
      have hnin_tl : a ∉ rest.map instDst := fun hm => hnin (List.Mem.tail _ hm)
      rw [ih hrun hnin_tl, stepInst_other_eq hs hne]

theorem unwrittenOutIdxs_step_le {outs : List Nat} (hlen : outs.length = 16) (hnd : NoDup outs)
    (inst : Inst) (rest : List Inst) :
    (unwrittenOutIdxs outs rest).length ≤ (unwrittenOutIdxs outs (inst :: rest)).length + 1 := by
  let L_rest := unwrittenOutIdxs outs rest
  let L_cons := unwrittenOutIdxs outs (inst :: rest)
  have hnd_rest : NoDup L_rest := noDup_filter _ (noDup_finList 16)
  by_cases hex : ∃ idx0 ∈ L_rest, nthDef 0 outs idx0.val = instDst inst
  · obtain ⟨idx0, _, heq0⟩ := hex
    have hle := noDup_sublist_le ⟨0, by omega⟩ hnd_rest (ys := idx0 :: L_cons) (fun idx hidx => by
      by_cases hij : idx = idx0
      · subst hij; exact List.Mem.head _
      · apply List.Mem.tail
        obtain ⟨hin16, hnin_r⟩ := mem_filter_imp _ hidx
        have hnin_rest : nthDef 0 outs idx.val ∉ rest.map instDst := of_decide_eq_true hnin_r
        have hne_dst : nthDef 0 outs idx.val ≠ instDst inst := by
          intro he
          rw [← heq0] at he
          have hv := nthDef_inj_of_noDup 0 outs hnd idx.val idx0.val
            (by rw [hlen]; exact idx.isLt) (by rw [hlen]; exact idx0.isLt) he
          exact hij (Fin.ext hv)
        have hnin_cons : nthDef 0 outs idx.val ∉ (inst :: rest).map instDst := by
          intro hm
          simp only [List.map_cons, List.mem_cons] at hm
          rcases hm with heq | h
          · exact hne_dst heq
          · exact hnin_rest h
        exact mem_filter_of _ hin16 (decide_eq_true hnin_cons))
    simpa [L_rest, L_cons] using hle
  · have hle := noDup_sublist_le ⟨0, by omega⟩ hnd_rest (ys := L_cons) (fun idx hidx => by
      obtain ⟨hin16, hnin_r⟩ := mem_filter_imp _ hidx
      have hnin_rest : nthDef 0 outs idx.val ∉ rest.map instDst := of_decide_eq_true hnin_r
      have hne_dst : nthDef 0 outs idx.val ≠ instDst inst := fun he => hex ⟨idx, hidx, he⟩
      have hnin_cons : nthDef 0 outs idx.val ∉ (inst :: rest).map instDst := by
        intro hm
        simp only [List.map_cons, List.mem_cons] at hm
        rcases hm with heq | h
        · exact hne_dst heq
        · exact hnin_rest h
      exact mem_filter_of _ hin16 (decide_eq_true hnin_cons))
    dsimp [L_rest, L_cons] at hle; omega

theorem exists_output_split (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (k : Nat) (hk : k ≤ 16) :
    ∃ seg1 seg2 : List Inst,
      p.ops = seg1 ++ seg2 ∧
      (unwrittenOutIdxs p.outputs seg2).length = k ∧
      (writtenOutIdxs p.outputs seg2).length = 16 - k := by
  obtain ⟨hlen_out, _, hnd_out⟩ := noDup_outputs_of_valid hcol
  obtain ⟨_, _, hnth_out⟩ := collectOutputs_props p.outputs hcol
  have hzero_start : (unwrittenOutIdxs p.outputs p.ops).length = 0 := by
    suffices unwrittenOutIdxs p.outputs p.ops = [] by rw [this]; rfl
    unfold unwrittenOutIdxs
    suffices ∀ xs : List (Fin 16),
        xs.filter (fun idx => decide (nthDef 0 p.outputs idx.val ∉ p.ops.map instDst)) = [] from
      this (finList 16)
    intro xs; induction xs with
    | nil => rfl
    | cons idx tl ih =>
      have hmem_dst : nthDef 0 p.outputs idx.val ∈ p.ops.map instDst := by
        by_cases hm : nthDef 0 p.outputs idx.val ∈ p.ops.map instDst
        · exact hm
        · exfalso
          have heq_mem := runOps_not_dst_eq p.ops hrun hm
          have hfin := hnth_out idx.val (by rw [hlen_out]; exact idx.isLt)
          rw [heq_mem] at hfin
          have hqz := (initMem_validDeg_and_qZero p.inputs _ _ hfin).2
          have hq_exp : qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val) = cOutIdx idx := by
            have : idx.val = 4 * (idx.val / 4) + idx.val % 4 := by omega
            conv => lhs; rw [this]
            exact qOfPoly_expected ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩
          rw [hq_exp] at hqz
          have hp1 := evalCOutPivot_cOutList idx.val idx.val idx.isLt idx.isLt
          unfold cOutList at hp1
          rw [nthDef_finList_map qZero cOutIdx idx, hqz, evalCOutPivot_zero] at hp1
          simp at hp1
      rw [filter_cons_neg _ idx tl (decide_eq_false (fun hn => hn hmem_dst)), ih]
  suffices ∀ (ops : List Inst),
      (unwrittenOutIdxs p.outputs ops).length ≤ k →
      ∃ seg1 seg2, ops = seg1 ++ seg2 ∧ (unwrittenOutIdxs p.outputs seg2).length = k by
    obtain ⟨seg1, seg2, heq, hlen1⟩ := this p.ops (by omega)
    have hpart := outIdxs_partition_len p.outputs seg2
    exact ⟨seg1, seg2, heq, hlen1, by omega⟩
  intro ops
  induction ops with
  | nil =>
    intro hle
    have h16 : (unwrittenOutIdxs p.outputs []).length = 16 := by
      have hp := outIdxs_partition_len p.outputs []
      have hw0 : writtenOutIdxs p.outputs [] = [] := by
        unfold writtenOutIdxs
        suffices ∀ xs : List (Fin 16), xs.filter (fun _ => false) = [] from this (finList 16)
        intro xs; induction xs with | nil => rfl | cons _ _ ih => exact ih
      rw [hw0] at hp; simp at hp; exact hp
    exact ⟨[], [], rfl, by omega⟩
  | cons inst rest ih =>
    intro hle
    by_cases heq : (unwrittenOutIdxs p.outputs (inst :: rest)).length = k
    · exact ⟨[], inst :: rest, rfl, heq⟩
    · have hstep := unwrittenOutIdxs_step_le hlen_out hnd_out inst rest
      obtain ⟨s1, s2, hs, hk2⟩ := ih (by omega)
      exact ⟨inst :: s1, s2, by rw [hs, List.cons_append], hk2⟩

/-! ### Part 4: Unwritten vs Written `QZero` Hits & Segment 1 + Segment 2 Span Invariants -/

noncomputable def unwAddrHits (addr : Nat) (written : List Nat) (srcs : List Nat) : Nat :=
  sumList (fun s => b2n (decide (s = addr ∧ addr ∉ written))) srcs

noncomputable def traceUnwNonMulHits (addr : Nat) : Mem → List Nat → List Inst → Nat
  | _, _, [] => 0
  | mem, written, inst :: rest =>
    (if isMulInst inst then 0 else unwAddrHits addr written (instSrcs inst)) +
    match stepInst mem 0 inst with
    | some (mem', _) => traceUnwNonMulHits addr mem' (instDst inst :: written) rest
    | none => 0

noncomputable def traceUnwMulHits (addr : Nat) : Mem → List Nat → List Inst → Nat
  | _, _, [] => 0
  | mem, written, inst :: rest =>
    (if isMulInst inst then unwAddrHits addr written (instSrcs inst) else 0) +
    match stepInst mem 0 inst with
    | some (mem', _) => traceUnwMulHits addr mem' (instDst inst :: written) rest
    | none => 0

noncomputable def wrPredCount (S : Nat) (written : List Nat) (mem : Mem) (srcs : List Nat) : Nat :=
  sumList (fun s =>
    match memGet mem s with
    | some v => b2n (decide (s > S ∧ s ∈ written ∧ isQZero v))
    | none => 0) srcs

noncomputable def traceWrNonMulQZero (S : Nat) : Mem → List Nat → List Inst → Nat
  | _, _, [] => 0
  | mem, written, inst :: rest =>
    (if isMulInst inst then 0 else wrPredCount S written mem (instSrcs inst)) +
    match stepInst mem 0 inst with
    | some (mem', _) => traceWrNonMulQZero S mem' (instDst inst :: written) rest
    | none => 0

noncomputable def traceWrMulQZero (S : Nat) : Mem → List Nat → List Inst → Nat
  | _, _, [] => 0
  | mem, written, inst :: rest =>
    (if isMulInst inst then wrPredCount S written mem (instSrcs inst) else 0) +
    match stepInst mem 0 inst with
    | some (mem', _) => traceWrMulQZero S mem' (instDst inst :: written) rest
    | none => 0

def writtenAfter : List Nat → List Inst → List Nat
  | w, [] => w
  | w, inst :: rest => writtenAfter (instDst inst :: w) rest

theorem mem_writtenAfter_iff (w : List Nat) (ops : List Inst) (a : Nat) :
    a ∈ writtenAfter w ops ↔ a ∈ ops.map instDst ∨ a ∈ w := by
  induction ops generalizing w with
  | nil => simp [writtenAfter]
  | cons inst rest ih =>
    simp only [writtenAfter, ih, List.map_cons, List.mem_cons]
    exact ⟨fun h => by rcases h with h1 | rfl | h2; { exact Or.inl (Or.inr h1) }; { exact Or.inl (Or.inl rfl) }; { exact Or.inr h2 },
           fun h => by rcases h with (rfl | h1) | h2; { exact Or.inr (Or.inl rfl) }; { exact Or.inl h1 }; { exact Or.inr (Or.inr h2) }⟩

theorem runOps_append (seg1 seg2 : List Inst) :
    ∀ {mem finalMem : Mem} {cost finalCost : Nat},
      runOps mem cost (seg1 ++ seg2) = some (finalMem, finalCost) →
      ∃ mem_mid cost_mid,
        runOps mem cost seg1 = some (mem_mid, cost_mid) ∧
        runOps mem_mid cost_mid seg2 = some (finalMem, finalCost) := by
  induction seg1 with
  | nil =>
    intro mem finalMem cost finalCost hrun
    exact ⟨mem, cost, rfl, hrun⟩
  | cons inst rest ih =>
    intro mem finalMem cost finalCost hrun
    simp only [List.cons_append, runOps] at hrun ⊢
    cases hs : stepInst mem cost inst with
    | none => rw [hs] at hrun; cases hrun
    | some mc =>
      rcases mc with ⟨mem', cost'⟩
      rw [hs] at hrun
      exact ih hrun

theorem runOps_preserves_validDeg (ops : List Inst) :
    ∀ {mem finalMem : Mem} {cost finalCost : Nat},
      runOps mem cost ops = some (finalMem, finalCost) →
      (∀ a v, memGet mem a = some v → ValidDeg v) →
      (∀ a v, memGet finalMem a = some v → ValidDeg v) := by
  induction ops with
  | nil =>
    intro mem finalMem _ _ hrun hvd
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hrun
    rw [← hrun.1]; exact hvd
  | cons inst rest ih =>
    intro mem finalMem cost finalCost hrun hvd
    unfold runOps at hrun
    cases hs : stepInst mem cost inst with
    | none => rw [hs] at hrun; cases hrun
    | some mc =>
      rcases mc with ⟨mem', cost'⟩
      rw [hs] at hrun
      exact ih hrun (stepInst_preserves_validDeg hvd hs)

theorem traceCount_append (P : Poly → Prop) (S : Nat) (seg1 seg2 : List Inst) :
    ∀ {mem mem_mid finalMem : Mem} {cost cost_mid finalCost : Nat},
      runOps mem cost seg1 = some (mem_mid, cost_mid) →
      runOps mem_mid cost_mid seg2 = some (finalMem, finalCost) →
      traceCount P S mem (seg1 ++ seg2) = traceCount P S mem seg1 + traceCount P S mem_mid seg2 := by
  induction seg1 with
  | nil =>
    intro mem mem_mid _ _ _ _ h1 _
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, _⟩; simp [traceCount]
  | cons inst rest ih =>
    intro mem mem_mid finalMem cost cost_mid finalCost h1 h2
    unfold runOps at h1
    cases hs : stepInst mem cost inst with
    | none => rw [hs] at h1; cases h1
    | some mc =>
      rcases mc with ⟨mem', cost'⟩
      rw [hs] at h1
      obtain ⟨c0, hs0⟩ := stepInst_zero_of_some hs
      simp only [List.cons_append, traceCount, hs0, ih h1 h2, Nat.add_assoc]

theorem traceUnwHits_append (seg1 seg2 : List Inst) (addr : Nat) :
    ∀ {mem mem_mid finalMem : Mem} {cost cost_mid finalCost : Nat} (w : List Nat),
      runOps mem cost seg1 = some (mem_mid, cost_mid) →
      runOps mem_mid cost_mid seg2 = some (finalMem, finalCost) →
      traceUnwNonMulHits addr mem w (seg1 ++ seg2) =
        traceUnwNonMulHits addr mem w seg1 + traceUnwNonMulHits addr mem_mid (writtenAfter w seg1) seg2 ∧
      traceUnwMulHits addr mem w (seg1 ++ seg2) =
        traceUnwMulHits addr mem w seg1 + traceUnwMulHits addr mem_mid (writtenAfter w seg1) seg2 := by
  induction seg1 with
  | nil =>
    intro mem mem_mid _ _ _ _ w h1 _
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, _⟩
    simp [traceUnwNonMulHits, traceUnwMulHits, writtenAfter]
  | cons inst rest ih =>
    intro mem mem_mid finalMem cost cost_mid finalCost w h1 h2
    unfold runOps at h1
    cases hs : stepInst mem cost inst with
    | none => rw [hs] at h1; cases h1
    | some mc =>
      rcases mc with ⟨mem', cost'⟩
      rw [hs] at h1
      obtain ⟨c0, hs0⟩ := stepInst_zero_of_some hs
      obtain ⟨ih1, ih2⟩ := ih (instDst inst :: w) h1 h2
      simp only [List.cons_append, traceUnwNonMulHits, traceUnwMulHits, writtenAfter, hs0]
      exact ⟨by omega, by omega⟩

theorem step_wr_add_unw_le_readPredCount (S : Nat) (written : List Nat) (mem : Mem) (srcs : List Nat)
    {addrs : List Nat} (hnd : NoDup addrs) (hgt : ∀ a ∈ addrs, a > S)
    (hunw_qz : ∀ a ∈ addrs, a ∉ written → ∃ v, memGet mem a = some v ∧ isQZero v) :
    wrPredCount S written mem srcs + sumList (fun a => unwAddrHits a written srcs) addrs ≤
      readPredCount isQZero S mem srcs := by
  induction srcs with
  | nil => simp [wrPredCount, unwAddrHits, readPredCount, sumList_const]
  | cons s tl ih =>
    have hsplit : sumList (fun a => unwAddrHits a written (s :: tl)) addrs =
        sumList (fun a => b2n (decide (s = a ∧ a ∉ written))) addrs +
        sumList (fun a => unwAddrHits a written tl) addrs := by
      simpa [unwAddrHits] using sumList_add
        (fun a => b2n (decide (s = a ∧ a ∉ written))) (fun a => unwAddrHits a written tl) addrs
    rw [hsplit]
    have hrc_cons : readPredCount isQZero S mem (s :: tl) =
        readPredCount isQZero S mem [s] + readPredCount isQZero S mem tl := by
      simp [readPredCount]
    have hwc_cons : wrPredCount S written mem (s :: tl) =
        wrPredCount S written mem [s] + wrPredCount S written mem tl := by
      simp [wrPredCount]
    have hhead : wrPredCount S written mem [s] +
        sumList (fun a => b2n (decide (s = a ∧ a ∉ written))) addrs ≤
        readPredCount isQZero S mem [s] := by
      unfold wrPredCount readPredCount
      simp only [sumList_cons, sumList_nil, Nat.add_zero]
      by_cases hsw : s ∈ written
      · have hunw0 : sumList (fun a => b2n (decide (s = a ∧ a ∉ written))) addrs = 0 := by
          clear ih hsplit hrc_cons hwc_cons
          induction addrs with
          | nil => rfl
          | cons a atl iha =>
            have hneg : ¬ (s = a ∧ a ∉ written) := fun ⟨he, hn⟩ => hn (he ▸ hsw)
            simp only [sumList_cons, b2n_decide_neg hneg]
            have := iha hnd.2 (fun x hx => hgt x (List.Mem.tail _ hx))
              (fun x hx => hunw_qz x (List.Mem.tail _ hx))
            omega
        rw [hunw0]
        cases memGet mem s with
        | none => simp
        | some v =>
          dsimp only []
          by_cases hcond : s > S ∧ isQZero v
          · rw [b2n_decide_pos ⟨hcond.1, hsw, hcond.2⟩, b2n_decide_pos hcond]; omega
          · rw [b2n_decide_neg (fun h => hcond ⟨h.1, h.2.2⟩), b2n_decide_neg hcond]; omega
      · have hwr0 : (match memGet mem s with | some v => b2n (decide (s > S ∧ s ∈ written ∧ isQZero v)) | none => 0) = 0 := by
          cases memGet mem s with
          | none => rfl
          | some v => exact b2n_decide_neg (fun h => hsw h.2.1)
        rw [hwr0, Nat.zero_add]
        have hnot_zero : ∀ ys : List Nat, s ∉ ys →
            sumList (fun a => b2n (decide (s = a ∧ a ∉ written))) ys = 0 := by
          intro ys hnot
          induction ys with
          | nil => rfl
          | cons y ytl ihy =>
            have hne : s ≠ y := fun he => hnot (he ▸ List.Mem.head _)
            rw [sumList_cons, b2n_decide_neg (fun h : s = y ∧ y ∉ written => hne h.1),
                ihy (fun hm => hnot (List.Mem.tail _ hm))]
        by_cases hsin : s ∈ addrs
        · obtain ⟨vx, hvx, hqzx⟩ := hunw_qz s hsin hsw
          have hsgt : s > S := hgt s hsin
          have hcond : s > S ∧ isQZero vx := ⟨hsgt, hqzx⟩
          rw [hvx]; dsimp only []
          rw [b2n_decide_pos hcond]
          clear ih hsplit hrc_cons hwc_cons hunw_qz hgt hsin
          induction addrs with
          | nil => simp
          | cons x xtl ihx =>
            rcases hnd with ⟨hxnot, hnd_xtl⟩
            simp only [sumList_cons]
            by_cases hsx : s = x
            · subst hsx
              rw [hnot_zero xtl hxnot, Nat.add_zero]
              cases decide (s = s ∧ s ∉ written) <;> simp [b2n]
            · rw [b2n_decide_neg (fun h : s = x ∧ x ∉ written => hsx h.1), Nat.zero_add]
              exact ihx hnd_xtl
        · rw [hnot_zero addrs hsin]
          exact Nat.zero_le _
    rw [hwc_cons, hrc_cons]
    omega

theorem wr_add_unw_le_traceQZero (S : Nat) (ops : List Inst) {addrs : List Nat}
    (hnd : NoDup addrs) (hgt : ∀ a ∈ addrs, a > S) :
    ∀ (mem : Mem) (written : List Nat),
      (∀ a ∈ addrs, a ∉ written → ∃ v, memGet mem a = some v ∧ isQZero v) →
      traceWrNonMulQZero S mem written ops + sumList (fun a => traceUnwNonMulHits a mem written ops) addrs ≤
        traceNonMulQZero S mem ops ∧
      traceWrMulQZero S mem written ops + sumList (fun a => traceUnwMulHits a mem written ops) addrs ≤
        traceMulQZero S mem ops := by
  induction ops with
  | nil =>
    intro _ _ _
    simp [traceWrNonMulQZero, traceWrMulQZero, traceUnwNonMulHits, traceUnwMulHits,
          traceNonMulQZero, traceMulQZero, sumList_const]
  | cons inst rest ih =>
    intro mem written hunw
    have hstep := step_wr_add_unw_le_readPredCount S written mem (instSrcs inst) hnd hgt hunw
    simp only [traceWrNonMulQZero, traceWrMulQZero, traceUnwNonMulHits, traceUnwMulHits,
               traceNonMulQZero, traceMulQZero]
    cases hs0 : stepInst mem 0 inst with
    | none =>
      cases isMulInst inst <;> simp [sumList_const] at * <;> omega
    | some mc =>
      rcases mc with ⟨mem', _⟩
      have hunw' : ∀ a ∈ addrs, a ∉ instDst inst :: written → ∃ v, memGet mem' a = some v ∧ isQZero v := by
        intro a ha hanw
        have had : a ≠ instDst inst := fun he => hanw (by simp [he])
        have haw : a ∉ written := fun hw => hanw (List.Mem.tail _ hw)
        rw [stepInst_other_eq hs0 had]
        exact hunw a ha haw
      obtain ⟨ih_nm, ih_m⟩ := ih mem' (instDst inst :: written) hunw'
      dsimp only []
      rw [sumList_add, sumList_add]
      cases isMulInst inst <;> simp [sumList_const] at * <;> omega

def invUnwU (u : Fin 32) (a_u : Nat) (written : List Nat) (mem : Mem) : Prop :=
  ∀ b v, memGet mem b = some v → lOfPoly v u = true → b = a_u ∧ a_u ∉ written ∧ isQZero v

theorem invUnwU_step_preserved {u : Fin 32} {a_u : Nat} {written : List Nat}
    {mem mem' : Mem} {cost cost' : Nat} {inst : Inst}
    (hs : stepInst mem cost inst = some (mem', cost'))
    (hvd : ∀ a v, memGet mem a = some v → ValidDeg v)
    (hinv : invUnwU u a_u written mem)
    (hno_hit : (if isMulInst inst then 0 else unwAddrHits a_u written (instSrcs inst)) = 0) :
    invUnwU u a_u (instDst inst :: written) mem' := by
  intro b v' hm' hlu'
  by_cases hbd : b = instDst inst
  · subst hbd
    cases inst with
    | copy d s =>
      obtain ⟨vs, hm, rfl⟩ := stepInst_copy_inv hs
      simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hm'; subst hm'
      obtain ⟨hs_eq, hanw, _⟩ := hinv s vs hm hlu'
      have hhit : unwAddrHits a_u written [s] ≥ 1 := by
        dsimp [unwAddrHits]; rw [b2n_decide_pos ⟨hs_eq, hanw⟩]; omega
      change unwAddrHits a_u written [s] = 0 at hno_hit; omega
    | add d s1 s2 =>
      obtain ⟨v1, v2, hm1, hm2, rfl⟩ := stepInst_add_inv hs
      simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hm'; subst hm'
      rw [lOfPoly_polyAdd] at hlu'; dsimp [vAdd] at hlu'
      have hhit : unwAddrHits a_u written [s1, s2] ≥ 1 := by
        dsimp [unwAddrHits]
        by_cases hl1 : lOfPoly v1 u = true
        · obtain ⟨hs1, hanw, _⟩ := hinv s1 v1 hm1 hl1
          rw [b2n_decide_pos ⟨hs1, hanw⟩]; omega
        · have hl1f : lOfPoly v1 u = false := by cases hb : lOfPoly v1 u; { rfl }; { exact False.elim (hl1 hb) }
          rw [hl1f, false_bxor] at hlu'
          obtain ⟨hs2, hanw, _⟩ := hinv s2 v2 hm2 hlu'
          rw [b2n_decide_pos (P := s2 = a_u ∧ a_u ∉ written) ⟨hs2, hanw⟩]; omega
      change unwAddrHits a_u written [s1, s2] = 0 at hno_hit; omega
    | sub d s1 s2 =>
      obtain ⟨v1, v2, hm1, hm2, rfl⟩ := stepInst_sub_inv hs
      simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hm'; subst hm'
      rw [lOfPoly_polySub] at hlu'; dsimp [vAdd] at hlu'
      have hhit : unwAddrHits a_u written [s1, s2] ≥ 1 := by
        dsimp [unwAddrHits]
        by_cases hl1 : lOfPoly v1 u = true
        · obtain ⟨hs1, hanw, _⟩ := hinv s1 v1 hm1 hl1
          rw [b2n_decide_pos ⟨hs1, hanw⟩]; omega
        · have hl1f : lOfPoly v1 u = false := by cases hb : lOfPoly v1 u; { rfl }; { exact False.elim (hl1 hb) }
          rw [hl1f, false_bxor] at hlu'
          obtain ⟨hs2, hanw, _⟩ := hinv s2 v2 hm2 hlu'
          rw [b2n_decide_pos (P := s2 = a_u ∧ a_u ∉ written) ⟨hs2, hanw⟩]; omega
      change unwAddrHits a_u written [s1, s2] = 0 at hno_hit; omega
    | mul d s1 s2 =>
      obtain ⟨v1, v2, prod, hm1, hm2, hpm, rfl⟩ := stepInst_mul_inv hs
      simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hm'; subst hm'
      rw [(polyMulChecked_props (hvd s1 v1 hm1) (hvd s2 v2 hm2) hpm).2.1] at hlu'
      cases hlu'
  · rw [stepInst_other_eq hs hbd] at hm'
    obtain ⟨ rfl, hanw, hqz ⟩ := hinv b v' hm' hlu'
    refine ⟨rfl, ?_, hqz⟩
    intro hm_cons
    cases hm_cons with
    | head => exact hbd rfl
    | tail _ hw => exact hanw hw

theorem unwMulHits_ge_filtered_wedges (u : Fin 32) (a_u : Nat) (ops : List Inst) :
    ∀ (mem finalMem : Mem) (cost finalCost : Nat) (written outLive : List Nat),
      runOps mem cost ops = some (finalMem, finalCost) →
      (∀ a v, memGet mem a = some v → ValidDeg v) →
      invUnwU u a_u written mem →
      traceUnwNonMulHits a_u mem written ops = 0 →
      traceUnwMulHits a_u mem written ops ≥ ((collectEssMulWedges mem ops outLive).filter (hasU u)).length := by
  induction ops with
  | nil => intro _ _ _ _ _ _ _ _ _ _; simp [traceUnwMulHits, collectEssMulWedges]
  | cons inst rest ih =>
    intro mem finalMem cost finalCost written outLive hrun hvd hinv hnm0
    unfold runOps at hrun
    cases hs : stepInst mem cost inst with
    | none => rw [hs] at hrun; cases hrun
    | some mc =>
      rcases mc with ⟨mem', cost'⟩
      rw [hs] at hrun
      obtain ⟨c0, hs0⟩ := stepInst_zero_of_some hs
      have hvd' := stepInst_preserves_validDeg hvd hs
      simp only [traceUnwNonMulHits, hs0] at hnm0
      have hstep0 : (if isMulInst inst then 0 else unwAddrHits a_u written (instSrcs inst)) = 0 := by omega
      have hrest0 : traceUnwNonMulHits a_u mem' (instDst inst :: written) rest = 0 := by omega
      have hinv' := invUnwU_step_preserved hs hvd hinv hstep0
      have ihr := ih mem' finalMem cost' finalCost (instDst inst :: written) outLive hrun hvd' hinv' hrest0
      simp only [traceUnwMulHits, collectEssMulWedges, hs0]
      cases inst with
      | copy _ _ | add _ _ _ | sub _ _ _ => simp [isMulInst]; exact ihr
      | mul d s1 s2 =>
        obtain ⟨v1, v2, prod, hm1, hm2, _, rfl⟩ := stepInst_mul_inv hs
        simp only [isMulInst, ite_true, hm1, hm2, memGet_memSet_eq]
        by_cases hcond : (decide (d ∈ qLiveBefore rest outLive ∧ qOfPoly prod ≠ qZero) = true)
        · rw [if_pos hcond]
          cases hh : hasU u (lOfPoly v1, lOfPoly v2)
          · rw [filter_cons_neg _ _ _ hh]; omega
          · rw [filter_cons_pos _ _ _ hh, List.length_cons]
            dsimp [hasU] at hh
            have hhit1 : unwAddrHits a_u written [s1, s2] ≥ 1 := by
              dsimp [unwAddrHits]
              by_cases hl1 : lOfPoly v1 u = true
              · obtain ⟨hs1, hanw, _⟩ := hinv s1 v1 hm1 hl1
                rw [b2n_decide_pos ⟨hs1, hanw⟩]; omega
              · have hl1f : lOfPoly v1 u = false := by cases hb : lOfPoly v1 u; { rfl }; { exact False.elim (hl1 hb) }
                rw [hl1f, Bool.false_or] at hh
                obtain ⟨hs2, hanw, _⟩ := hinv s2 v2 hm2 hh
                rw [b2n_decide_pos (P := s2 = a_u ∧ a_u ∉ written) ⟨hs2, hanw⟩]; omega
            dsimp only [instSrcs]; omega
        · rw [if_neg hcond]; omega

theorem unw_input_4read (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hlen_in : p.inputs.length = 32)
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (u : Fin 32) :
    let initMem := List.zip p.inputs (symbolicInputs 4)
    let a_u := nthDef 0 p.inputs u.val
    4 ≤ 4 * traceUnwNonMulHits a_u initMem [] p.ops + traceUnwMulHits a_u initMem [] p.ops := by
  let initMem := List.zip p.inputs (symbolicInputs 4)
  let a_u := nthDef 0 p.inputs u.val
  change 4 ≤ 4 * traceUnwNonMulHits a_u initMem [] p.ops + traceUnwMulHits a_u initMem [] p.ops
  by_cases hnm : traceUnwNonMulHits a_u initMem [] p.ops = 0
  · have hinv0 : invUnwU u a_u [] initMem := fun b v hm hlu => by
      obtain ⟨hb, hqz⟩ := invU_initMem p.inputs hlen_in u b v hm hlu
      exact ⟨hb, (fun h => by cases h), hqz⟩
    have hm_ge := unwMulHits_ge_filtered_wedges u a_u p.ops initMem finalMem 0 opsCost [] p.outputs hrun
      (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1) hinv0 hnm
    have hsp := essMulWedges_span_outputs p.ops initMem finalMem 0 opsCost p.outputs [] hrun
      (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1)
      (fun a _ v hm => by rw [(initMem_validDeg_and_qZero p.inputs a v hm).2]; exact inSpan_zero quadXorMod [])
    simp only [List.nil_append] at hsp
    obtain ⟨hlen_out, _, hnth_out⟩ := collectOutputs_props p.outputs hcol
    rw [expectedMatmulOutputs4_len] at hlen_out
    have hw4 := wedges_filter_hasU_ge_4 u (collectEssMulWedges initMem p.ops p.outputs) (fun i j => by
      let idx := 4 * i.val + j.val
      have hidx : idx < p.outputs.length := by rw [hlen_out]; omega
      rw [← qOfPoly_expected i j]
      exact hsp (nthDef 0 p.outputs idx) (nthDef_mem 0 p.outputs idx hidx) _ (hnth_out idx hidx))
    omega
  · omega

theorem memGet_zip_some_imp_mem_keys {ks : List Nat} {vs : List Poly} {a : Nat} {v : Poly}
    (hm : memGet (List.zip ks vs) a = some v) : a ∈ ks := by
  unfold memGet at hm
  induction ks generalizing vs with
  | nil => simp at hm
  | cons k ks ih =>
    cases vs with
    | nil => simp at hm
    | cons w vs =>
      simp only [List.zip_cons_cons] at hm
      by_cases hka : ((k, w).1 == a) = true
      · have heq : k = a := eq_of_beq hka
        subst heq; exact List.Mem.head _
      · have hkf : ((k, w).1 == a) = false := by cases hb : ((k, w).1 == a); { rfl }; { exact False.elim (hka hb) }
        have hfind : ((k, w) :: List.zip ks vs).find? (fun kv => kv.1 == a) =
            (List.zip ks vs).find? (fun kv => kv.1 == a) := by simp [List.find?, hkf]
        rw [hfind] at hm
        exact List.Mem.tail _ (ih hm)

theorem memGet_zip_of_mem_keys {ks : List Nat} {vs : List Poly} {a : Nat}
    (hlen : ks.length = vs.length) (ha : a ∈ ks) :
    ∃ v, memGet (List.zip ks vs) a = some v := by
  induction ks generalizing vs with
  | nil => cases ha
  | cons k ks ih =>
    cases vs with
    | nil => simp at hlen
    | cons w vs =>
      simp only [List.length_cons] at hlen
      unfold memGet; simp only [List.zip_cons_cons]
      by_cases hka : k = a
      · subst hka
        have ht : ((k, w).1 == k) = true := beq_true_of_eq' rfl
        have hfind : ((k, w) :: List.zip ks vs).find? (fun kv => kv.1 == k) = some (k, w) := by
          simp [List.find?, ht]
        rw [hfind]; exact ⟨w, rfl⟩
      · cases ha with
        | head => exact False.elim (hka rfl)
        | tail _ htl =>
          have hf : ((k, w).1 == a) = false := beq_false_of_ne' hka
          have hfind : ((k, w) :: List.zip ks vs).find? (fun kv => kv.1 == a) =
              (List.zip ks vs).find? (fun kv => kv.1 == a) := by simp [List.find?, hf]
          rw [hfind]
          exact ih (by omega) htl

theorem unwAddrHits_pos_of_mem {s : Nat} {written srcs : List Nat}
    (hsmem : s ∈ srcs) (hnw : s ∉ written) :
    unwAddrHits s written srcs ≥ 1 := by
  induction srcs with
  | nil => cases hsmem
  | cons x tl ih =>
    unfold unwAddrHits at ih ⊢
    simp only [sumList_cons]
    rcases List.mem_cons.mp hsmem with rfl | hm
    · rw [b2n_decide_pos (⟨rfl, hnw⟩ : s = s ∧ s ∉ written)]; omega
    · have := ih hm; omega

theorem traceUnw_sum_pos_of_src {s : Nat} {mem mem' : Mem} {cost cost' : Nat}
    {written : List Nat} {inst : Inst} (rest : List Inst)
    (hs : stepInst mem cost inst = some (mem', cost'))
    (hsmem : s ∈ instSrcs inst) (hnw : s ∉ written) :
    traceUnwNonMulHits s mem written (inst :: rest) + traceUnwMulHits s mem written (inst :: rest) > 0 := by
  obtain ⟨c0, hs0⟩ := stepInst_zero_of_some hs
  have hpos := unwAddrHits_pos_of_mem hsmem hnw
  simp only [traceUnwNonMulHits, traceUnwMulHits, hs0]
  cases isMulInst inst <;> simp <;> omega

/-- Segment 1 Deduplicated Span Invariant:
    Starting from `initMem`, every cell at `mem_mid` satisfies `ImInSpan gs1 (qOfPoly v)` where
    `gs1.length ≤ S + sumList g1 inGtS` (with ZERO `QNZ_S(seg1)` overhead!). -/
theorem seg1_dedup_span (S : Nat) (inputs : List Nat) (seg1 : List Inst)
    {mem_mid : Mem} {cost_mid : Nat}
    (hrun1 : runOps (List.zip inputs (symbolicInputs 4)) 0 seg1 = some (mem_mid, cost_mid)) :
    let initMem := List.zip inputs (symbolicInputs 4)
    let inGtS := inputs.filter (fun a => decide (a > S))
    let g1 (a : Nat) : Nat :=
      b2n (decide (traceUnwNonMulHits a initMem [] seg1 + traceUnwMulHits a initMem [] seg1 > 0))
    ∃ gs1 : List LinVec,
      gs1.length ≤ S + sumList g1 inGtS ∧
      (∀ a v, memGet mem_mid a = some v → ImInSpan gs1 (qOfPoly v)) := by
  let initMem := List.zip inputs (symbolicInputs 4)
  let inGtS := inputs.filter (fun a => decide (a > S))
  let g1Pred (a : Nat) : Bool :=
    decide (traceUnwNonMulHits a initMem [] seg1 + traceUnwMulHits a initMem [] seg1 > 0)
  let g1List := inGtS.filter g1Pred
  let gs1 : List LinVec :=
    scratchInitVecs S initMem ++ myFilterMap (fun a => (memGet initMem a).map lOfPoly) g1List
  have hg1_len : g1List.length = sumList (fun a => b2n (g1Pred a)) inGtS := by
    dsimp [g1List]
    induction inGtS with
    | nil => rfl
    | cons x tl ih =>
      cases hx : g1Pred x
      · rw [filter_cons_neg _ x tl hx, sumList_cons, hx, b2n_false, Nat.zero_add, ih]
      · rw [filter_cons_pos _ x tl hx, List.length_cons, sumList_cons, hx, b2n_true, ih]; omega
  have hgs1_len : gs1.length ≤ S + sumList (fun a => b2n (g1Pred a)) inGtS := by
    dsimp [gs1]; rw [List.length_append]
    have h1 := scratchInitVecs_len_le S initMem
    have h2 := myFilterMap_len_le (fun a => (memGet initMem a).map lOfPoly) g1List
    omega
  refine ⟨gs1, hgs1_len, ?_⟩
  suffices ∀ (ops : List Inst) (mem : Mem) (cost : Nat) (written : List Nat),
      runOps mem cost ops = some (mem_mid, cost_mid) →
      (∀ a v, memGet mem a = some v → ValidDeg v) →
      (∀ a, a ∉ written → memGet mem a = memGet initMem a) →
      (∀ s, s ∉ written →
        traceUnwNonMulHits s mem written ops + traceUnwMulHits s mem written ops > 0 →
        traceUnwNonMulHits s initMem [] seg1 + traceUnwMulHits s initMem [] seg1 > 0) →
      (∀ a v, memGet mem a = some v → a ≥ 1 → (a ≤ S ∨ a ∈ written) → InSpan linXorMod gs1 (lOfPoly v)) →
      (∀ a v, memGet mem a = some v → ImInSpan gs1 (qOfPoly v)) →
      ∀ a v, memGet mem_mid a = some v → ImInSpan gs1 (qOfPoly v) by
    apply this seg1 initMem 0 [] hrun1
    · exact fun a v hm => (initMem_validDeg_and_qZero inputs a v hm).1
    · exact fun _ _ => rfl
    · exact fun _ _ h => h
    · intro a v hm ha1 hsw
      rcases hsw with hle | hw
      · exact inSpan_mem linXorMod gs1 (List.mem_append_left _ (mem_scratchInitVecs S initMem ha1 hle hm))
      · cases hw
    · intro a v hm r
      rw [(initMem_validDeg_and_qZero inputs a v hm).2]
      exact inSpan_zero linXorMod gs1
  intro ops
  induction ops with
  | nil =>
    intro mem _ _ hrun _ _ _ _ hq
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hrun
    rw [← hrun.1]; exact hq
  | cons inst rest ih =>
    intro mem cost written hrun hvd hunw_eq hunw_lift hlin hq
    unfold runOps at hrun
    cases hs : stepInst mem cost inst with
    | none => rw [hs] at hrun; cases hrun
    | some mc =>
      rcases mc with ⟨mem', cost'⟩
      rw [hs] at hrun
      obtain ⟨c0, hs0⟩ := stepInst_zero_of_some hs
      obtain ⟨_, hsrcs⟩ := stepInst_srcs_pos hs
      have hvd' := stepInst_preserves_validDeg hvd hs
      have hsrc_in : ∀ s ∈ instSrcs inst, ∀ vs, memGet mem s = some vs → InSpan linXorMod gs1 (lOfPoly vs) := by
        intro s hsmem vs hvs
        have hs1 := (hsrcs s hsmem).1
        by_cases hsw : s ≤ S ∨ s ∈ written
        · exact hlin s vs hvs hs1 hsw
        · have hsgt : s > S := by by_cases hle : s ≤ S; { exact False.elim (hsw (Or.inl hle)) }; omega
          have hsnw : s ∉ written := fun hw => hsw (Or.inr hw)
          have hvs_init : memGet initMem s = some vs := by rw [← hunw_eq s hsnw]; exact hvs
          have hsin : s ∈ inputs := memGet_zip_some_imp_mem_keys hvs_init
          have hsinGt : s ∈ inGtS := mem_filter_of _ hsin (decide_eq_true hsgt)
          have hpos_here := traceUnw_sum_pos_of_src rest hs hsmem hsnw
          have hpos_seg1 := hunw_lift s hsnw hpos_here
          have hsg1 : s ∈ g1List := mem_filter_of _ hsinGt (decide_eq_true hpos_seg1)
          apply inSpan_mem linXorMod gs1
          apply List.mem_append_right
          exact mem_myFilterMap_of _ hsg1 (by simp [hvs_init])
      have hdst : ∀ vd, memGet mem' (instDst inst) = some vd →
          InSpan linXorMod gs1 (lOfPoly vd) ∧ ImInSpan gs1 (qOfPoly vd) := by
        cases inst with
        | copy dst src =>
          obtain ⟨vs, hm, rfl⟩ := stepInst_copy_inv hs
          intro vd hget; simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hget; subst hget
          exact ⟨hsrc_in src (by simp [instSrcs]) vs hm, hq src vs hm⟩
        | add dst s1 s2 =>
          obtain ⟨v1, v2, hm1, hm2, rfl⟩ := stepInst_add_inv hs
          intro vd hget; simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hget; subst hget
          refine ⟨by rw [lOfPoly_polyAdd]; exact inSpan_add linXorMod gs1
                       (hsrc_in s1 (by simp [instSrcs]) v1 hm1) (hsrc_in s2 (by simp [instSrcs]) v2 hm2),
                  fun r => by rw [qOfPoly_polyAdd]; exact inSpan_add linXorMod gs1 (hq s1 v1 hm1 r) (hq s2 v2 hm2 r)⟩
        | sub dst s1 s2 =>
          obtain ⟨v1, v2, hm1, hm2, rfl⟩ := stepInst_sub_inv hs
          intro vd hget; simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hget; subst hget
          refine ⟨by rw [lOfPoly_polySub]; exact inSpan_add linXorMod gs1
                       (hsrc_in s1 (by simp [instSrcs]) v1 hm1) (hsrc_in s2 (by simp [instSrcs]) v2 hm2),
                  fun r => by rw [qOfPoly_polySub]; exact inSpan_add linXorMod gs1 (hq s1 v1 hm1 r) (hq s2 v2 hm2 r)⟩
        | mul dst s1 s2 =>
          obtain ⟨v1, v2, prod, hm1, hm2, hpm, rfl⟩ := stepInst_mul_inv hs
          obtain ⟨_, hlz, hqw, _⟩ := polyMulChecked_props (hvd s1 v1 hm1) (hvd s2 v2 hm2) hpm
          intro vd hget; simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hget; subst hget
          refine ⟨by rw [hlz]; exact inSpan_zero linXorMod gs1, fun r => ?_⟩
          rw [hqw, iota_wedge]
          exact inSpan_add linXorMod gs1
            (inSpan_vScale gs1 _ (hsrc_in s2 (by simp [instSrcs]) v2 hm2))
            (inSpan_vScale gs1 _ (hsrc_in s1 (by simp [instSrcs]) v1 hm1))
      apply ih mem' cost' (instDst inst :: written) hrun hvd'
      · intro a hanw
        have had : a ≠ instDst inst := fun he => hanw (by simp [he])
        rw [stepInst_other_eq hs had]
        exact hunw_eq a (fun hw => hanw (List.Mem.tail _ hw))
      · intro s hsnw hpos_tl
        have hsnw0 : s ∉ written := fun hw => hsnw (List.Mem.tail _ hw)
        apply hunw_lift s hsnw0
        simp only [traceUnwNonMulHits, traceUnwMulHits, hs0]
        omega
      · intro a v hm' ha1 hsw
        by_cases had : a = instDst inst
        · subst had; exact (hdst v hm').1
        · rw [stepInst_other_eq hs had] at hm'
          have hsw0 : a ≤ S ∨ a ∈ written := by
            rcases hsw with hle | hw
            · exact Or.inl hle
            · cases hw with | head => exact False.elim (had rfl) | tail _ h => exact Or.inr h
          exact hlin a v hm' ha1 hsw0
      · intro a v hm'
        by_cases had : a = instDst inst
        · subst had; exact (hdst v hm').2
        · rw [stepInst_other_eq hs had] at hm'; exact hq a v hm'

/-! ### Segment 2 Hybrid `(q, l)` Decomposition & Rank-Nullity Echelon Projection -/

def scratchInitHyb (S : Nat) (mem : Mem) : List (QuadForm × LinVec) :=
  myFilterMap (fun a => (memGet mem a).map (fun v => (qOfPoly v, lOfPoly v))) ((List.range S).map (· + 1))

theorem scratchInitHyb_len_le (S : Nat) (mem : Mem) :
    (scratchInitHyb S mem).length ≤ S := by
  unfold scratchInitHyb
  have h := myFilterMap_len_le (fun a => (memGet mem a).map (fun v => (qOfPoly v, lOfPoly v))) ((List.range S).map (· + 1))
  simp at h; exact h

theorem mem_scratchInitHyb (S : Nat) (mem : Mem) {a : Nat} {v : Poly}
    (ha1 : a ≥ 1) (haS : a ≤ S) (hm : memGet mem a = some v) :
    (qOfPoly v, lOfPoly v) ∈ scratchInitHyb S mem := by
  unfold scratchInitHyb
  apply mem_myFilterMap_of _ (x := a)
  · rw [List.mem_map]; exact ⟨a - 1, by rw [List.mem_range]; omega, by omega⟩
  · simp [hm]

noncomputable def stepHybReads (S : Nat) (written2 : List Nat) (mem : Mem) (srcs : List Nat) :
    List (QuadForm × LinVec) :=
  myFilterMap (fun s =>
    match memGet mem s with
    | some v => if decide (s > S ∧ s ∉ written2 ∧ isQNonZero v) then some (qOfPoly v, lOfPoly v) else none
    | none => none) srcs

noncomputable def collectSeg2Hyb (S : Nat) : Mem → List Nat → List Inst → List (QuadForm × LinVec)
  | _, _, [] => []
  | mem, written2, inst :: rest =>
    stepHybReads S written2 mem (instSrcs inst) ++
    match stepInst mem 0 inst with
    | some (mem', _) => collectSeg2Hyb S mem' (instDst inst :: written2) rest
    | none => []

theorem collectSeg2Hyb_len_le (S : Nat) (ops : List Inst) :
    ∀ (mem : Mem) (written2 : List Nat),
      (collectSeg2Hyb S mem written2 ops).length ≤ traceCount isQNonZero S mem ops := by
  induction ops with
  | nil => intro _ _; simp [collectSeg2Hyb, traceCount]
  | cons inst rest ih =>
    intro mem written2
    have hstep : (stepHybReads S written2 mem (instSrcs inst)).length ≤
        readPredCount isQNonZero S mem (instSrcs inst) := by
      suffices ∀ xs : List Nat, (stepHybReads S written2 mem xs).length ≤ readPredCount isQNonZero S mem xs from
        this (instSrcs inst)
      intro xs
      induction xs with
      | nil => exact Nat.le_refl 0
      | cons s tl iht =>
        unfold stepHybReads readPredCount at iht ⊢
        simp only [myFilterMap, sumList_cons]
        cases memGet mem s with
        | none => simpa using iht
        | some v =>
          dsimp only []
          by_cases hc : s > S ∧ s ∉ written2 ∧ isQNonZero v
          · rw [if_pos (decide_eq_true hc), b2n_decide_pos ⟨hc.1, hc.2.2⟩]
            simp only [List.length_cons]; omega
          · have hneg : ¬ (decide (s > S ∧ s ∉ written2 ∧ isQNonZero v) = true) := by
              rw [decide_eq_false hc]; simp
            rw [if_neg hneg]; dsimp only []; omega
    simp only [collectSeg2Hyb, traceCount, List.length_append]
    cases stepInst mem 0 inst with
    | none => dsimp only []; omega
    | some mc => rcases mc with ⟨mem', _⟩; have ihr := ih mem' (instDst inst :: written2); dsimp only []; omega

noncomputable def stepWrQZReads (S : Nat) (writtenTot written2 : List Nat) (mem : Mem) (srcs : List Nat) :
    List LinVec :=
  myFilterMap (fun s =>
    match memGet mem s with
    | some v => if decide (s > S ∧ s ∈ writtenTot ∧ s ∉ written2 ∧ isQZero v) then some (lOfPoly v) else none
    | none => none) srcs

noncomputable def collectSeg2WrQZ (S : Nat) : Mem → List Nat → List Nat → List Inst → List LinVec
  | _, _, _, [] => []
  | mem, wTot, w2, inst :: rest =>
    stepWrQZReads S wTot w2 mem (instSrcs inst) ++
    match stepInst mem 0 inst with
    | some (mem', _) => collectSeg2WrQZ S mem' (instDst inst :: wTot) (instDst inst :: w2) rest
    | none => []

theorem collectSeg2WrQZ_len_le (S : Nat) (ops : List Inst) :
    ∀ (mem : Mem) (wTot w2 : List Nat),
      (collectSeg2WrQZ S mem wTot w2 ops).length ≤
        traceWrNonMulQZero S mem wTot ops + traceWrMulQZero S mem wTot ops := by
  induction ops with
  | nil => intro _ _ _; simp [collectSeg2WrQZ, traceWrNonMulQZero, traceWrMulQZero]
  | cons inst rest ih =>
    intro mem wTot w2
    have hstep : (stepWrQZReads S wTot w2 mem (instSrcs inst)).length ≤
        wrPredCount S wTot mem (instSrcs inst) := by
      suffices ∀ xs : List Nat, (stepWrQZReads S wTot w2 mem xs).length ≤ wrPredCount S wTot mem xs from
        this (instSrcs inst)
      intro xs
      induction xs with
      | nil => exact Nat.le_refl 0
      | cons s tl iht =>
        unfold stepWrQZReads wrPredCount at iht ⊢
        simp only [myFilterMap, sumList_cons]
        cases memGet mem s with
        | none => simpa using iht
        | some v =>
          dsimp only []
          by_cases hc : s > S ∧ s ∈ wTot ∧ s ∉ w2 ∧ isQZero v
          · rw [if_pos (decide_eq_true hc), b2n_decide_pos ⟨hc.1, hc.2.1, hc.2.2.2⟩]
            simp only [List.length_cons]; omega
          · have hneg : ¬ (decide (s > S ∧ s ∈ wTot ∧ s ∉ w2 ∧ isQZero v) = true) := by
              rw [decide_eq_false hc]; simp
            rw [if_neg hneg]; dsimp only []; omega
    simp only [collectSeg2WrQZ, traceWrNonMulQZero, traceWrMulQZero, List.length_append]
    cases stepInst mem 0 inst with
    | none =>
      cases isMulInst inst <;> simp <;> omega
    | some mc =>
      rcases mc with ⟨mem', _⟩
      have ihr := ih mem' (instDst inst :: wTot) (instDst inst :: w2)
      cases isMulInst inst <;> simp <;> omega

def hybQuad : List (QuadForm × LinVec) → NatVec → QuadForm
  | [], _ => qZero
  | (q, _) :: tl, μ =>
    let rest := hybQuad tl (fun i => μ (i + 1))
    if μ 0 then qAdd q rest else rest

def hybLin : List (QuadForm × LinVec) → NatVec → LinVec
  | [], _ => vZero
  | (_, l) :: tl, μ =>
    let rest := hybLin tl (fun i => μ (i + 1))
    if μ 0 then vAdd l rest else rest

theorem hybQuad_zero (hyb : List (QuadForm × LinVec)) : hybQuad hyb nvZero = qZero := by
  induction hyb with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨q, l⟩
    have hz : (fun i => nvZero (i + 1)) = nvZero := rfl
    have h0 : nvZero 0 = false := rfl
    simp only [hybQuad, hz, h0, ih]; rfl

theorem hybLin_zero (hyb : List (QuadForm × LinVec)) : hybLin hyb nvZero = vZero := by
  induction hyb with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨q, l⟩
    have hz : (fun i => nvZero (i + 1)) = nvZero := rfl
    have h0 : nvZero 0 = false := rfl
    simp only [hybLin, hz, h0, ih]; rfl

theorem hybQuad_add (hyb : List (QuadForm × LinVec)) (x y : NatVec) :
    hybQuad hyb (nvAdd x y) = qAdd (hybQuad hyb x) (hybQuad hyb y) := by
  induction hyb generalizing x y with
  | nil => symm; exact zero_qAdd_lw qZero
  | cons hd tl ih =>
    rcases hd with ⟨q, l⟩
    simp only [hybQuad]
    have hshift : (fun i => nvAdd x y (i + 1)) = nvAdd (fun i => x (i + 1)) (fun i => y (i + 1)) := rfl
    rw [hshift, ih]
    dsimp only [nvAdd]
    by_cases hx0 : x 0 = true
    · by_cases hy0 : y 0 = true
      · simp [hx0, hy0, bxor]
        rw [qAdd_four_rearr, qAdd_self_lw, zero_qAdd_lw]
      · have hy0f : y 0 = false := by cases h : y 0; { rfl }; { exact False.elim (hy0 h) }
        simp [hx0, hy0f, bxor]
        funext a b; dsimp [qAdd]
        cases q a b <;> cases (hybQuad tl fun i => x (i + 1)) a b <;> cases (hybQuad tl fun i => y (i + 1)) a b <;> rfl
    · have hx0f : x 0 = false := by cases h : x 0; { rfl }; { exact False.elim (hx0 h) }
      by_cases hy0 : y 0 = true
      · simp [hx0f, hy0, bxor]
        funext a b; dsimp [qAdd]
        cases q a b <;> cases (hybQuad tl fun i => x (i + 1)) a b <;> cases (hybQuad tl fun i => y (i + 1)) a b <;> rfl
      · have hy0f : y 0 = false := by cases h : y 0; { rfl }; { exact False.elim (hy0 h) }
        simp [hx0f, hy0f, bxor]

theorem hybLin_add (hyb : List (QuadForm × LinVec)) (x y : NatVec) :
    hybLin hyb (nvAdd x y) = vAdd (hybLin hyb x) (hybLin hyb y) := by
  induction hyb generalizing x y with
  | nil => symm; exact zero_vAdd_lw vZero
  | cons hd tl ih =>
    rcases hd with ⟨q, l⟩
    simp only [hybLin]
    have hshift : (fun i => nvAdd x y (i + 1)) = nvAdd (fun i => x (i + 1)) (fun i => y (i + 1)) := rfl
    rw [hshift, ih]
    dsimp only [nvAdd]
    by_cases hx0 : x 0 = true
    · by_cases hy0 : y 0 = true
      · simp [hx0, hy0, bxor]
        rw [vAdd_four_rearr, vAdd_self_lw, zero_vAdd_lw]
      · have hy0f : y 0 = false := by cases h : y 0; { rfl }; { exact False.elim (hy0 h) }
        simp [hx0, hy0f, bxor]
        funext i; dsimp [vAdd]
        cases l i <;> cases (hybLin tl fun j => x (j + 1)) i <;> cases (hybLin tl fun j => y (j + 1)) i <;> rfl
    · have hx0f : x 0 = false := by cases h : x 0; { rfl }; { exact False.elim (hx0 h) }
      by_cases hy0 : y 0 = true
      · simp [hx0f, hy0, bxor]
        funext i; dsimp [vAdd]
        cases l i <;> cases (hybLin tl fun j => x (j + 1)) i <;> cases (hybLin tl fun j => y (j + 1)) i <;> rfl
      · have hy0f : y 0 = false := by cases h : y 0; { rfl }; { exact False.elim (hy0 h) }
        simp [hx0f, hy0f, bxor]

theorem hyb_unit (hyb : List (QuadForm × LinVec)) :
    ∀ k, k < hyb.length →
      hybQuad hyb (nvUnit k) = (nthDef (qZero, vZero) hyb k).1 ∧
      hybLin hyb (nvUnit k) = (nthDef (qZero, vZero) hyb k).2 := by
  induction hyb with
  | nil => intro k hk; simp at hk
  | cons hd tl ih =>
    rcases hd with ⟨q, l⟩
    intro k hk
    simp only [List.length_cons] at hk
    cases k with
    | zero =>
      have hshift0 : (fun i => nvUnit 0 (i + 1)) = nvZero := by
        funext i; unfold nvUnit nvZero; exact beq_false_of_ne' (by omega)
      simp only [hybQuad, hybLin, nthDef_zero, hshift0, hybQuad_zero, hybLin_zero]
      have h0 : nvUnit 0 0 = true := rfl
      rw [h0, if_pos rfl, if_pos rfl, qAdd_zero_lw, vAdd_zero_lw]
      exact ⟨rfl, rfl⟩
    | succ k' =>
      have hshift : (fun i => nvUnit (k' + 1) (i + 1)) = nvUnit k' := by
        funext i; unfold nvUnit; simp
      have h0 : nvUnit (k' + 1) 0 = false := rfl
      simp only [hybQuad, hybLin, nthDef_succ, hshift, h0]
      exact ih k' (by omega)

theorem hybLin_inSpan_map (hyb : List (QuadForm × LinVec)) (bs : List NatVec) {μ : NatVec}
    (hsp : InSpan nvXorMod bs μ) :
    InSpan linXorMod (bs.map (hybLin hyb)) (hybLin hyb μ) := by
  induction bs generalizing μ with
  | nil =>
    obtain ⟨m, _, rfl⟩ := hsp
    change InSpan linXorMod [] (hybLin hyb nvZero)
    rw [hybLin_zero]; exact inSpan_zero linXorMod []
  | cons b bs ih =>
    obtain ⟨m, hlt, rfl⟩ := hsp
    simp only [List.length_cons, pow2_succ] at hlt
    simp only [List.map_cons, comb]
    have hrest : InSpan linXorMod (hybLin hyb b :: bs.map (hybLin hyb))
        (hybLin hyb (comb nvXorMod bs (m / 2))) :=
      inSpan_mono linXorMod (bs.map (hybLin hyb))
        (fun g hg => inSpan_mem linXorMod _ (List.Mem.tail _ hg))
        (ih ⟨m / 2, by omega, rfl⟩)
    by_cases hm : (m % 2 == 1) = true
    · rw [if_pos hm]
      change InSpan linXorMod _ (hybLin hyb (nvAdd b _))
      rw [hybLin_add]
      exact inSpan_add linXorMod _ (inSpan_mem linXorMod _ (List.Mem.head _)) hrest
    · rw [if_neg hm]; exact hrest

def sumUnits {H : Nat} : List (Fin H) → NatVec → NatVec
  | [], _ => nvZero
  | i :: tl, v =>
    let rest := sumUnits tl v
    if v i.val then nvAdd (nvUnit i.val) rest else rest

theorem sumUnits_eval_false {H : Nat} (ls : List (Fin H)) (v : NatVec) {j : Nat}
    (hnot : ∀ i ∈ ls, i.val ≠ j) : sumUnits ls v j = false := by
  induction ls with
  | nil => rfl
  | cons i tl ih =>
    simp only [sumUnits]
    have hi : nvUnit i.val j = false := beq_false_of_ne' (Ne.symm (hnot i (List.Mem.head _)))
    have hr := ih (fun x hx => hnot x (List.Mem.tail _ hx))
    cases v i.val
    · simp; exact hr
    · simp [nvAdd, hi, hr, false_bxor]

theorem eq_sumUnits_of_supp {H : Nat} {ls : List (Fin H)} (hnd : NoDup ls)
    {v : NatVec} (hsupp : SuppLt H v)
    (hcover : ∀ j, (hj : j < H) → v j = true → (⟨j, hj⟩ : Fin H) ∈ ls) :
    v = sumUnits ls v := by
  funext j
  by_cases hj : j < H
  · by_cases hv : v j = true
    · rw [hv]
      have hin := hcover j hj hv
      clear hcover hsupp
      induction ls with
      | nil => cases hin
      | cons i tl ih =>
        rcases hnd with ⟨hinin, hnd_tl⟩
        simp only [sumUnits]
        by_cases hij : i.val = j
        · subst hij
          rw [hv, if_pos rfl]
          have htl_f : sumUnits tl v i.val = false :=
            sumUnits_eval_false tl v (fun x hx heq => hinin (Fin.ext heq.symm ▸ hx))
          have hu_t : nvUnit i.val i.val = true := beq_true_of_eq' rfl
          simp [nvAdd, hu_t, htl_f, bxor]
        · cases hin with
          | head => exact False.elim (hij rfl)
          | tail _ hmem =>
            have ihr' : sumUnits tl v j = true := (ih hnd_tl hmem).symm
            have hu_f : nvUnit i.val j = false := beq_false_of_ne' (Ne.symm hij)
            by_cases hvi : v i.val = true
            · simp [hvi, nvAdd, hu_f, false_bxor, ihr']
            · have hvif : v i.val = false := by cases h : v i.val; { rfl }; { exact False.elim (hvi h) }
              simp [hvif, ihr']
    · have hvf : v j = false := by cases hb : v j; { rfl }; { exact False.elim (hv hb) }
      rw [hvf]; symm
      clear hcover hsupp hnd
      induction ls with
      | nil => rfl
      | cons i tl ih =>
        simp only [sumUnits]
        by_cases hij : i.val = j
        · rw [hij, hvf]; simp; exact ih
        · have hu_f : nvUnit i.val j = false := beq_false_of_ne' (Ne.symm hij)
          cases v i.val
          · simp [ih]
          · simp [nvAdd, hu_f, false_bxor, ih]
  · rw [hsupp j (by omega)]; symm
    exact sumUnits_eval_false ls v (fun i _ => by have := i.isLt; omega)

theorem hybQuad_sumUnits_inSpan (hyb : List (QuadForm × LinVec)) (ls : List (Fin hyb.length)) (v : NatVec) :
    InSpan quadXorMod (ls.map (fun i => (nthDef (qZero, vZero) hyb i.val).1))
      (hybQuad hyb (sumUnits ls v)) := by
  induction ls with
  | nil => simp [sumUnits, hybQuad_zero]; exact inSpan_zero quadXorMod []
  | cons i tl ih =>
    simp only [sumUnits, List.map_cons]
    have hrest : InSpan quadXorMod ((nthDef (qZero, vZero) hyb i.val).1 :: tl.map (fun x => (nthDef (qZero, vZero) hyb x.val).1))
        (hybQuad hyb (sumUnits tl v)) :=
      inSpan_mono quadXorMod _ (fun g hg => inSpan_mem quadXorMod _ (List.Mem.tail _ hg)) ih
    cases v i.val
    · simp; exact hrest
    · simp only [ite_true, hybQuad_add, (hyb_unit hyb i.val i.isLt).1]
      exact inSpan_add quadXorMod _ (inSpan_mem quadXorMod _ (List.Mem.head _)) hrest

/-- Keep a single representative of each projected operand within this interval. -/
noncomputable def uniqueEntry {α : Type} : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then uniqueEntry xs else x :: uniqueEntry xs

theorem mem_uniqueEntry {α : Type} {x : α} {xs : List α} :
    x ∈ uniqueEntry xs ↔ x ∈ xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : y ∈ ys
    · simp only [uniqueEntry, if_pos h, ih, List.mem_cons]
      exact ⟨Or.inr, fun ht => ht.elim (fun e => e ▸ h) id⟩
    · simp [uniqueEntry, h, ih]

theorem uniqueEntry_length_le {α : Type} (xs : List α) : (uniqueEntry xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    by_cases h : x ∈ xs <;> simp [uniqueEntry, h] <;> omega

/-- A cell enters an interval if a source reads it before the first write,
    or a requested endpoint value survives the entire interval. -/
def entryNeeded (keep : List Nat) : List Inst → List Nat
  | [] => keep
  | i :: rest => instSrcs i ++ (entryNeeded keep rest).filter (· != instDst i)

theorem entryNeeded_source (keep : List Nat) (i : Inst) (ops : List Inst) {a : Nat}
    (h : a ∈ instSrcs i) : a ∈ entryNeeded keep (i :: ops) :=
  List.mem_append_left _ h

theorem entryNeeded_survives (keep : List Nat) (i : Inst) (ops : List Inst) {a : Nat}
    (hn : a ≠ instDst i) (ha : a ∈ entryNeeded keep ops) :
    a ∈ entryNeeded keep (i :: ops) := by
  exact List.mem_append_right _ (List.mem_filter.mpr ⟨ha, by simp [hn]⟩)

noncomputable def activeCheap (S : Nat) (keep : List Nat) (ops : List Inst) : List Nat :=
  ((List.range S).map (· + 1)).filter (fun a => decide (a ∈ entryNeeded keep ops))

theorem activeCheap_le (S : Nat) (keep : List Nat) (ops : List Inst) :
    (activeCheap S keep ops).length ≤ S := by
  simpa [activeCheap] using List.length_filter_le
    (fun a => decide (a ∈ entryNeeded keep ops)) ((List.range S).map (· + 1))

noncomputable def activeScratch (S : Nat) (keep : List Nat) (m : Mem) (ops : List Inst) :
    List (QuadForm × LinVec) :=
  myFilterMap (fun a => (memGet m a).map (fun v => (qOfPoly v, lOfPoly v)))
    (activeCheap S keep ops)

theorem mem_activeScratch (S : Nat) (keep : List Nat) (m : Mem) (ops : List Inst)
    {a : Nat} {v : Poly} (ha1 : 1 ≤ a) (haS : a ≤ S)
    (ha : a ∈ entryNeeded keep ops) (hm : memGet m a = some v) :
    (qOfPoly v, lOfPoly v) ∈ activeScratch S keep m ops := by
  apply mem_myFilterMap_of _ (x := a)
  · apply List.mem_filter.mpr
    exact ⟨List.mem_map.mpr ⟨a - 1, by rw [List.mem_range]; omega, by omega⟩,
      decide_eq_true ha⟩
  · simp [hm]

noncomputable def activeHybrids (S : Nat) (keep : List Nat) (m : Mem) (ops : List Inst) :=
  uniqueEntry (activeScratch S keep m ops ++ collectSeg2Hyb S m [] ops)

theorem activeHybrids_le (S : Nat) (keep : List Nat) (m : Mem) (ops : List Inst) :
    (activeHybrids S keep m ops).length ≤ (activeCheap S keep ops).length +
      (collectSeg2Hyb S m [] ops).length := by
  apply Nat.le_trans (uniqueEntry_length_le _)
  rw [List.length_append]
  apply Nat.add_le_add_right
  exact myFilterMap_len_le _ _

noncomputable def intervalHybrids (S : Nat) (m : Mem) (ops : List Inst) :=
  uniqueEntry (scratchInitHyb S m ++ collectSeg2Hyb S m [] ops)

noncomputable def intervalLinears (S : Nat) (inputs : List Nat) (pre ops : List Inst)
    (m : Mem) :=
  let initial := List.zip inputs (symbolicInputs 4)
  let written := writtenAfter [] pre
  let entered := (inputs.filter (fun a => decide (a > S))).filter (fun a =>
    decide (traceUnwNonMulHits a m written ops + traceUnwMulHits a m written ops > 0))
  uniqueEntry (myFilterMap (fun a => (memGet initial a).map lOfPoly) entered ++
    collectSeg2WrQZ S m written [] ops)

theorem intervalHybrids_le (S : Nat) (m : Mem) (ops : List Inst) :
    (intervalHybrids S m ops).length ≤ S +
      (collectSeg2Hyb S m [] ops).length := by
  have h := uniqueEntry_length_le (scratchInitHyb S m ++ collectSeg2Hyb S m [] ops)
  rw [List.length_append] at h
  have hs := scratchInitHyb_len_le S m
  exact Nat.le_trans h (Nat.add_le_add_right hs _)

theorem intervalLinears_le (S : Nat) (inputs : List Nat) (pre ops : List Inst) (m : Mem) :
    let written := writtenAfter [] pre
    let inGtS := inputs.filter (fun a => decide (a > S))
    (intervalLinears S inputs pre ops m).length ≤
      sumList (fun a => b2n (decide (traceUnwNonMulHits a m written ops +
        traceUnwMulHits a m written ops > 0))) inGtS +
      (collectSeg2WrQZ S m written [] ops).length := by
  let written := writtenAfter [] pre
  let inGtS := inputs.filter (fun a => decide (a > S))
  let hit (a : Nat) := decide (traceUnwNonMulHits a m written ops + traceUnwMulHits a m written ops > 0)
  have hf : (inGtS.filter hit).length = sumList (fun a => b2n (hit a)) inGtS := by
    induction inGtS with
    | nil => rfl
    | cons x tl ih =>
      cases hx : hit x
      · rw [filter_cons_neg _ x tl hx, sumList_cons, hx, b2n_false, Nat.zero_add, ih]
      · rw [filter_cons_pos _ x tl hx, List.length_cons, sumList_cons, hx, b2n_true, ih]
        omega
  dsimp only
  unfold intervalLinears
  apply Nat.le_trans (uniqueEntry_length_le _)
  rw [List.length_append]
  apply Nat.add_le_add_right
  exact Nat.le_trans (myFilterMap_len_le _ _) (hf ▸ Nat.le_refl _)

noncomputable def cutHybrids (S : Nat) (keep : Option (List Nat)) (m : Mem) (ops : List Inst) :=
  match keep with
  | none => intervalHybrids S m ops
  | some targets => activeHybrids S targets m ops

def cheapNeeded (keep : Option (List Nat)) (ops : List Inst) (a : Nat) : Prop :=
  match keep with
  | none => True
  | some targets => a ∈ entryNeeded targets ops

theorem active_or_written (keep : Option (List Nat)) (i : Inst) (ops : List Inst) {a : Nat}
    (hn : a ≠ instDst i) (h : cheapNeeded keep ops a) : cheapNeeded keep (i :: ops) a := by
  cases keep with
  | none => trivial
  | some targets => exact entryNeeded_survives targets i ops hn h

theorem cheapNeeded_source (keep : Option (List Nat)) (i : Inst) (ops : List Inst) {a : Nat}
    (h : a ∈ instSrcs i) : cheapNeeded keep (i :: ops) a := by
  cases keep with
  | none => trivial
  | some targets => exact entryNeeded_source targets i ops h

theorem mem_cutHybrids_of_cheap (S : Nat) (keep : Option (List Nat)) (m : Mem) (ops : List Inst)
    {a : Nat} {v : Poly} (ha1 : 1 ≤ a) (haS : a ≤ S)
    (ha : cheapNeeded keep ops a) (hm : memGet m a = some v) :
    (qOfPoly v, lOfPoly v) ∈ cutHybrids S keep m ops := by
  cases keep with
  | none =>
    exact mem_uniqueEntry.mpr (List.mem_append_left _ (mem_scratchInitHyb S m ha1 haS hm))
  | some targets =>
    exact mem_uniqueEntry.mpr (List.mem_append_left _ (mem_activeScratch S targets m ops ha1 haS ha hm))

theorem mem_cutHybrids_of_high (S : Nat) (keep : Option (List Nat)) (m : Mem) (ops : List Inst)
    {x : QuadForm × LinVec} (hx : x ∈ collectSeg2Hyb S m [] ops) :
    x ∈ cutHybrids S keep m ops := by
  cases keep <;> exact mem_uniqueEntry.mpr (List.mem_append_right _ hx)

theorem cut_interval_entry_span (S : Nat) (keep : Option (List Nat)) (inputs : List Nat)
    (seg1 seg2 : List Inst)
    {mem_mid finalMem : Mem} {cost_mid finalCost : Nat}
    (hrun1 : runOps (List.zip inputs (symbolicInputs 4)) 0 seg1 = some (mem_mid, cost_mid))
    (hrun2 : runOps mem_mid cost_mid seg2 = some (finalMem, finalCost)) :
    let H := (cutHybrids S keep mem_mid seg2).length
    let W := (intervalLinears S inputs seg1 seg2 mem_mid).length
    ∃ (q_eff : Nat) (gs2 : List LinVec) (qs2 : List QuadForm),
      q_eff ≤ H ∧
      qs2.length = q_eff ∧
      gs2.length + q_eff ≤ H + W ∧
      (∀ a v, memGet finalMem a = some v → ((1 ≤ a ∧ a ≤ S ∧ cheapNeeded keep [] a) ∨ a ∈ seg2.map instDst) →
        ∃ q_ext, InSpan quadXorMod qs2 q_ext ∧ ImInSpan gs2 (qAdd (qOfPoly v) q_ext)) ∧
      (∀ q l, (q, l) ∈ collectSeg2Hyb S mem_mid [] seg2 →
        ∃ q_ext, InSpan quadXorMod qs2 q_ext ∧ ImInSpan gs2 (qAdd q q_ext)) := by
  let initMem := List.zip inputs (symbolicInputs 4)
  let written1 := writtenAfter [] seg1
  let inGtS := inputs.filter (fun a => decide (a > S))
  let g2Pred (a : Nat) : Bool :=
    decide (traceUnwNonMulHits a mem_mid written1 seg2 + traceUnwMulHits a mem_mid written1 seg2 > 0)
  let g2List := inGtS.filter g2Pred
  let unwVecs2 := myFilterMap (fun a => (memGet initMem a).map lOfPoly) g2List
  let wrVecs2 := collectSeg2WrQZ S mem_mid written1 [] seg2
  let qzAll := intervalLinears S inputs seg1 seg2 mem_mid
  let hyb := cutHybrids S keep mem_mid seg2
  let H := hyb.length
  have hvd_mid : ∀ a v, memGet mem_mid a = some v → ValidDeg v :=
    runOps_preserves_validDeg seg1 hrun1 (fun a v hm => (initMem_validDeg_and_qZero inputs a v hm).1)
  have hunw_mid : ∀ a, a ∉ written1 → memGet mem_mid a = memGet initMem a := by
    intro a hanw
    exact runOps_not_dst_eq seg1 hrun1 (fun hm => hanw ((mem_writtenAfter_iff [] seg1 a).mpr (Or.inl hm)))
  -- Forward trace over `seg2` collecting `mulWedges2` and `mulKerMasks`:
  have htrace2 : ∃ (mulWedges2 : List (LinVec × LinVec)) (mulKerMasks : List NatVec),
      (∀ μ ∈ mulKerMasks, SuppLt H μ ∧ InSpan quadXorMod (mulWedges2.map (fun uv => wedge uv.1 uv.2)) (hybQuad hyb μ)) ∧
      (∀ uv ∈ mulWedges2,
        (∃ μ1 ∈ mulKerMasks, InSpan linXorMod qzAll (vAdd uv.1 (hybLin hyb μ1))) ∧
        (∃ μ2 ∈ mulKerMasks, InSpan linXorMod qzAll (vAdd uv.2 (hybLin hyb μ2)))) ∧
      (∀ a v, memGet finalMem a = some v → ((1 ≤ a ∧ a ≤ S ∧ cheapNeeded keep [] a) ∨ a ∈ seg2.map instDst) →
        ∃ μ, SuppLt H μ ∧
          InSpan quadXorMod (mulWedges2.map (fun uv => wedge uv.1 uv.2)) (qAdd (qOfPoly v) (hybQuad hyb μ))) := by
    suffices ∀ (ops : List Inst) (mem : Mem) (cost : Nat) (wTot w2 : List Nat)
        (wedges : List (LinVec × LinVec)) (kerMasks : List NatVec),
        runOps mem cost ops = some (finalMem, finalCost) →
        (∀ a v, memGet mem a = some v → ValidDeg v) →
        (∀ a, a ∉ wTot → memGet mem a = memGet initMem a) →
        (∀ x ∈ collectSeg2Hyb S mem w2 ops, x ∈ hyb) →
        (∀ x ∈ collectSeg2WrQZ S mem wTot w2 ops, x ∈ qzAll) →
        (∀ s, s ∉ wTot →
          traceUnwNonMulHits s mem wTot ops + traceUnwMulHits s mem wTot ops > 0 →
          traceUnwNonMulHits s mem_mid written1 seg2 + traceUnwMulHits s mem_mid written1 seg2 > 0) →
        (∀ μ ∈ kerMasks, SuppLt H μ ∧ InSpan quadXorMod (wedges.map (fun uv => wedge uv.1 uv.2)) (hybQuad hyb μ)) →
        (∀ uv ∈ wedges,
          (∃ μ1 ∈ kerMasks, InSpan linXorMod qzAll (vAdd uv.1 (hybLin hyb μ1))) ∧
          (∃ μ2 ∈ kerMasks, InSpan linXorMod qzAll (vAdd uv.2 (hybLin hyb μ2)))) →
        (∀ a v, memGet mem a = some v → ((1 ≤ a ∧ a ≤ S ∧ cheapNeeded keep ops a) ∨ a ∈ w2) →
          ∃ μ, SuppLt H μ ∧
            InSpan linXorMod qzAll (vAdd (lOfPoly v) (hybLin hyb μ)) ∧
            InSpan quadXorMod (wedges.map (fun uv => wedge uv.1 uv.2)) (qAdd (qOfPoly v) (hybQuad hyb μ))) →
        ∃ (mulWedges2 : List (LinVec × LinVec)) (mulKerMasks : List NatVec),
          (∀ μ ∈ mulKerMasks, SuppLt H μ ∧ InSpan quadXorMod (mulWedges2.map (fun uv => wedge uv.1 uv.2)) (hybQuad hyb μ)) ∧
          (∀ uv ∈ mulWedges2,
            (∃ μ1 ∈ mulKerMasks, InSpan linXorMod qzAll (vAdd uv.1 (hybLin hyb μ1))) ∧
            (∃ μ2 ∈ mulKerMasks, InSpan linXorMod qzAll (vAdd uv.2 (hybLin hyb μ2)))) ∧
          (∀ a v, memGet finalMem a = some v → ((1 ≤ a ∧ a ≤ S ∧ cheapNeeded keep [] a) ∨ a ∈ w2 ++ ops.map instDst) →
            ∃ μ, SuppLt H μ ∧
              InSpan quadXorMod (mulWedges2.map (fun uv => wedge uv.1 uv.2)) (qAdd (qOfPoly v) (hybQuad hyb μ))) by
      obtain ⟨mw, mk, h1, h2, h3⟩ := this seg2 mem_mid cost_mid written1 [] [] [] hrun2 hvd_mid hunw_mid
        (fun _ hx => mem_cutHybrids_of_high S keep mem_mid seg2 hx)
        (fun x hx => mem_uniqueEntry.mpr (List.mem_append_right _ hx))
        (fun _ _ h => h)
        (fun _ h => by cases h)
        (fun _ h => by cases h)
        (fun a v hm hsw => by
          rcases hsw with ⟨ha1, hle, ha⟩ | hw
          · have hmem_h : (qOfPoly v, lOfPoly v) ∈ hyb :=
              mem_cutHybrids_of_cheap S keep mem_mid seg2 ha1 hle ha hm
            obtain ⟨k, hk, heq_k⟩ := exists_nthDef_of_mem (qZero, vZero) hyb hmem_h
            obtain ⟨hq_u, hl_u⟩ := hyb_unit hyb k hk
            rw [heq_k] at hq_u hl_u
            refine ⟨nvUnit k, suppLt_unit hk, ?_, ?_⟩
            · rw [hl_u, vAdd_self_lw]; exact inSpan_zero linXorMod qzAll
            · rw [hq_u, qAdd_self_lw]; exact inSpan_zero quadXorMod []
          · cases hw)
      simp only [List.nil_append] at h3
      exact ⟨mw, mk, h1, h2, h3⟩
    intro ops
    induction ops with
    | nil =>
      intro mem _ _ w2 wedges kerMasks hrun _ _ _ _ _ hker hwedges hcell
      simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hrun
      rcases hrun with ⟨rfl, _⟩
      refine ⟨wedges, kerMasks, hker, hwedges, ?_⟩
      intro a v hm haw2
      simp only [List.map_nil, List.append_nil] at haw2
      obtain ⟨μ, hs, _, hq⟩ := hcell a v hm haw2
      exact ⟨μ, hs, hq⟩
    | cons inst rest ih =>
      intro mem cost wTot w2 wedges kerMasks hrun hvd hunw_eq hhyb_sub hwr_sub hunw_lift hker hwedges hcell
      unfold runOps at hrun
      cases hs : stepInst mem cost inst with
      | none => rw [hs] at hrun; cases hrun
      | some mc =>
        rcases mc with ⟨mem', cost'⟩
        rw [hs] at hrun
        obtain ⟨c0, hs0⟩ := stepInst_zero_of_some hs
        obtain ⟨_, hsrcs⟩ := stepInst_srcs_pos hs
        have hvd' := stepInst_preserves_validDeg hvd hs
        have hsrc_decomp : ∀ s ∈ instSrcs inst, ∀ vs, memGet mem s = some vs →
            ∃ μ, SuppLt H μ ∧
              InSpan linXorMod qzAll (vAdd (lOfPoly vs) (hybLin hyb μ)) ∧
              InSpan quadXorMod (wedges.map (fun uv => wedge uv.1 uv.2)) (qAdd (qOfPoly vs) (hybQuad hyb μ)) := by
          intro s hsmem vs hvs
          have hs1 := (hsrcs s hsmem).1
          by_cases hsw : (1 ≤ s ∧ s ≤ S) ∨ s ∈ w2
          · exact hcell s vs hvs (hsw.imp_left
              (fun h => ⟨h.1, h.2, cheapNeeded_source keep inst rest hsmem⟩))
          · have hsgt : s > S := by
              by_cases hle : s ≤ S; { exact False.elim (hsw (Or.inl ⟨hs1, hle⟩)) }; omega
            have hsnw2 : s ∉ w2 := fun hw => hsw (Or.inr hw)
            by_cases hqz : isQZero vs
            · refine ⟨nvZero, suppLt_zero H, ?_, ?_⟩
              · rw [hybLin_zero, vAdd_zero_lw]
                by_cases hwt : s ∈ wTot
                · apply inSpan_mem linXorMod qzAll
                  apply hwr_sub
                  simp only [collectSeg2WrQZ]
                  apply List.mem_append_left
                  exact mem_myFilterMap_of _ hsmem (by rw [hvs]; dsimp; rw [if_pos (decide_eq_true ⟨hsgt, hwt, hsnw2, hqz⟩)])
                · have hvs_init : memGet initMem s = some vs := by rw [← hunw_eq s hwt]; exact hvs
                  have hsin : s ∈ inputs := memGet_zip_some_imp_mem_keys hvs_init
                  have hsinGt : s ∈ inGtS := mem_filter_of _ hsin (decide_eq_true hsgt)
                  have hpos_here := traceUnw_sum_pos_of_src rest hs hsmem hwt
                  have hpos_seg2 := hunw_lift s hwt hpos_here
                  have hsg2 : s ∈ g2List := mem_filter_of _ hsinGt (decide_eq_true hpos_seg2)
                  apply inSpan_mem linXorMod qzAll
                  apply mem_uniqueEntry.mpr
                  apply List.mem_append_left
                  exact mem_myFilterMap_of (fun a => (memGet initMem a).map lOfPoly) hsg2 (by simp [hvs_init])
              · rw [hybQuad_zero, show qOfPoly vs = qZero from hqz, qAdd_zero_lw]
                exact inSpan_zero quadXorMod _
            · have hnqz : isQNonZero vs := hqz
              have hmem_hyb : (qOfPoly vs, lOfPoly vs) ∈ hyb := by
                apply hhyb_sub
                simp only [collectSeg2Hyb]
                apply List.mem_append_left
                exact mem_myFilterMap_of _ hsmem (by rw [hvs]; dsimp; rw [if_pos (decide_eq_true ⟨hsgt, hsnw2, hnqz⟩)])
              obtain ⟨k, hk, heq_k⟩ := exists_nthDef_of_mem (qZero, vZero) hyb hmem_hyb
              obtain ⟨hq_u, hl_u⟩ := hyb_unit hyb k hk
              rw [heq_k] at hq_u hl_u
              refine ⟨nvUnit k, suppLt_unit hk, ?_, ?_⟩
              · rw [hl_u, vAdd_self_lw]; exact inSpan_zero linXorMod qzAll
              · rw [hq_u, qAdd_self_lw]; exact inSpan_zero quadXorMod _
        have hunw_eq' : ∀ a, a ∉ instDst inst :: wTot → memGet mem' a = memGet initMem a := by
          intro a hanw
          have had : a ≠ instDst inst := fun he => hanw (by simp [he])
          rw [stepInst_other_eq hs had]
          exact hunw_eq a (fun hw => hanw (List.Mem.tail _ hw))
        have hhyb_sub' : ∀ x ∈ collectSeg2Hyb S mem' (instDst inst :: w2) rest, x ∈ hyb := by
          intro x hx; apply hhyb_sub
          simp only [collectSeg2Hyb, hs0]
          exact List.mem_append_right _ hx
        have hwr_sub' : ∀ x ∈ collectSeg2WrQZ S mem' (instDst inst :: wTot) (instDst inst :: w2) rest, x ∈ qzAll := by
          intro x hx; apply hwr_sub
          simp only [collectSeg2WrQZ, hs0]
          exact List.mem_append_right _ hx
        have hunw_lift' : ∀ s, s ∉ instDst inst :: wTot →
            traceUnwNonMulHits s mem' (instDst inst :: wTot) rest + traceUnwMulHits s mem' (instDst inst :: wTot) rest > 0 →
            traceUnwNonMulHits s mem_mid written1 seg2 + traceUnwMulHits s mem_mid written1 seg2 > 0 := by
          intro s hsnw hpos_tl
          apply hunw_lift s (fun hw => hsnw (List.Mem.tail _ hw))
          simp only [traceUnwNonMulHits, traceUnwMulHits, hs0]; omega
        have hw_mem_adapt : ∀ {a : Nat}, a ∈ w2 ++ (inst :: rest).map instDst → a ∈ (instDst inst :: w2) ++ rest.map instDst := by
          intro a ha
          simp only [List.map_cons] at ha
          rcases List.mem_append.mp ha with hw2 | hdst_tl
          · exact List.mem_append_left _ (List.Mem.tail _ hw2)
          · cases hdst_tl with
            | head => exact List.mem_append_left _ (List.Mem.head _)
            | tail _ hr => exact List.mem_append_right _ hr
        cases inst with
        | copy dst src =>
          obtain ⟨vs, hm, hmem_eq⟩ := stepInst_copy_inv hs
          obtain ⟨μs, hsup_s, hl_s, hq_s⟩ := hsrc_decomp src (by simp [instSrcs]) vs hm
          have hcell' : ∀ a v, memGet mem' a = some v → ((1 ≤ a ∧ a ≤ S ∧ cheapNeeded keep rest a) ∨ a ∈ instDst (.copy dst src) :: w2) →
              ∃ μ, SuppLt H μ ∧
                InSpan linXorMod qzAll (vAdd (lOfPoly v) (hybLin hyb μ)) ∧
                InSpan quadXorMod (wedges.map (fun uv => wedge uv.1 uv.2)) (qAdd (qOfPoly v) (hybQuad hyb μ)) := by
            intro a v hm' hsw'
            by_cases had : a = dst
            · subst had; rw [hmem_eq, memGet_memSet_eq] at hm'; injection hm' with hveq; subst hveq
              exact ⟨μs, hsup_s, hl_s, hq_s⟩
            · rw [stepInst_other_eq hs had] at hm'
              have hsw0 : (1 ≤ a ∧ a ≤ S ∧ cheapNeeded keep ((.copy dst src) :: rest) a) ∨ a ∈ w2 := by
                rcases hsw' with hle | hw; { exact Or.inl ⟨hle.1, hle.2.1, active_or_written keep (.copy dst src) rest had hle.2.2⟩ }
                cases hw with | head => exact False.elim (had rfl) | tail _ h => exact Or.inr h
              exact hcell a v hm' hsw0
          obtain ⟨mw, mk, r1, r2, r3⟩ := ih mem' cost' (dst :: wTot) (dst :: w2) wedges kerMasks
            hrun hvd' hunw_eq' hhyb_sub' hwr_sub' hunw_lift' hker hwedges hcell'
          exact ⟨mw, mk, r1, r2, fun a v hm ha => r3 a v hm (ha.imp_right hw_mem_adapt)⟩
        | add dst s1 s2 =>
          obtain ⟨v1, v2, hm1, hm2, hmem_eq⟩ := stepInst_add_inv hs
          obtain ⟨μ1, hsup1, hl1, hq1⟩ := hsrc_decomp s1 (by simp [instSrcs]) v1 hm1
          obtain ⟨μ2, hsup2, hl2, hq2⟩ := hsrc_decomp s2 (by simp [instSrcs]) v2 hm2
          have hcell' : ∀ a v, memGet mem' a = some v → ((1 ≤ a ∧ a ≤ S ∧ cheapNeeded keep rest a) ∨ a ∈ instDst (.add dst s1 s2) :: w2) →
              ∃ μ, SuppLt H μ ∧
                InSpan linXorMod qzAll (vAdd (lOfPoly v) (hybLin hyb μ)) ∧
                InSpan quadXorMod (wedges.map (fun uv => wedge uv.1 uv.2)) (qAdd (qOfPoly v) (hybQuad hyb μ)) := by
            intro a v hm' hsw'
            by_cases had : a = dst
            · subst had; rw [hmem_eq, memGet_memSet_eq] at hm'; injection hm' with hveq; subst hveq
              refine ⟨nvAdd μ1 μ2, suppLt_add hsup1 hsup2, ?_, ?_⟩
              · rw [lOfPoly_polyAdd, hybLin_add]
                have hre : vAdd (vAdd (lOfPoly v1) (lOfPoly v2)) (vAdd (hybLin hyb μ1) (hybLin hyb μ2)) =
                           vAdd (vAdd (lOfPoly v1) (hybLin hyb μ1)) (vAdd (lOfPoly v2) (hybLin hyb μ2)) := by
                  funext i; dsimp [vAdd]; cases lOfPoly v1 i <;> cases lOfPoly v2 i <;> cases hybLin hyb μ1 i <;> cases hybLin hyb μ2 i <;> rfl
                rw [hre]; exact inSpan_add linXorMod qzAll hl1 hl2
              · rw [qOfPoly_polyAdd, hybQuad_add]
                have hre : qAdd (qAdd (qOfPoly v1) (qOfPoly v2)) (qAdd (hybQuad hyb μ1) (hybQuad hyb μ2)) =
                           qAdd (qAdd (qOfPoly v1) (hybQuad hyb μ1)) (qAdd (qOfPoly v2) (hybQuad hyb μ2)) := by
                  funext x y; dsimp [qAdd]; cases qOfPoly v1 x y <;> cases qOfPoly v2 x y <;> cases hybQuad hyb μ1 x y <;> cases hybQuad hyb μ2 x y <;> rfl
                rw [hre]; exact inSpan_add quadXorMod _ hq1 hq2
            · rw [stepInst_other_eq hs had] at hm'
              have hsw0 : (1 ≤ a ∧ a ≤ S ∧ cheapNeeded keep ((.add dst s1 s2) :: rest) a) ∨ a ∈ w2 := by
                rcases hsw' with hle | hw; { exact Or.inl ⟨hle.1, hle.2.1, active_or_written keep (.add dst s1 s2) rest had hle.2.2⟩ }
                cases hw with | head => exact False.elim (had rfl) | tail _ h => exact Or.inr h
              exact hcell a v hm' hsw0
          obtain ⟨mw, mk, r1, r2, r3⟩ := ih mem' cost' (dst :: wTot) (dst :: w2) wedges kerMasks
            hrun hvd' hunw_eq' hhyb_sub' hwr_sub' hunw_lift' hker hwedges hcell'
          exact ⟨mw, mk, r1, r2, fun a v hm ha => r3 a v hm (ha.imp_right hw_mem_adapt)⟩
        | sub dst s1 s2 =>
          obtain ⟨v1, v2, hm1, hm2, hmem_eq⟩ := stepInst_sub_inv hs
          obtain ⟨μ1, hsup1, hl1, hq1⟩ := hsrc_decomp s1 (by simp [instSrcs]) v1 hm1
          obtain ⟨μ2, hsup2, hl2, hq2⟩ := hsrc_decomp s2 (by simp [instSrcs]) v2 hm2
          have hcell' : ∀ a v, memGet mem' a = some v → ((1 ≤ a ∧ a ≤ S ∧ cheapNeeded keep rest a) ∨ a ∈ instDst (.sub dst s1 s2) :: w2) →
              ∃ μ, SuppLt H μ ∧
                InSpan linXorMod qzAll (vAdd (lOfPoly v) (hybLin hyb μ)) ∧
                InSpan quadXorMod (wedges.map (fun uv => wedge uv.1 uv.2)) (qAdd (qOfPoly v) (hybQuad hyb μ)) := by
            intro a v hm' hsw'
            by_cases had : a = dst
            · subst had; rw [hmem_eq, memGet_memSet_eq] at hm'; injection hm' with hveq; subst hveq
              refine ⟨nvAdd μ1 μ2, suppLt_add hsup1 hsup2, ?_, ?_⟩
              · rw [lOfPoly_polySub, hybLin_add]
                have hre : vAdd (vAdd (lOfPoly v1) (lOfPoly v2)) (vAdd (hybLin hyb μ1) (hybLin hyb μ2)) =
                           vAdd (vAdd (lOfPoly v1) (hybLin hyb μ1)) (vAdd (lOfPoly v2) (hybLin hyb μ2)) := by
                  funext i; dsimp [vAdd]; cases lOfPoly v1 i <;> cases lOfPoly v2 i <;> cases hybLin hyb μ1 i <;> cases hybLin hyb μ2 i <;> rfl
                rw [hre]; exact inSpan_add linXorMod qzAll hl1 hl2
              · rw [qOfPoly_polySub, hybQuad_add]
                have hre : qAdd (qAdd (qOfPoly v1) (qOfPoly v2)) (qAdd (hybQuad hyb μ1) (hybQuad hyb μ2)) =
                           qAdd (qAdd (qOfPoly v1) (hybQuad hyb μ1)) (qAdd (qOfPoly v2) (hybQuad hyb μ2)) := by
                  funext x y; dsimp [qAdd]; cases qOfPoly v1 x y <;> cases qOfPoly v2 x y <;> cases hybQuad hyb μ1 x y <;> cases hybQuad hyb μ2 x y <;> rfl
                rw [hre]; exact inSpan_add quadXorMod _ hq1 hq2
            · rw [stepInst_other_eq hs had] at hm'
              have hsw0 : (1 ≤ a ∧ a ≤ S ∧ cheapNeeded keep ((.sub dst s1 s2) :: rest) a) ∨ a ∈ w2 := by
                rcases hsw' with hle | hw; { exact Or.inl ⟨hle.1, hle.2.1, active_or_written keep (.sub dst s1 s2) rest had hle.2.2⟩ }
                cases hw with | head => exact False.elim (had rfl) | tail _ h => exact Or.inr h
              exact hcell a v hm' hsw0
          obtain ⟨mw, mk, r1, r2, r3⟩ := ih mem' cost' (dst :: wTot) (dst :: w2) wedges kerMasks
            hrun hvd' hunw_eq' hhyb_sub' hwr_sub' hunw_lift' hker hwedges hcell'
          exact ⟨mw, mk, r1, r2, fun a v hm ha => r3 a v hm (ha.imp_right hw_mem_adapt)⟩
        | mul dst s1 s2 =>
          obtain ⟨v1, v2, prod, hm1, hm2, hpm, hmem_eq⟩ := stepInst_mul_inv hs
          obtain ⟨_, hlz, hqw, hqz_imp⟩ := polyMulChecked_props (hvd s1 v1 hm1) (hvd s2 v2 hm2) hpm
          obtain ⟨μ1, hsup1, hl1, hq1⟩ := hsrc_decomp s1 (by simp [instSrcs]) v1 hm1
          obtain ⟨μ2, hsup2, hl2, hq2⟩ := hsrc_decomp s2 (by simp [instSrcs]) v2 hm2
          by_cases hqpz : qOfPoly prod = qZero
          · have hcell' : ∀ a v, memGet mem' a = some v → ((1 ≤ a ∧ a ≤ S ∧ cheapNeeded keep rest a) ∨ a ∈ instDst (.mul dst s1 s2) :: w2) →
                ∃ μ, SuppLt H μ ∧
                  InSpan linXorMod qzAll (vAdd (lOfPoly v) (hybLin hyb μ)) ∧
                  InSpan quadXorMod (wedges.map (fun uv => wedge uv.1 uv.2)) (qAdd (qOfPoly v) (hybQuad hyb μ)) := by
              intro a v hm' hsw'
              by_cases had : a = dst
              · subst had; rw [hmem_eq, memGet_memSet_eq] at hm'; injection hm' with hveq; subst hveq
                refine ⟨nvZero, suppLt_zero H, ?_, ?_⟩
                · rw [hlz, hybLin_zero, vAdd_zero_lw]; exact inSpan_zero linXorMod qzAll
                · rw [hqpz, hybQuad_zero, qAdd_zero_lw]; exact inSpan_zero quadXorMod _
              · rw [stepInst_other_eq hs had] at hm'
                have hsw0 : (1 ≤ a ∧ a ≤ S ∧ cheapNeeded keep ((.mul dst s1 s2) :: rest) a) ∨ a ∈ w2 := by
                  rcases hsw' with hle | hw; { exact Or.inl ⟨hle.1, hle.2.1, active_or_written keep (.mul dst s1 s2) rest had hle.2.2⟩ }
                  cases hw with | head => exact False.elim (had rfl) | tail _ h => exact Or.inr h
                exact hcell a v hm' hsw0
            obtain ⟨mw, mk, r1, r2, r3⟩ := ih mem' cost' (dst :: wTot) (dst :: w2) wedges kerMasks
              hrun hvd' hunw_eq' hhyb_sub' hwr_sub' hunw_lift' hker hwedges hcell'
            exact ⟨mw, mk, r1, r2, fun a v hm ha => r3 a v hm (ha.imp_right hw_mem_adapt)⟩
          · obtain ⟨hqv1, hqv2⟩ := hqz_imp hqpz
            rw [hqv1, zero_qAdd_lw] at hq1
            rw [hqv2, zero_qAdd_lw] at hq2
            let wedges' := wedges ++ [(lOfPoly v1, lOfPoly v2)]
            let kerMasks' := μ1 :: μ2 :: kerMasks
            have hmono_w : ∀ {q : QuadForm},
                InSpan quadXorMod (wedges.map (fun uv => wedge uv.1 uv.2)) q →
                InSpan quadXorMod (wedges'.map (fun uv => wedge uv.1 uv.2)) q := by
              intro q hq
              exact inSpan_mono quadXorMod _
                (fun g hg => inSpan_mem quadXorMod _ (by rw [List.map_append]; exact List.mem_append_left _ hg)) hq
            have hker' : ∀ μ ∈ kerMasks', SuppLt H μ ∧ InSpan quadXorMod (wedges'.map (fun uv => wedge uv.1 uv.2)) (hybQuad hyb μ) := by
              intro μ hμ
              dsimp only [kerMasks'] at hμ
              cases hμ with
              | head => exact ⟨hsup1, hmono_w hq1⟩
              | tail _ htl =>
                cases htl with
                | head => exact ⟨hsup2, hmono_w hq2⟩
                | tail _ hrest =>
                  obtain ⟨hs_r, hq_r⟩ := hker μ hrest
                  exact ⟨hs_r, hmono_w hq_r⟩
            have hwedges' : ∀ uv ∈ wedges',
                (∃ m1 ∈ kerMasks', InSpan linXorMod qzAll (vAdd uv.1 (hybLin hyb m1))) ∧
                (∃ m2 ∈ kerMasks', InSpan linXorMod qzAll (vAdd uv.2 (hybLin hyb m2))) := by
              intro uv huv
              rcases List.mem_append.mp huv with hold | hnew
              · obtain ⟨⟨m1, hm1k, hs1k⟩, ⟨m2, hm2k, hs2k⟩⟩ := hwedges uv hold
                exact ⟨⟨m1, List.Mem.tail _ (List.Mem.tail _ hm1k), hs1k⟩,
                       ⟨m2, List.Mem.tail _ (List.Mem.tail _ hm2k), hs2k⟩⟩
              · simp at hnew; subst hnew
                exact ⟨⟨μ1, List.Mem.head _, hl1⟩, ⟨μ2, List.Mem.tail _ (List.Mem.head _), hl2⟩⟩
            have hcell' : ∀ a v, memGet mem' a = some v → ((1 ≤ a ∧ a ≤ S ∧ cheapNeeded keep rest a) ∨ a ∈ instDst (.mul dst s1 s2) :: w2) →
                ∃ μ, SuppLt H μ ∧
                  InSpan linXorMod qzAll (vAdd (lOfPoly v) (hybLin hyb μ)) ∧
                  InSpan quadXorMod (wedges'.map (fun uv => wedge uv.1 uv.2)) (qAdd (qOfPoly v) (hybQuad hyb μ)) := by
              intro a v hm' hsw'
              by_cases had : a = dst
              · subst had; rw [hmem_eq, memGet_memSet_eq] at hm'; injection hm' with hveq; subst hveq
                refine ⟨nvZero, suppLt_zero H, ?_, ?_⟩
                · rw [hlz, hybLin_zero, vAdd_zero_lw]; exact inSpan_zero linXorMod qzAll
                · rw [hqw, hybQuad_zero, qAdd_zero_lw]
                  apply inSpan_mem quadXorMod
                  dsimp [wedges']; rw [List.map_append]
                  exact List.mem_append_right _ (List.Mem.head _)
              · rw [stepInst_other_eq hs had] at hm'
                have hsw0 : (1 ≤ a ∧ a ≤ S ∧ cheapNeeded keep ((.mul dst s1 s2) :: rest) a) ∨ a ∈ w2 := by
                  rcases hsw' with hle | hw; { exact Or.inl ⟨hle.1, hle.2.1, active_or_written keep (.mul dst s1 s2) rest had hle.2.2⟩ }
                  cases hw with | head => exact False.elim (had rfl) | tail _ h => exact Or.inr h
                obtain ⟨μ, hs_m, hl_m, hq_m⟩ := hcell a v hm' hsw0
                exact ⟨μ, hs_m, hl_m, hmono_w hq_m⟩
            obtain ⟨mw, mk, r1, r2, r3⟩ := ih mem' cost' (dst :: wTot) (dst :: w2) wedges' kerMasks'
              hrun hvd' hunw_eq' hhyb_sub' hwr_sub' hunw_lift' hker' hwedges' hcell'
            exact ⟨mw, mk, r1, r2, fun a v hm ha => r3 a v hm (ha.imp_right hw_mem_adapt)⟩
  -- Now apply `buildEchelon H` on `mulKerMasks`:
  obtain ⟨mulWedges2, mulKerMasks, hker_sp, hwedges_sp, hfin_sp⟩ := htrace2
  let P_ker (μ : NatVec) : Prop := μ ∈ mulKerMasks
  have hPk_supp : ∀ μ, P_ker μ → SuppLt H μ := fun μ hμ => (hker_sp μ hμ).1
  obtain ⟨hd_ker, hQ_ker, hsp_ker⟩ := buildEchelon_props H P_ker hPk_supp
  let kerPivs := (extendEchelon H P_ker H [] []).1
  let kerBasis := (extendEchelon H P_ker H [] []).2
  change IsDiagBasis H kerPivs kerBasis at hd_ker
  let nonPivs := (finList H).filter (fun i => decide (i.val ∉ kerPivs))
  let inPivs := (finList H).filter (fun i => decide (i.val ∈ kerPivs))
  let q_eff := nonPivs.length
  let qs2 : List QuadForm := nonPivs.map (fun i => (nthDef (qZero, vZero) hyb i.val).1)
  let gs2 : List LinVec := kerBasis.map (hybLin hyb) ++ qzAll
  have hpart_H : inPivs.length + nonPivs.length = H := by
    have hp := filter_partition_length
      (fun (i : Fin H) => decide (i.val ∈ kerPivs))
      (fun (i : Fin H) => decide (i.val ∉ kerPivs))
      (finList H)
      (fun i _ => by
        by_cases h : i.val ∈ kerPivs
        · rw [decide_eq_true h, decide_eq_false (fun hn => hn h)]; rfl
        · rw [decide_eq_false h, decide_eq_true h]; rfl)
    rw [length_finList] at hp
    exact hp.symm
  have hinPivs_eq : inPivs.length = kerBasis.length := by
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
    have hle1 : (inPivs.map Fin.val).length ≤ kerPivs.length := by
      apply noDup_sublist_le 0 hnd_map
      intro p hp
      rw [List.mem_map] at hp
      obtain ⟨i, hi, rfl⟩ := hp
      exact of_decide_eq_true (mem_filter_imp _ hi).2
    have hle2 : kerPivs.length ≤ (inPivs.map Fin.val).length := by
      apply noDup_sublist_le 0 hd_ker.2.1
      intro p hp
      have hpH : p < H := hd_ker.2.2.1 p hp
      rw [List.mem_map]
      exact ⟨⟨p, hpH⟩, mem_filter_of _ (mem_finList ⟨p, hpH⟩) (decide_eq_true hp), rfl⟩
    simp only [List.length_map] at hle1 hle2
    omega
  have hwedges_in_gs2 : ∀ uv ∈ mulWedges2, ImInSpan gs2 (wedge uv.1 uv.2) := by
    intro uv huv
    obtain ⟨⟨μ1, hm1, hl1⟩, ⟨μ2, hm2, hl2⟩⟩ := hwedges_sp uv huv
    have hvec_in : ∀ (w : LinVec) (μ : NatVec), μ ∈ mulKerMasks →
        InSpan linXorMod qzAll (vAdd w (hybLin hyb μ)) → InSpan linXorMod gs2 w := by
      intro w μ hμ hl
      have hμ_proj : μ = projBasis kerPivs kerBasis μ := hsp_ker μ hμ
      have hμ_sp : InSpan nvXorMod kerBasis μ := by rw [hμ_proj]; exact projBasis_inSpan _ _ _
      have hhl_gs2 : InSpan linXorMod gs2 (hybLin hyb μ) :=
        inSpan_mono linXorMod _ (fun g hg => inSpan_mem linXorMod gs2 (List.mem_append_left _ hg))
          (hybLin_inSpan_map hyb kerBasis hμ_sp)
      have hqz_gs2 : InSpan linXorMod gs2 (vAdd w (hybLin hyb μ)) :=
        inSpan_mono linXorMod _ (fun g hg => inSpan_mem linXorMod gs2 (List.mem_append_right _ hg)) hl
      have hcancel : vAdd (vAdd w (hybLin hyb μ)) (hybLin hyb μ) = w := by
        funext i; dsimp [vAdd]; rw [bxor_assoc, bxor_self, bxor_false]
      rw [← hcancel]
      exact inSpan_add linXorMod gs2 hqz_gs2 hhl_gs2
    have hu1 := hvec_in uv.1 μ1 hm1 hl1
    have hu2 := hvec_in uv.2 μ2 hm2 hl2
    intro r; rw [iota_wedge]
    exact inSpan_add linXorMod gs2 (inSpan_vScale gs2 _ hu2) (inSpan_vScale gs2 _ hu1)
  have hspan_wedges_im : ∀ {q : QuadForm},
      InSpan quadXorMod (mulWedges2.map (fun uv => wedge uv.1 uv.2)) q → ImInSpan gs2 q := by
    suffices ∀ (ws : List (LinVec × LinVec)) (m : Nat),
        (∀ uv ∈ ws, ImInSpan gs2 (wedge uv.1 uv.2)) →
        ImInSpan gs2 (comb quadXorMod (ws.map (fun uv => wedge uv.1 uv.2)) m) by
      rintro _ ⟨m, _, rfl⟩
      exact this mulWedges2 m hwedges_in_gs2
    intro ws m hws
    induction ws generalizing m with
    | nil => intro _; exact inSpan_zero linXorMod gs2
    | cons uv tl ih =>
      simp only [List.map_cons, comb]
      have htl := ih (m / 2) (fun x hx => hws x (List.Mem.tail _ hx))
      by_cases hm : (m % 2 == 1) = true
      · rw [if_pos hm]; exact imInSpan_qAdd (hws uv (List.Mem.head _)) htl
      · rw [if_neg hm]; exact htl
  have hkerBasis_im : ∀ b ∈ kerBasis, ImInSpan gs2 (hybQuad hyb b) := by
    apply hQ_ker (fun b => ImInSpan gs2 (hybQuad hyb b))
    · rw [hybQuad_zero]; intro _; exact inSpan_zero linXorMod gs2
    · intro x y hx hy; rw [hybQuad_add]; exact imInSpan_qAdd hx hy
    · intro μ hμ; exact hspan_wedges_im (hker_sp μ hμ).2
  have hreduce (q : QuadForm) (μ : NatVec) (hμ_supp : SuppLt H μ)
      (him1 : ImInSpan gs2 (qAdd q (hybQuad hyb μ))) :
      ∃ q_ext, InSpan quadXorMod qs2 q_ext ∧ ImInSpan gs2 (qAdd q q_ext) := by
    let proj := projBasis kerPivs kerBasis μ
    let rem := nvAdd μ proj
    have him_proj : ImInSpan gs2 (hybQuad hyb proj) :=
      projBasis_subspace (by rw [hybQuad_zero]; intro _; exact inSpan_zero linXorMod gs2)
        (fun x y hx hy => by rw [hybQuad_add]; exact imInSpan_qAdd hx hy)
        kerPivs kerBasis hkerBasis_im μ
    have hq_rearr : qAdd (qAdd q (hybQuad hyb μ)) (hybQuad hyb proj) =
                    qAdd q (hybQuad hyb rem) := by
      dsimp [rem]; rw [hybQuad_add]
      funext x y; dsimp [qAdd]
      exact bxor_assoc _ _ _
    have him_rem : ImInSpan gs2 (qAdd q (hybQuad hyb rem)) := by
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

  refine ⟨q_eff, gs2, qs2, ?_, by simp [qs2, q_eff], ?_, ?_, ?_⟩
  · change q_eff ≤ H
    omega
  · have hgslen : gs2.length = kerBasis.length + qzAll.length := by simp [gs2]
    change gs2.length + q_eff ≤ H + qzAll.length
    dsimp [q_eff] at hpart_H hgslen ⊢
    omega
  · intro a v hm ha_dst
    obtain ⟨μ, hμ_supp, hq_sp⟩ := hfin_sp a v hm ha_dst
    exact hreduce (qOfPoly v) μ hμ_supp (hspan_wedges_im hq_sp)
  · intro q l h
    have hh : (q,l) ∈ hyb := mem_cutHybrids_of_high S keep mem_mid seg2 h
    obtain ⟨k, hk, heq⟩ := exists_nthDef_of_mem (qZero, vZero) hyb hh
    obtain ⟨hq, _⟩ := hyb_unit hyb k hk
    rw [heq] at hq
    apply hreduce q (nvUnit k) (suppLt_unit hk)
    rw [hq, qAdd_self_lw]
    intro j
    exact inSpan_zero linXorMod gs2

theorem interval_entry_span (S : Nat) (inputs : List Nat) (seg1 seg2 : List Inst)
    {mem_mid finalMem : Mem} {cost_mid finalCost : Nat}
    (hrun1 : runOps (List.zip inputs (symbolicInputs 4)) 0 seg1 = some (mem_mid, cost_mid))
    (hrun2 : runOps mem_mid cost_mid seg2 = some (finalMem, finalCost)) :
    let H := (intervalHybrids S mem_mid seg2).length
    let W := (intervalLinears S inputs seg1 seg2 mem_mid).length
    ∃ (q_eff : Nat) (gs2 : List LinVec) (qs2 : List QuadForm),
      q_eff ≤ H ∧
      qs2.length = q_eff ∧
      gs2.length + q_eff ≤ H + W ∧
      (∀ a v, memGet finalMem a = some v → ((1 ≤ a ∧ a ≤ S) ∨ a ∈ seg2.map instDst) →
        ∃ q_ext, InSpan quadXorMod qs2 q_ext ∧ ImInSpan gs2 (qAdd (qOfPoly v) q_ext)) ∧
      (∀ q l, (q, l) ∈ collectSeg2Hyb S mem_mid [] seg2 →
        ∃ q_ext, InSpan quadXorMod qs2 q_ext ∧ ImInSpan gs2 (qAdd q q_ext)) := by
  simpa only [cutHybrids, cheapNeeded, and_true] using
    cut_interval_entry_span S none inputs seg1 seg2 hrun1 hrun2

theorem seg2_hybrid_span_with_scratch (S : Nat) (inputs : List Nat) (seg1 seg2 : List Inst)
    {mem_mid finalMem : Mem} {cost_mid finalCost : Nat}
    (hrun1 : runOps (List.zip inputs (symbolicInputs 4)) 0 seg1 = some (mem_mid, cost_mid))
    (hrun2 : runOps mem_mid cost_mid seg2 = some (finalMem, finalCost)) :
    let initMem := List.zip inputs (symbolicInputs 4)
    let written1 := writtenAfter [] seg1
    let inGtS := inputs.filter (fun a => decide (a > S))
    let g2 (a : Nat) : Nat :=
      b2n (decide (traceUnwNonMulHits a mem_mid written1 seg2 + traceUnwMulHits a mem_mid written1 seg2 > 0))
    let Q2 := (collectSeg2Hyb S mem_mid [] seg2).length
    let W2 := sumList g2 inGtS + traceWrNonMulQZero S mem_mid written1 seg2 + traceWrMulQZero S mem_mid written1 seg2
    ∃ (q_eff : Nat) (gs2 : List LinVec) (qs2 : List QuadForm),
      q_eff ≤ S + Q2 ∧
      qs2.length = q_eff ∧
      gs2.length + q_eff ≤ S + Q2 + W2 ∧
      (∀ a v, memGet finalMem a = some v → ((1 ≤ a ∧ a ≤ S) ∨ a ∈ seg2.map instDst) →
        ∃ q_ext, InSpan quadXorMod qs2 q_ext ∧ ImInSpan gs2 (qAdd (qOfPoly v) q_ext)) ∧
      (∀ q l, (q, l) ∈ collectSeg2Hyb S mem_mid [] seg2 →
        ∃ q_ext, InSpan quadXorMod qs2 q_ext ∧ ImInSpan gs2 (qAdd q q_ext)) := by
  obtain ⟨q, gs, qs, hq, he, hg, hm, hr⟩ := interval_entry_span S inputs seg1 seg2 hrun1 hrun2
  have hh := intervalHybrids_le S mem_mid seg2
  have hw := intervalLinears_le S inputs seg1 seg2 mem_mid
  have hc := collectSeg2WrQZ_len_le S seg2 mem_mid (writtenAfter [] seg1) []
  dsimp only at hq hg hw ⊢
  exact ⟨q, gs, qs, by omega, he, by omega, hm, hr⟩

theorem seg2_hybrid_span (S : Nat) (inputs : List Nat) (seg1 seg2 : List Inst)
    {mem_mid finalMem : Mem} {cost_mid finalCost : Nat}
    (hrun1 : runOps (List.zip inputs (symbolicInputs 4)) 0 seg1 = some (mem_mid, cost_mid))
    (hrun2 : runOps mem_mid cost_mid seg2 = some (finalMem, finalCost)) :
    let initMem := List.zip inputs (symbolicInputs 4)
    let written1 := writtenAfter [] seg1
    let inGtS := inputs.filter (fun a => decide (a > S))
    let g2 (a : Nat) : Nat :=
      b2n (decide (traceUnwNonMulHits a mem_mid written1 seg2 + traceUnwMulHits a mem_mid written1 seg2 > 0))
    let Q2 := traceCount isQNonZero S mem_mid seg2
    let W2 := sumList g2 inGtS + traceWrNonMulQZero S mem_mid written1 seg2 + traceWrMulQZero S mem_mid written1 seg2
    ∃ (q_eff : Nat) (gs2 : List LinVec) (qs2 : List QuadForm),
      q_eff ≤ S + Q2 ∧
      qs2.length = q_eff ∧
      gs2.length + q_eff ≤ S + Q2 + W2 ∧
      (∀ a v, memGet finalMem a = some v → a ∈ seg2.map instDst →
        ∃ q_ext, InSpan quadXorMod qs2 q_ext ∧ ImInSpan gs2 (qAdd (qOfPoly v) q_ext)) := by
  obtain ⟨q, gs, qs, hq, hqs, hgs, hspan, _⟩ :=
    seg2_hybrid_span_with_scratch S inputs seg1 seg2 hrun1 hrun2
  have hb := collectSeg2Hyb_len_le S seg2 mem_mid []
  exact ⟨q, gs, qs, by omega, hqs, by omega, fun a v hv ha => hspan a v hv (Or.inr ha)⟩

/-! ### Part 5: Concrete Tier Inequalities (`S = 4` and `S = 1`) & Master Bound (`p.cost ≥ 366`) -/

theorem two_seg_loomis_whitney (S k : Nat) (hk : k ≤ 16) (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hlen_in : p.inputs.length = 32)
    (hpos_in : ∀ a ∈ p.inputs, a ≥ 1)
    (hnd_in : NoDup p.inputs)
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    let initMem := List.zip p.inputs (symbolicInputs 4)
    ∃ W1 W2 Q2 q_eff : Nat,
      minDimLW k ≤ S + W1 ∧
      q_eff ≤ S + Q2 ∧
      minDimLW ((16 - k) - q_eff) + q_eff ≤ S + Q2 + W2 ∧
      Q2 ≤ traceCount isQNonZero S initMem p.ops ∧
      W1 + W2 + 2 * (32 - S) ≤ 3 * traceNonMulQZero S initMem p.ops + traceMulQZero S initMem p.ops := by
  let initMem := List.zip p.inputs (symbolicInputs 4)
  obtain ⟨seg1, seg2, hops_eq, hlen_unw1, hlen_wr2⟩ := exists_output_split p hrun hcol k hk
  have hrun_sp : runOps initMem 0 (seg1 ++ seg2) = some (finalMem, opsCost) := by rw [← hops_eq]; exact hrun
  obtain ⟨mem_mid, cost_mid, hrun1, hrun2⟩ := runOps_append seg1 seg2 hrun_sp
  obtain ⟨hlen_out, _, hnth_out⟩ := collectOutputs_props p.outputs hcol
  rw [expectedMatmulOutputs4_len] at hlen_out
  let inGtS := p.inputs.filter (fun a => decide (a > S))
  let written1 := writtenAfter [] seg1
  let g1 (a : Nat) : Nat :=
    b2n (decide (traceUnwNonMulHits a initMem [] seg1 + traceUnwMulHits a initMem [] seg1 > 0))
  let g2 (a : Nat) : Nat :=
    b2n (decide (traceUnwNonMulHits a mem_mid written1 seg2 + traceUnwMulHits a mem_mid written1 seg2 > 0))
  -- Segment 1 bound:
  obtain ⟨gs1, hgs1_len, hgs1_im⟩ := seg1_dedup_span S p.inputs seg1 hrun1
  have hout1_im : ∀ idx ∈ unwrittenOutIdxs p.outputs seg2,
      ∃ q_ext, InSpan quadXorMod [] q_ext ∧ ImInSpan gs1 (qAdd (cOutIdx idx) q_ext) := by
    intro idx hidx
    have hnin2 : nthDef 0 p.outputs idx.val ∉ seg2.map instDst :=
      of_decide_eq_true (mem_filter_imp _ hidx).2
    have hfin := hnth_out idx.val (by rw [hlen_out]; exact idx.isLt)
    rw [runOps_not_dst_eq seg2 hrun2 hnin2] at hfin
    have hq_exp : qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val) = cOutIdx idx := by
      have : idx.val = 4 * (idx.val / 4) + idx.val % 4 := by omega
      conv => lhs; rw [this]
      exact qOfPoly_expected ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩
    refine ⟨qZero, inSpan_zero quadXorMod [], ?_⟩
    rw [qAdd_zero_lw, ← hq_exp]
    exact hgs1_im _ _ hfin
  have hlw1 := loomis_whitney_minDim (unwrittenOutIdxs p.outputs seg2) [] gs1
    (noDup_filter _ (noDup_finList 16)) hout1_im
  simp only [hlen_unw1, List.length_nil, Nat.sub_zero] at hlw1
  -- Segment 2 bound:
  obtain ⟨q_eff, gs2, qs2, hqeff_le, hqs2_len, hgs2_len, hgs2_im⟩ :=
    seg2_hybrid_span S p.inputs seg1 seg2 hrun1 hrun2
  have hout2_im : ∀ idx ∈ writtenOutIdxs p.outputs seg2,
      ∃ q_ext, InSpan quadXorMod qs2 q_ext ∧ ImInSpan gs2 (qAdd (cOutIdx idx) q_ext) := by
    intro idx hidx
    have hin2 : nthDef 0 p.outputs idx.val ∈ seg2.map instDst :=
      of_decide_eq_true (mem_filter_imp _ hidx).2
    have hfin := hnth_out idx.val (by rw [hlen_out]; exact idx.isLt)
    have hq_exp : qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val) = cOutIdx idx := by
      have : idx.val = 4 * (idx.val / 4) + idx.val % 4 := by omega
      conv => lhs; rw [this]
      exact qOfPoly_expected ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩
    rw [← hq_exp]
    exact hgs2_im _ _ hfin hin2
  have hlw2 := loomis_whitney_minDim (writtenOutIdxs p.outputs seg2) qs2 gs2
    (noDup_filter _ (noDup_finList 16)) hout2_im
  rw [hlen_wr2, hqs2_len] at hlw2
  -- Couple `W1 + W2` with `3 * N_S + M_S`:
  let W1 := sumList g1 inGtS
  let Q2 := traceCount isQNonZero S mem_mid seg2
  let W2 := sumList g2 inGtS + traceWrNonMulQZero S mem_mid written1 seg2 + traceWrMulQZero S mem_mid written1 seg2
  have hQ2_le : Q2 ≤ traceCount isQNonZero S initMem p.ops := by
    rw [hops_eq, traceCount_append isQNonZero S seg1 seg2 hrun1 hrun2]; omega
  have hwr_split : ∀ (f : Mem → List Nat → List Inst → Nat),
      (∀ m w i r, f m w (i :: r) = (match stepInst m 0 i with | some (m', _) => f m' (instDst i :: w) r | none => 0) + (f m w [i])) →
      True := fun _ _ => trivial
  have hwr_nm_le : traceWrNonMulQZero S mem_mid written1 seg2 ≤ traceWrNonMulQZero S initMem [] (seg1 ++ seg2) := by
    clear hlw1 hlw2 hgs2_len hgs1_len
    suffices ∀ (s1 : List Inst) (m : Mem) (c : Nat) (w : List Nat),
        runOps m c s1 = some (mem_mid, cost_mid) →
        traceWrNonMulQZero S mem_mid (writtenAfter w s1) seg2 ≤ traceWrNonMulQZero S m w (s1 ++ seg2) from
      this seg1 initMem 0 [] hrun1
    intro s1; induction s1 with
    | nil =>
      intro m _ w h1; simp only [runOps, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, _⟩; simp [writtenAfter]
    | cons i r ih =>
      intro m c w h1; unfold runOps at h1
      cases hs : stepInst m c i with
      | none => rw [hs] at h1; cases h1
      | some mc =>
        rcases mc with ⟨m', c'⟩; rw [hs] at h1
        obtain ⟨c0, hs0⟩ := stepInst_zero_of_some hs
        have ihr := ih m' c' (instDst i :: w) h1
        simp only [List.cons_append, traceWrNonMulQZero, writtenAfter, hs0] at ihr ⊢
        omega
  have hwr_m_le : traceWrMulQZero S mem_mid written1 seg2 ≤ traceWrMulQZero S initMem [] (seg1 ++ seg2) := by
    clear hlw1 hlw2 hgs2_len hgs1_len
    suffices ∀ (s1 : List Inst) (m : Mem) (c : Nat) (w : List Nat),
        runOps m c s1 = some (mem_mid, cost_mid) →
        traceWrMulQZero S mem_mid (writtenAfter w s1) seg2 ≤ traceWrMulQZero S m w (s1 ++ seg2) from
      this seg1 initMem 0 [] hrun1
    intro s1; induction s1 with
    | nil =>
      intro m _ w h1; simp only [runOps, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, _⟩; simp [writtenAfter]
    | cons i r ih =>
      intro m c w h1; unfold runOps at h1
      cases hs : stepInst m c i with
      | none => rw [hs] at h1; cases h1
      | some mc =>
        rcases mc with ⟨m', c'⟩; rw [hs] at h1
        obtain ⟨c0, hs0⟩ := stepInst_zero_of_some hs
        have ihr := ih m' c' (instDst i :: w) h1
        simp only [List.cons_append, traceWrMulQZero, writtenAfter, hs0] at ihr ⊢
        omega
  have hndS : NoDup inGtS := noDup_filter _ hnd_in
  have hgtS : ∀ a ∈ inGtS, a > S := fun a ha => of_decide_eq_true (mem_filter_imp _ ha).2
  have hlenS_ge : inGtS.length ≥ 32 - S := by
    have heq := filter_gt_len_eq_countGt S p.inputs
    have hge := countGt_ge_sub S p.inputs hpos_in hnd_in
    dsimp [inGtS]; omega
  have hunw_init : ∀ a ∈ inGtS, a ∉ ([] : List Nat) → ∃ v, memGet initMem a = some v ∧ isQZero v := by
    intro a ha _
    have hain : a ∈ p.inputs := (mem_filter_imp _ ha).1
    have hsym : (symbolicInputs 4).length = 32 := rfl
    obtain ⟨v, hv⟩ := memGet_zip_of_mem_keys (by rw [hlen_in, hsym]) hain
    exact ⟨v, hv, (initMem_validDeg_and_qZero p.inputs a v hv).2⟩
  obtain ⟨hub_nm, hub_m⟩ := wr_add_unw_le_traceQZero S p.ops hndS hgtS initMem [] hunw_init
  have hper_in : ∀ a ∈ inGtS,
      g1 a + g2 a + 2 ≤ 3 * traceUnwNonMulHits a initMem [] p.ops + traceUnwMulHits a initMem [] p.ops := by
    intro a ha
    have hain : a ∈ p.inputs := (mem_filter_imp _ ha).1
    obtain ⟨idx, hidx, rfl⟩ := exists_nthDef_of_mem 0 p.inputs hain
    rw [hlen_in] at hidx
    have h4 := unw_input_4read p hlen_in hrun hcol ⟨idx, hidx⟩
    obtain ⟨hsp_nm, hsp_m⟩ := traceUnwHits_append seg1 seg2 (nthDef 0 p.inputs idx) [] hrun1 hrun2
    rw [← hops_eq] at hsp_nm hsp_m
    let u_nm1 := traceUnwNonMulHits (nthDef 0 p.inputs idx) initMem [] seg1
    let u_m1 := traceUnwMulHits (nthDef 0 p.inputs idx) initMem [] seg1
    let u_nm2 := traceUnwNonMulHits (nthDef 0 p.inputs idx) mem_mid written1 seg2
    let u_m2 := traceUnwMulHits (nthDef 0 p.inputs idx) mem_mid written1 seg2
    have hg1_ub1 : g1 (nthDef 0 p.inputs idx) ≤ 1 := b2n_le_one _
    have hg2_ub1 : g2 (nthDef 0 p.inputs idx) ≤ 1 := b2n_le_one _
    have hg1_ub : g1 (nthDef 0 p.inputs idx) ≤ u_nm1 + u_m1 := by
      dsimp [g1, u_nm1, u_m1]
      by_cases hp : u_nm1 + u_m1 > 0
      · rw [b2n_decide_pos hp]; omega
      · rw [b2n_decide_neg hp]; omega
    have hg2_ub : g2 (nthDef 0 p.inputs idx) ≤ u_nm2 + u_m2 := by
      dsimp [g2, u_nm2, u_m2]
      by_cases hp : u_nm2 + u_m2 > 0
      · rw [b2n_decide_pos hp]; omega
      · rw [b2n_decide_neg hp]; omega
    dsimp only [g1, g2, u_nm1, u_m1, u_nm2, u_m2, initMem, written1] at *
    omega
  have hsum_in := sumList_le _ _ inGtS hper_in
  rw [sumList_add, sumList_add, sumList_const 2 inGtS, sumList_add] at hsum_in
  have h3mul : ∀ xs : List Nat,
      sumList (fun a => 3 * traceUnwNonMulHits a initMem [] p.ops) xs =
      3 * sumList (fun a => traceUnwNonMulHits a initMem [] p.ops) xs := by
    intro xs; induction xs with | nil => rfl | cons _ tl ih => simp only [sumList_cons, ih]; omega
  rw [h3mul] at hsum_in
  rw [← hops_eq] at hwr_nm_le hwr_m_le
  dsimp only [W1, W2, Q2, g1, g2, inGtS, initMem, written1] at *
  refine ⟨W1, W2, Q2, q_eff, ?_, hqeff_le, ?_, hQ2_le, ?_⟩
  · dsimp only [W1, g1, inGtS, initMem]; omega
  · dsimp only [W2, Q2, g2, inGtS, initMem, written1]; omega
  · dsimp only [W1, W2, g1, g2, inGtS, initMem, written1]; omega

/-- Flagship Tier-4 `[7, 9]` Exterior Loomis-Whitney + Output-Finalization Bound:
    `3 * N_4 + M_4 + 4 * QNZ_4 ≥ 95` (strictly sharpening `94`!). -/
theorem lw_tier4_a4_ge_95 (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hlen_in : p.inputs.length = 32)
    (hpos_in : ∀ a ∈ p.inputs, a ≥ 1)
    (hnd_in : NoDup p.inputs)
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    let initMem := List.zip p.inputs (symbolicInputs 4)
    95 ≤ 3 * traceNonMulQZero 4 initMem p.ops + traceMulQZero 4 initMem p.ops +
          4 * traceCount isQNonZero 4 initMem p.ops := by
  obtain ⟨W1, W2, Q2, q_eff, hw1, hqe, hw2, hQ2, htot⟩ :=
    two_seg_loomis_whitney 4 7 (by omega) p hlen_in hpos_in hnd_in hrun hcol
  have hd7 : minDimLW 7 = 24 := rfl
  rw [hd7] at hw1
  have hw2_q2 : 19 ≤ W2 + 4 * Q2 := by
    have hcases : q_eff = 0 ∨ q_eff = 1 ∨ q_eff = 2 ∨ q_eff = 3 ∨ q_eff = 4 ∨
                  q_eff = 5 ∨ q_eff = 6 ∨ q_eff = 7 ∨ q_eff = 8 ∨ q_eff ≥ 9 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hge9
    · change minDimLW 9 + 0 ≤ _ at hw2; have : minDimLW 9 = 24 := rfl; omega
    · change minDimLW 8 + 1 ≤ _ at hw2; have : minDimLW 8 = 24 := rfl; omega
    · change minDimLW 7 + 2 ≤ _ at hw2; have : minDimLW 7 = 24 := rfl; omega
    · change minDimLW 6 + 3 ≤ _ at hw2; have : minDimLW 6 = 20 := rfl; omega
    · change minDimLW 5 + 4 ≤ _ at hw2; have : minDimLW 5 = 20 := rfl; omega
    · change minDimLW 4 + 5 ≤ _ at hw2; have : minDimLW 4 = 16 := rfl; omega
    · change minDimLW 3 + 6 ≤ _ at hw2; have : minDimLW 3 = 16 := rfl; omega
    · change minDimLW 2 + 7 ≤ _ at hw2; have : minDimLW 2 = 12 := rfl; omega
    · change minDimLW 1 + 8 ≤ _ at hw2; have : minDimLW 1 = 8 := rfl; omega
    · omega
  omega

theorem lw_tier4_a4_ge_94 (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hlen_in : p.inputs.length = 32)
    (hpos_in : ∀ a ∈ p.inputs, a ≥ 1)
    (hnd_in : NoDup p.inputs)
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    let initMem := List.zip p.inputs (symbolicInputs 4)
    94 ≤ 3 * traceNonMulQZero 4 initMem p.ops + traceMulQZero 4 initMem p.ops +
          4 * traceCount isQNonZero 4 initMem p.ops := by
  have h95 := lw_tier4_a4_ge_95 p hlen_in hpos_in hnd_in hrun hcol
  omega

theorem lw_tier4_a5_ge_95 (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hlen_in : p.inputs.length = 32)
    (hpos_in : ∀ a ∈ p.inputs, a ≥ 1)
    (hnd_in : NoDup p.inputs)
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    let initMem := List.zip p.inputs (symbolicInputs 4)
    95 ≤ 3 * traceNonMulQZero 4 initMem p.ops + traceMulQZero 4 initMem p.ops +
          5 * traceCount isQNonZero 4 initMem p.ops := by
  have h95 := lw_tier4_a4_ge_95 p hlen_in hpos_in hnd_in hrun hcol
  omega

/-- Tier-4 `[5, 11]` Output-Finalization Bound: `3 * N_4 + M_4 + 3 * QNZ_4 ≥ 93`. -/
theorem lw_tier4_a3_ge_93 (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hlen_in : p.inputs.length = 32)
    (hpos_in : ∀ a ∈ p.inputs, a ≥ 1)
    (hnd_in : NoDup p.inputs)
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    let initMem := List.zip p.inputs (symbolicInputs 4)
    93 ≤ 3 * traceNonMulQZero 4 initMem p.ops + traceMulQZero 4 initMem p.ops +
          3 * traceCount isQNonZero 4 initMem p.ops := by
  obtain ⟨W1, W2, Q2, q_eff, hw1, hqe, hw2, hQ2, htot⟩ :=
    two_seg_loomis_whitney 4 5 (by omega) p hlen_in hpos_in hnd_in hrun hcol
  have hd5 : minDimLW 5 = 20 := rfl
  rw [hd5] at hw1
  have hw2_q2 : 21 ≤ W2 + 3 * Q2 := by
    have hcases : q_eff = 0 ∨ q_eff = 1 ∨ q_eff = 2 ∨ q_eff = 3 ∨ q_eff = 4 ∨ q_eff = 5 ∨
                  q_eff = 6 ∨ q_eff = 7 ∨ q_eff = 8 ∨ q_eff = 9 ∨ q_eff = 10 ∨ q_eff ≥ 11 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hge11
    · change minDimLW 11 + 0 ≤ _ at hw2; have : minDimLW 11 = 28 := rfl; omega
    · change minDimLW 10 + 1 ≤ _ at hw2; have : minDimLW 10 = 28 := rfl; omega
    · change minDimLW 9 + 2 ≤ _ at hw2; have : minDimLW 9 = 24 := rfl; omega
    · change minDimLW 8 + 3 ≤ _ at hw2; have : minDimLW 8 = 24 := rfl; omega
    · change minDimLW 7 + 4 ≤ _ at hw2; have : minDimLW 7 = 24 := rfl; omega
    · change minDimLW 6 + 5 ≤ _ at hw2; have : minDimLW 6 = 20 := rfl; omega
    · change minDimLW 5 + 6 ≤ _ at hw2; have : minDimLW 5 = 20 := rfl; omega
    · change minDimLW 4 + 7 ≤ _ at hw2; have : minDimLW 4 = 16 := rfl; omega
    · change minDimLW 3 + 8 ≤ _ at hw2; have : minDimLW 3 = 16 := rfl; omega
    · change minDimLW 2 + 9 ≤ _ at hw2; have : minDimLW 2 = 12 := rfl; omega
    · change minDimLW 1 + 10 ≤ _ at hw2; have : minDimLW 1 = 8 := rfl; omega
    · omega
  omega

/-- Tier-1 `[5, 11]` Output-Finalization Bound: `3 * N_1 + M_1 + 3 * QNZ_1 ≥ 108` (hence `+ 4 * QNZ_1 ≥ 108`). -/
theorem lw_tier1_a3_ge_108 (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hlen_in : p.inputs.length = 32)
    (hpos_in : ∀ a ∈ p.inputs, a ≥ 1)
    (hnd_in : NoDup p.inputs)
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    let initMem := List.zip p.inputs (symbolicInputs 4)
    108 ≤ 3 * traceNonMulQZero 1 initMem p.ops + traceMulQZero 1 initMem p.ops +
           3 * traceCount isQNonZero 1 initMem p.ops := by
  obtain ⟨W1, W2, Q2, q_eff, hw1, hqe, hw2, hQ2, htot⟩ :=
    two_seg_loomis_whitney 1 5 (by omega) p hlen_in hpos_in hnd_in hrun hcol
  have hd5 : minDimLW 5 = 20 := rfl
  rw [hd5] at hw1
  have hw2_q2 : 27 ≤ W2 + 3 * Q2 := by
    have hcases : q_eff = 0 ∨ q_eff = 1 ∨ q_eff = 2 ∨ q_eff = 3 ∨ q_eff = 4 ∨ q_eff = 5 ∨
                  q_eff = 6 ∨ q_eff = 7 ∨ q_eff = 8 ∨ q_eff = 9 ∨ q_eff = 10 ∨ q_eff ≥ 11 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hge11
    · change minDimLW 11 + 0 ≤ _ at hw2; have : minDimLW 11 = 28 := rfl; omega
    · change minDimLW 10 + 1 ≤ _ at hw2; have : minDimLW 10 = 28 := rfl; omega
    · change minDimLW 9 + 2 ≤ _ at hw2; have : minDimLW 9 = 24 := rfl; omega
    · change minDimLW 8 + 3 ≤ _ at hw2; have : minDimLW 8 = 24 := rfl; omega
    · change minDimLW 7 + 4 ≤ _ at hw2; have : minDimLW 7 = 24 := rfl; omega
    · change minDimLW 6 + 5 ≤ _ at hw2; have : minDimLW 6 = 20 := rfl; omega
    · change minDimLW 5 + 6 ≤ _ at hw2; have : minDimLW 5 = 20 := rfl; omega
    · change minDimLW 4 + 7 ≤ _ at hw2; have : minDimLW 4 = 16 := rfl; omega
    · change minDimLW 3 + 8 ≤ _ at hw2; have : minDimLW 3 = 16 := rfl; omega
    · change minDimLW 2 + 9 ≤ _ at hw2; have : minDimLW 2 = 12 := rfl; omega
    · change minDimLW 1 + 10 ≤ _ at hw2; have : minDimLW 1 = 8 := rfl; omega
    · omega
  omega

theorem lw_tier1_a4_ge_108 (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hlen_in : p.inputs.length = 32)
    (hpos_in : ∀ a ∈ p.inputs, a ≥ 1)
    (hnd_in : NoDup p.inputs)
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    let initMem := List.zip p.inputs (symbolicInputs 4)
    108 ≤ 3 * traceNonMulQZero 1 initMem p.ops + traceMulQZero 1 initMem p.ops +
           4 * traceCount isQNonZero 1 initMem p.ops := by
  have h := lw_tier1_a3_ge_108 p hlen_in hpos_in hnd_in hrun hcol
  omega

/-- Master Unconditional Lower Bound (`p.cost ≥ 366`):
    Combines `FourUse` (`4 * N_4 + M_4 ≥ 112`, `M_0 ≥ 60`, `M_1 ≥ 30`, `QNZ_1 ≥ 31`),
    `SpaceTime` (`LowQ_0 ≥ 30`, `HighQ_0 ≥ 32`, `QZ_{9,16,25} ≥ 23, 16, 7`),
    `Algebra` (`exitReads ≥ 50`), and `LoomisWhitney` (`3 * N_4 + M_4 + 4 * QNZ_4 ≥ 95`,
    `3 * N_4 + M_4 + 3 * QNZ_4 ≥ 93`) to certify `p.cost ≥ 366`! -/
theorem matmul4x4_cost_ge_366 (p : Program) (hv : ValidMatmul4x4 p) :
    p.cost ≥ 366 := by
  obtain ⟨hlen_in, hpos_in, hnd_in, finalMem, opsCost, hrun, hcol⟩ := unpack_valid p hv
  let initMem := List.zip p.inputs (symbolicInputs 4)
  have hops_pos := runOps_srcs_pos p.ops hrun
  have hout_pos := (collectOutputs_props p.outputs hcol).2.1
  have htier := cost_ge_tier_sum p hops_pos hout_pos
  have hexit := exitReads_sum_ge_50 hcol
  have hsplit0 := opsReadsAbove_0_eq_three_split p.ops hrun
  have hsplit1 := opsReadsAbove_eq_two_split 1 p.ops hrun
  have hsplit4 := opsReadsAbove_eq_two_split 4 p.ops hrun
  have hsplit9 := opsReadsAbove_eq_two_split 9 p.ops hrun
  have hsplit16 := opsReadsAbove_eq_two_split 16 p.ops hrun
  have hsplit25 := opsReadsAbove_eq_two_split 25 p.ops hrun
  have hqz_sp0 := traceQZero_eq_nonMul_add_mul 0 p.ops initMem
  have hqz_sp1 := traceQZero_eq_nonMul_add_mul 1 p.ops initMem
  have hqz_sp4 := traceQZero_eq_nonMul_add_mul 4 p.ops initMem
  have hnm04 := traceNonMulQZero_mono (show 0 ≤ 4 by omega) p.ops initMem
  have hnm14 := traceNonMulQZero_mono (show 1 ≤ 4 by omega) p.ops initMem
  have h30 := essMulWedges_len_ge_30 p hrun hcol
  obtain ⟨hm0, hm1⟩ := traceMulQZero_0_and_1_ge_ess p.ops initMem finalMem 0 opsCost p.outputs hrun
    (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1)
  have h112 := four_nonMul_add_mul_4_ge_112 p hlen_in hpos_in hnd_in hrun hcol
  have hlw95 := lw_tier4_a4_ge_95 p hlen_in hpos_in hnd_in hrun hcol
  have hlw93 := lw_tier4_a3_ge_93 p hlen_in hpos_in hnd_in hrun hcol
  have hqz9 := traceQZeroAbove_ge_sub 9 p hrun hcol
  have hqz16 := traceQZeroAbove_ge_sub 16 p hrun hcol
  have hqz25 := traceQZeroAbove_ge_sub 25 p hrun hcol
  have hlow0 := traceLowQAbove_0_ge_30 p hrun hcol
  obtain ⟨hvlog, hfin_seen, _, hhi0_ge⟩ :=
    buildCreations_props p.ops initMem finalMem 0 opsCost [] hrun
      (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1)
      (fun a v hm hh3 => False.elim (hh3 (by
        rw [(initMem_validDeg_and_qZero p.inputs a v hm).2]
        exact imDimLe_mono (by omega) imDimLe_zero)))
  simp only [List.nil_append] at hfin_seen
  obtain ⟨hlen_out, _, hnth_out⟩ := collectOutputs_props p.outputs hcol
  rw [expectedMatmulOutputs4_len] at hlen_out
  have hcout_in_recs : ∀ q ∈ cOutList, q ∈ (buildCreations initMem [] p.ops).map CreationRec.q := by
    intro q hq
    simp only [cOutList, List.mem_map] at hq
    obtain ⟨idx, _, rfl⟩ := hq
    have hidx : idx.val < p.outputs.length := by rw [hlen_out]; exact idx.isLt
    have hm := hnth_out idx.val hidx
    have hq_eq : qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val) = cOutIdx idx := by
      have : idx.val = 4 * (idx.val / 4) + idx.val % 4 := by omega
      conv => lhs; rw [this]
      exact qOfPoly_expected ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩
    have hh3 : isH3 (qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val)) := by
      intro hd2; rw [hq_eq] at hd2
      exact cOutIdx_not_imDimLe_7 idx (imDimLe_mono (show 2 ≤ 7 by omega) hd2)
    rw [← hq_eq]
    exact hfin_seen _ _ hm hh3
  obtain ⟨_, hhigh_32⟩ := creation_hierarchy_bounds (buildCreations initMem [] p.ops) hvlog hcout_in_recs
  have hqnz1_31 := traceQNonZero_1_ge_31 p hrun hcol
  unfold opsReadsAbove at htier
  dsimp only [initMem] at *
  omega

end Matmul4x4.Proofs.LoomisWhitney

