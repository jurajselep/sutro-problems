/-
  Wave 3 Space-Time & Untouched-Input 4-Read Amplification Lower Bounds (`LB ≥ 363`):
  1. Part A (`+55` points, `QZero` multi-tier sum `165 → 220`):
     - Split `traceCount isQZero S = traceNonMulQZero S + traceMulQZero S` (`N_S + M_S`).
     - Essential `.mul` bounds `M_0 ≥ 60` (`2 * essMuls`) and `M_1 ≥ 30` (`essMuls`, via `wedge_self`).
     - Untouched-Input 4-Read Theorem: for every input `u : Fin 32` at initial address `a_u`,
       either `traceNonMulQZHits a_u ≥ 1` or `invU` holds throughout execution and forces `≥ 4`
       essential `.mul` wedges involving `u`, hence `traceMulQZHits a_u ≥ 4`.
       Summing `4 ≤ 4 * nonMulHits(a_u) + mulHits(a_u)` over the `≥ 28` distinct inputs `> 4`
       yields `4 * N_4 + M_4 ≥ 112`, giving `N_0 + N_1 + N_4 + M_4 ≥ 84` and total `QZero ≥ 220`.
  2. Part B (`+6` points, `traceCount isQNonZero 1` `25 → 31`):
     - Memory-aware backward liveness `stepQLiveExact` drops `qZero` destinations and `qZero`
       `add`/`sub` operands, yielding the joint single-step telescoping bound
       `lowPot_before + essMulDelta + stepRecHighCost ≤ lowPot_after + 2 * qnz1`,
       hence `30 + 32 ≤ 2 * traceCount isQNonZero 1` (`traceCount isQNonZero 1 ≥ 31`).
  3. Master Lower Bound: `ValidMatmul4x4 p → p.cost ≥ 363`.
-/
import Matmul4x4.Locked.Spec
import Matmul4x4.Proofs.Pigeonhole
import Matmul4x4.Proofs.TierDecomp
import Matmul4x4.Proofs.Algebra
import Matmul4x4.Proofs.SpaceTime

namespace Matmul4x4.Proofs.FourUse

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime

/-! ### Part 0: Computable Finite Pivot Checks (Before `open Classical`) -/

def hasU (u : Fin 32) (uv : LinVec × LinVec) : Bool :=
  uv.1 u || uv.2 u

def vs4 (u : Fin 32) : List LinVec :=
  if _ : u.val < 16 then
    let i0 : Fin 4 := ⟨u.val / 4, by omega⟩
    (finList 4).map (fun j => iota (cOut i0 j) u)
  else
    let j0 : Fin 4 := ⟨(u.val - 16) % 4, by omega⟩
    (finList 4).map (fun i => iota (cOut i j0) u)

def eval4 (u : Fin 32) (t : Nat) (v : LinVec) : Bool :=
  if _ : t < 4 then
    if u.val < 16 then
      v ⟨16 + 4 * (u.val % 4) + t, by omega⟩
    else
      v ⟨4 * t + (u.val - 16) / 4, by omega⟩
  else false

private theorem eval4_vs4_pivots_all :
    (finList 32).all (fun u =>
      (finList 4).all (fun s =>
        (finList 4).all (fun t =>
          eval4 u t.val (nthDef vZero (vs4 u) s.val) == (s.val == t.val)))) = true := by
  decide

private theorem lOfPoly_symbolicInputs4_all :
    (finList 32).all (fun k =>
      (finList 32).all (fun u =>
        lOfPoly (nthDef [] (symbolicInputs 4) k.val) u == (k.val == u.val))) = true := by
  decide

theorem eval4_vs4_pivots (u : Fin 32) {s t : Nat} (hs : s < 4) (ht : t < 4) :
    eval4 u t (nthDef vZero (vs4 u) s) = (s == t) := by
  let fs : Fin 4 := ⟨s, hs⟩
  let ft : Fin 4 := ⟨t, ht⟩
  exact eq_of_beq (forall_fin_of_all _ (forall_fin_of_all _
    (forall_fin_of_all _ eval4_vs4_pivots_all u) fs) ft)

theorem lOfPoly_symbolicInputs4 {idx : Nat} (hidx : idx < 32) (u : Fin 32) :
    lOfPoly (nthDef [] (symbolicInputs 4) idx) u = (idx == u.val) := by
  let fk : Fin 32 := ⟨idx, hidx⟩
  exact eq_of_beq (forall_fin_of_all _ (forall_fin_of_all _ lOfPoly_symbolicInputs4_all fk) u)

theorem vs4_len (u : Fin 32) : (vs4 u).length = 4 := by
  unfold vs4
  by_cases hu : u.val < 16
  · rw [dif_pos hu]; simp [length_finList]
  · rw [dif_neg hu]; simp [length_finList]

theorem eval4_zero (u : Fin 32) (t : Nat) : eval4 u t vZero = false := by
  unfold eval4
  by_cases ht : t < 4
  · rw [dif_pos ht]
    by_cases hu : u.val < 16
    · rw [if_pos hu]; rfl
    · rw [if_neg hu]; rfl
  · rw [dif_neg ht]

theorem eval4_add (u : Fin 32) (t : Nat) (x y : LinVec) :
    eval4 u t (vAdd x y) = bxor (eval4 u t x) (eval4 u t y) := by
  unfold eval4
  by_cases ht : t < 4
  · rw [dif_pos ht, dif_pos ht, dif_pos ht]
    by_cases hu : u.val < 16
    · rw [if_pos hu, if_pos hu, if_pos hu]; rfl
    · rw [if_neg hu, if_neg hu, if_neg hu]; rfl
  · rw [dif_neg ht, dif_neg ht, dif_neg ht]; rfl

theorem iota_wedge_eq_zero_of_hasU_false (u : Fin 32) (w1 w2 : LinVec)
    (hf : hasU u (w1, w2) = false) :
    iota (wedge w1 w2) u = vZero := by
  dsimp [hasU] at hf
  have h1 : w1 u = false := by cases hw1 : w1 u; { rfl }; { rw [hw1] at hf; cases hf }
  have h2 : w2 u = false := by cases hw2 : w2 u; { rfl }; { rw [h1, hw2] at hf; cases hf }
  rw [iota_wedge, h1, h2]
  funext _
  rfl

theorem iota_comb_inSpan_filtered (u : Fin 32) (ws : List (LinVec × LinVec)) :
    ∀ mask : Nat,
      InSpan linXorMod ((ws.filter (hasU u)).map (fun uv => iota (wedge uv.1 uv.2) u))
        (iota (comb quadXorMod (ws.map (fun uv => wedge uv.1 uv.2)) mask) u) := by
  induction ws with
  | nil =>
    intro _
    exact inSpan_zero linXorMod []
  | cons uv rest ih =>
    rcases uv with ⟨w1, w2⟩
    intro mask
    simp only [List.map_cons, comb]
    let gsRest := (rest.filter (hasU u)).map (fun p => iota (wedge p.1 p.2) u)
    let gsAll := (((w1, w2) :: rest).filter (hasU u)).map (fun p => iota (wedge p.1 p.2) u)
    have hsub_rest : ∀ g ∈ gsRest, InSpan linXorMod gsAll g := by
      intro g hg
      apply inSpan_mem linXorMod gsAll
      dsimp [gsAll, gsRest] at hg ⊢
      cases hh : hasU u (w1, w2)
      · rw [filter_cons_neg _ _ _ hh]; exact hg
      · rw [filter_cons_pos _ _ _ hh, List.map_cons]; exact List.Mem.tail _ hg
    have ih_lifted : InSpan linXorMod gsAll
        (iota (comb quadXorMod (rest.map (fun p => wedge p.1 p.2)) (mask / 2)) u) :=
      inSpan_mono linXorMod gsRest hsub_rest (ih (mask / 2))
    by_cases hb : (mask % 2 == 1) = true
    · rw [if_pos hb]
      have hiota_add : ∀ a b : QuadForm, iota (qAdd a b) u = vAdd (iota a u) (iota b u) :=
        fun _ _ => rfl
      change InSpan linXorMod gsAll (iota (qAdd (wedge w1 w2) _) u)
      rw [hiota_add]
      apply inSpan_add linXorMod gsAll _ ih_lifted
      cases hh : hasU u (w1, w2)
      · rw [iota_wedge_eq_zero_of_hasU_false u w1 w2 hh]
        exact inSpan_zero linXorMod gsAll
      · apply inSpan_mem linXorMod gsAll
        dsimp [gsAll]
        rw [filter_cons_pos _ _ _ hh, List.map_cons]
        exact List.Mem.head _
    · rw [if_neg hb]
      exact ih_lifted

theorem wedges_filter_hasU_ge_4 (u : Fin 32) (wedges : List (LinVec × LinVec))
    (hspan : ∀ i j : Fin 4, InSpan quadXorMod (wedges.map (fun uv => wedge uv.1 uv.2)) (cOut i j)) :
    4 ≤ (wedges.filter (hasU u)).length := by
  let gsU := (wedges.filter (hasU u)).map (fun uv => iota (wedge uv.1 uv.2) u)
  have hcout_u : ∀ i j : Fin 4, InSpan linXorMod gsU (iota (cOut i j) u) := by
    intro i j
    obtain ⟨mask, _, hcomb⟩ := hspan i j
    rw [← hcomb]
    exact iota_comb_inSpan_filtered u wedges mask
  have hvs4_span : ∀ v ∈ vs4 u, InSpan linXorMod gsU v := by
    intro v hv
    unfold vs4 at hv
    by_cases hu : u.val < 16
    · rw [dif_pos hu, List.mem_map] at hv
      obtain ⟨j, _, rfl⟩ := hv
      exact hcout_u ⟨u.val / 4, by omega⟩ j
    · rw [dif_neg hu, List.mem_map] at hv
      obtain ⟨i, _, rfl⟩ := hv
      exact hcout_u i ⟨(u.val - 16) % 4, by omega⟩
  have hlen4 := vs4_len u
  have hle := pivots_le_length linXorMod gsU (vs4 u) (eval4 u)
    (eval4_zero u) (eval4_add u)
    (fun s t hs ht => eval4_vs4_pivots u (by rw [hlen4] at hs; exact hs) (by rw [hlen4] at ht; exact ht))
    hvs4_span
  rw [hlen4] at hle
  simpa [gsU] using hle

/-! ### Part A: `QZero` Split (`N_S + M_S`), `M_0 ≥ 60`, `M_1 ≥ 30`, and Untouched-Input 4-Read Bound -/

open Classical

private theorem qAdd_zero' (x : QuadForm) : qAdd x qZero = x := by funext a b; exact bxor_false (x a b)
private theorem zero_qAdd' (x : QuadForm) : qAdd qZero x = x := by funext a b; exact false_bxor (x a b)
private theorem qAdd_self' (x : QuadForm) : qAdd x x = qZero := by funext a b; exact bxor_self (x a b)

private theorem find?_cons_pos' {α : Type} (p : α → Bool) (x : α) (xs : List α) (h : p x = true) :
    (x :: xs).find? p = some x := by simp [List.find?, h]

private theorem find?_cons_neg' {α : Type} (p : α → Bool) (x : α) (xs : List α) (h : p x = false) :
    (x :: xs).find? p = xs.find? p := by simp [List.find?, h]

def isMulInst : Inst → Bool
  | .mul _ _ _ => true
  | _ => false

noncomputable def traceNonMulQZero (S : Nat) : Mem → List Inst → Nat
  | _, [] => 0
  | mem, inst :: rest =>
    (if isMulInst inst then 0 else readPredCount isQZero S mem (instSrcs inst)) +
    match stepInst mem 0 inst with
    | some (mem', _) => traceNonMulQZero S mem' rest
    | none => 0

noncomputable def traceMulQZero (S : Nat) : Mem → List Inst → Nat
  | _, [] => 0
  | mem, inst :: rest =>
    (if isMulInst inst then readPredCount isQZero S mem (instSrcs inst) else 0) +
    match stepInst mem 0 inst with
    | some (mem', _) => traceMulQZero S mem' rest
    | none => 0

theorem traceQZero_eq_nonMul_add_mul (S : Nat) (ops : List Inst) :
    ∀ mem : Mem,
      traceCount isQZero S mem ops = traceNonMulQZero S mem ops + traceMulQZero S mem ops := by
  induction ops with
  | nil => intro _; rfl
  | cons inst rest ih =>
    intro mem
    simp only [traceCount, traceNonMulQZero, traceMulQZero]
    cases stepInst mem 0 inst with
    | none => cases isMulInst inst <;> simp
    | some mc =>
      rcases mc with ⟨mem', _⟩
      have ihr := ih mem'
      cases isMulInst inst <;> simp <;> omega

theorem readPredCount_mono {P : Poly → Prop} {S1 S2 : Nat} (hle : S1 ≤ S2) (mem : Mem) (srcs : List Nat) :
    readPredCount P S2 mem srcs ≤ readPredCount P S1 mem srcs := by
  unfold readPredCount
  apply sumList_le
  intro s _
  cases memGet mem s with
  | none => exact Nat.le_refl 0
  | some v =>
    dsimp only []
    by_cases h2 : s > S2 ∧ P v
    · rw [b2n_decide_pos h2, b2n_decide_pos (⟨by omega, h2.2⟩ : s > S1 ∧ P v)]
      exact Nat.le_refl 1
    · rw [b2n_decide_neg h2]; omega

theorem traceNonMulQZero_mono {S1 S2 : Nat} (hle : S1 ≤ S2) (ops : List Inst) :
    ∀ mem : Mem, traceNonMulQZero S2 mem ops ≤ traceNonMulQZero S1 mem ops := by
  induction ops with
  | nil => intro _; exact Nat.le_refl 0
  | cons inst rest ih =>
    intro mem
    simp only [traceNonMulQZero]
    have hstep := readPredCount_mono (P := isQZero) hle mem (instSrcs inst)
    cases stepInst mem 0 inst with
    | none =>
      cases isMulInst inst <;> simp
      exact hstep
    | some mc =>
      rcases mc with ⟨mem', _⟩
      have ihr := ih mem'
      cases isMulInst inst <;> simp <;> omega

theorem traceMulQZero_0_and_1_ge_ess (ops : List Inst) :
    ∀ (mem finalMem : Mem) (cost finalCost : Nat) (outLive : List Nat),
      runOps mem cost ops = some (finalMem, finalCost) →
      (∀ a v, memGet mem a = some v → ValidDeg v) →
      traceMulQZero 0 mem ops ≥ 2 * (collectEssMulWedges mem ops outLive).length ∧
      traceMulQZero 1 mem ops ≥ (collectEssMulWedges mem ops outLive).length := by
  induction ops with
  | nil =>
    intro _ _ _ _ _ _ _
    simp [traceMulQZero, collectEssMulWedges]
  | cons inst rest ih =>
    intro mem finalMem cost finalCost outLive hrun hvd
    unfold runOps at hrun
    cases hs : stepInst mem cost inst with
    | none => rw [hs] at hrun; cases hrun
    | some mc =>
      rcases mc with ⟨mem', cost'⟩
      rw [hs] at hrun
      obtain ⟨c0, hs0⟩ := stepInst_zero_of_some hs
      have hvd' := stepInst_preserves_validDeg hvd hs
      obtain ⟨ih0, ih1⟩ := ih mem' finalMem cost' finalCost outLive hrun hvd'
      simp only [traceMulQZero, collectEssMulWedges, hs0]
      cases inst with
      | copy _ _ => simp [isMulInst]; exact ⟨ih0, ih1⟩
      | add _ _ _ => simp [isMulInst]; exact ⟨ih0, ih1⟩
      | sub _ _ _ => simp [isMulInst]; exact ⟨ih0, ih1⟩
      | mul d s1 s2 =>
        obtain ⟨_, hsrcs⟩ := stepInst_srcs_pos hs
        obtain ⟨v1, v2, prod, hm1, hm2, hpm, rfl⟩ := stepInst_mul_inv hs
        simp only [isMulInst, ite_true, hm1, hm2, memGet_memSet_eq]
        by_cases hcond : (decide (d ∈ qLiveBefore rest outLive ∧ qOfPoly prod ≠ qZero) = true)
        · rw [if_pos hcond]
          obtain ⟨_, hqne⟩ := of_decide_eq_true hcond
          obtain ⟨_, _, hqw, hqz_imp⟩ := polyMulChecked_props (hvd s1 v1 hm1) (hvd s2 v2 hm2) hpm
          obtain ⟨hq1z, hq2z⟩ := hqz_imp hqne
          have hs1_ge1 : s1 ≥ 1 := (hsrcs s1 (by simp [instSrcs])).1
          have hs2_ge1 : s2 ≥ 1 := (hsrcs s2 (by simp [instSrcs])).1
          have hs12_ne : s1 ≠ s2 := by
            intro heq; subst heq
            rw [hm1] at hm2; injection hm2 with hveq; subst hveq
            exact hqne (by rw [hqw, wedge_self])
          have hr0 : readPredCount isQZero 0 mem [s1, s2] = 2 := by
            simp only [readPredCount, sumList_cons, sumList_nil, hm1, hm2]
            rw [b2n_decide_pos (⟨by omega, hq1z⟩ : s1 > 0 ∧ isQZero v1),
                b2n_decide_pos (⟨by omega, hq2z⟩ : s2 > 0 ∧ isQZero v2)]
          have hr1 : readPredCount isQZero 1 mem [s1, s2] ≥ 1 := by
            simp only [readPredCount, sumList_cons, sumList_nil, hm1, hm2]
            have hgt1 : s1 > 1 ∨ s2 > 1 := by omega
            rcases hgt1 with h1 | h2
            · rw [b2n_decide_pos (⟨h1, hq1z⟩ : s1 > 1 ∧ isQZero v1)]; omega
            · rw [b2n_decide_pos (⟨h2, hq2z⟩ : s2 > 1 ∧ isQZero v2)]; omega
          simp only [instSrcs, List.length_cons] at *
          exact ⟨by omega, by omega⟩
        · rw [if_neg hcond]
          exact ⟨by omega, by omega⟩

noncomputable def addrQZHits (addr : Nat) (mem : Mem) (srcs : List Nat) : Nat :=
  sumList (fun s =>
    match memGet mem s with
    | some v => b2n (decide (s = addr ∧ isQZero v))
    | none => 0) srcs

noncomputable def traceNonMulQZHits (addr : Nat) : Mem → List Inst → Nat
  | _, [] => 0
  | mem, inst :: rest =>
    (if isMulInst inst then 0 else addrQZHits addr mem (instSrcs inst)) +
    match stepInst mem 0 inst with
    | some (mem', _) => traceNonMulQZHits addr mem' rest
    | none => 0

noncomputable def traceMulQZHits (addr : Nat) : Mem → List Inst → Nat
  | _, [] => 0
  | mem, inst :: rest =>
    (if isMulInst inst then addrQZHits addr mem (instSrcs inst) else 0) +
    match stepInst mem 0 inst with
    | some (mem', _) => traceMulQZHits addr mem' rest
    | none => 0

theorem sumList_addrQZHits_le_readPredCount (S : Nat) (mem : Mem) (srcs : List Nat)
    {addrs : List Nat} (hnd : NoDup addrs) (hgt : ∀ a ∈ addrs, a > S) :
    sumList (fun a => addrQZHits a mem srcs) addrs ≤ readPredCount isQZero S mem srcs := by
  induction srcs with
  | nil =>
    have hz : sumList (fun _ => 0) addrs = 0 := by simp [sumList_const]
    simpa [addrQZHits, readPredCount] using Nat.le_of_eq hz
  | cons s tl ih_srcs =>
    have hsplit : sumList (fun a => addrQZHits a mem (s :: tl)) addrs =
        sumList (fun a => match memGet mem s with | some v => b2n (decide (s = a ∧ isQZero v)) | none => 0) addrs +
        sumList (fun a => addrQZHits a mem tl) addrs := by
      simpa [addrQZHits] using sumList_add
        (fun a => match memGet mem s with | some v => b2n (decide (s = a ∧ isQZero v)) | none => 0)
        (fun a => addrQZHits a mem tl) addrs
    rw [hsplit]
    have hhead : sumList (fun a => match memGet mem s with | some v => b2n (decide (s = a ∧ isQZero v)) | none => 0) addrs ≤
        (match memGet mem s with | some v => b2n (decide (s > S ∧ isQZero v)) | none => 0) := by
      cases memGet mem s with
      | none => simp [sumList_const]
      | some v =>
        dsimp only []
        suffices ∀ (xs : List Nat), NoDup xs → (∀ a ∈ xs, a > S) →
            sumList (fun a => b2n (decide (s = a ∧ isQZero v))) xs ≤ b2n (decide (s > S ∧ isQZero v)) by
          exact this addrs hnd hgt
        intro xs hnd_xs hgt_xs
        induction xs with
        | nil => simp
        | cons x xtl ihx =>
          rcases hnd_xs with ⟨hxnot, hnd_tl⟩
          simp only [sumList_cons]
          by_cases hsx : s = x ∧ isQZero v
          · rcases hsx with ⟨rfl, hqz⟩
            have hxgt : s > S := hgt_xs s (List.Mem.head _)
            rw [b2n_decide_pos (⟨rfl, hqz⟩ : s = s ∧ isQZero v),
                b2n_decide_pos (⟨hxgt, hqz⟩ : s > S ∧ isQZero v)]
            have htl_zero : sumList (fun a => b2n (decide (s = a ∧ isQZero v))) xtl = 0 := by
              suffices ∀ ys : List Nat, s ∉ ys → sumList (fun a => b2n (decide (s = a ∧ isQZero v))) ys = 0 from
                this xtl hxnot
              intro ys hnot
              induction ys with
              | nil => rfl
              | cons y ytl ihy =>
                have hne : s ≠ y := fun he => hnot (by subst he; exact List.Mem.head _)
                have hneg : ¬ (s = y ∧ isQZero v) := fun h => hne h.1
                simp only [sumList_cons, b2n_decide_neg hneg,
                           ihy (fun hm => hnot (List.Mem.tail _ hm))]
            omega
          · rw [b2n_decide_neg hsx]
            have ihr := ihx hnd_tl (fun a ha => hgt_xs a (List.Mem.tail _ ha))
            omega
    have hrhs_eq : readPredCount isQZero S mem (s :: tl) =
        (match memGet mem s with | some v => b2n (decide (s > S ∧ isQZero v)) | none => 0) +
        readPredCount isQZero S mem tl := rfl
    rw [hrhs_eq]
    exact Nat.add_le_add hhead ih_srcs

theorem sumList_nonMulHits_le (S : Nat) (ops : List Inst) {addrs : List Nat}
    (hnd : NoDup addrs) (hgt : ∀ a ∈ addrs, a > S) :
    ∀ mem : Mem,
      sumList (fun a => traceNonMulQZHits a mem ops) addrs ≤ traceNonMulQZero S mem ops := by
  induction ops with
  | nil => intro _; simp [traceNonMulQZHits, traceNonMulQZero, sumList_const]
  | cons inst rest ih =>
    intro mem
    simp only [traceNonMulQZHits, traceNonMulQZero]
    have hstep : sumList (fun a => if isMulInst inst then 0 else addrQZHits a mem (instSrcs inst)) addrs ≤
        (if isMulInst inst then 0 else readPredCount isQZero S mem (instSrcs inst)) := by
      cases isMulInst inst
      · simpa using sumList_addrQZHits_le_readPredCount S mem (instSrcs inst) hnd hgt
      · simp [sumList_const]
    cases stepInst mem 0 inst with
    | none =>
      dsimp only []
      simpa using hstep
    | some mc =>
      rcases mc with ⟨mem', _⟩
      dsimp only []
      rw [sumList_add]
      exact Nat.add_le_add hstep (ih mem')

theorem sumList_mulHits_le (S : Nat) (ops : List Inst) {addrs : List Nat}
    (hnd : NoDup addrs) (hgt : ∀ a ∈ addrs, a > S) :
    ∀ mem : Mem,
      sumList (fun a => traceMulQZHits a mem ops) addrs ≤ traceMulQZero S mem ops := by
  induction ops with
  | nil => intro _; simp [traceMulQZHits, traceMulQZero, sumList_const]
  | cons inst rest ih =>
    intro mem
    simp only [traceMulQZHits, traceMulQZero]
    have hstep : sumList (fun a => if isMulInst inst then addrQZHits a mem (instSrcs inst) else 0) addrs ≤
        (if isMulInst inst then readPredCount isQZero S mem (instSrcs inst) else 0) := by
      cases isMulInst inst
      · simp [sumList_const]
      · simpa using sumList_addrQZHits_le_readPredCount S mem (instSrcs inst) hnd hgt
    cases stepInst mem 0 inst with
    | none =>
      dsimp only []
      simpa using hstep
    | some mc =>
      rcases mc with ⟨mem', _⟩
      dsimp only []
      rw [sumList_add]
      exact Nat.add_le_add hstep (ih mem')

def invU (u : Fin 32) (a_u : Nat) (mem : Mem) : Prop :=
  ∀ b v, memGet mem b = some v → lOfPoly v u = true → b = a_u ∧ isQZero v

theorem memGet_zip_index {ks : List Nat} {vs : List Poly} {b : Nat} {v : Poly}
    (hlen : ks.length = vs.length)
    (hm : memGet (List.zip ks vs) b = some v) :
    ∃ idx, idx < ks.length ∧ nthDef 0 ks idx = b ∧ nthDef [] vs idx = v := by
  unfold memGet at hm
  induction ks generalizing vs with
  | nil => simp at hm
  | cons k ks' ih =>
    cases vs with
    | nil => simp at hlen
    | cons w vs' =>
      simp only [List.length_cons] at hlen
      simp only [List.zip_cons_cons] at hm
      cases hkb : ((k, w).1 == b)
      · rw [find?_cons_neg' _ (k, w) _ hkb] at hm
        obtain ⟨idx', hlt', hk', hv'⟩ := ih (by omega) hm
        exact ⟨idx' + 1, by simp only [List.length_cons]; omega, hk', hv'⟩
      · rw [find?_cons_pos' _ (k, w) _ hkb] at hm
        injection hm with hveq
        subst hveq
        exact ⟨0, by simp, eq_of_beq hkb, rfl⟩

theorem invU_initMem (ks : List Nat) (hlen : ks.length = 32) (u : Fin 32) :
    invU u (nthDef 0 ks u.val) (List.zip ks (symbolicInputs 4)) := by
  intro b v hm hlu
  have hsym_len : (symbolicInputs 4).length = 32 := rfl
  obtain ⟨idx, hidx_lt, hk_eq, hv_eq⟩ := memGet_zip_index (by omega) hm
  rw [hlen] at hidx_lt
  have hlu_eq := lOfPoly_symbolicInputs4 hidx_lt u
  rw [hv_eq] at hlu_eq
  rw [hlu] at hlu_eq
  have hidx_u : idx = u.val := eq_of_beq hlu_eq.symm
  subst hidx_u
  exact ⟨hk_eq.symm, (initMem_validDeg_and_qZero ks b v hm).2⟩

theorem invU_step_preserved {u : Fin 32} {a_u : Nat} {mem mem' : Mem} {cost cost' : Nat} {inst : Inst}
    (hs : stepInst mem cost inst = some (mem', cost'))
    (hvd : ∀ a v, memGet mem a = some v → ValidDeg v)
    (hinv : invU u a_u mem)
    (hno_hit : (if isMulInst inst then 0 else addrQZHits a_u mem (instSrcs inst)) = 0) :
    invU u a_u mem' := by
  intro b v' hm' hlu'
  by_cases hbd : b = instDst inst
  · subst hbd
    cases inst with
    | copy d s =>
      obtain ⟨vs, hm, rfl⟩ := stepInst_copy_inv hs
      simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hm'; subst hm'
      obtain ⟨hs_eq, hqz⟩ := hinv s vs hm hlu'
      have hhit : addrQZHits a_u mem [s] ≥ 1 := by
        dsimp only [addrQZHits, sumList]
        rw [hm]; dsimp only []
        rw [b2n_decide_pos (⟨hs_eq, hqz⟩ : s = a_u ∧ isQZero vs)]
        omega
      change addrQZHits a_u mem [s] = 0 at hno_hit
      omega
    | add d s1 s2 =>
      obtain ⟨v1, v2, hm1, hm2, rfl⟩ := stepInst_add_inv hs
      simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hm'; subst hm'
      rw [lOfPoly_polyAdd] at hlu'
      dsimp only [vAdd] at hlu'
      have hhit : addrQZHits a_u mem [s1, s2] ≥ 1 := by
        dsimp only [addrQZHits, sumList]
        rw [hm1, hm2]; dsimp only []
        by_cases hl1 : lOfPoly v1 u = true
        · obtain ⟨hs1_eq, hqz1⟩ := hinv s1 v1 hm1 hl1
          rw [b2n_decide_pos (⟨hs1_eq, hqz1⟩ : s1 = a_u ∧ isQZero v1)]; omega
        · have hl1f : lOfPoly v1 u = false := by cases hb : lOfPoly v1 u; { rfl }; { exact False.elim (hl1 hb) }
          rw [hl1f, false_bxor] at hlu'
          obtain ⟨hs2_eq, hqz2⟩ := hinv s2 v2 hm2 hlu'
          rw [b2n_decide_pos (⟨hs2_eq, hqz2⟩ : s2 = a_u ∧ isQZero v2)]; omega
      change addrQZHits a_u mem [s1, s2] = 0 at hno_hit
      omega
    | sub d s1 s2 =>
      obtain ⟨v1, v2, hm1, hm2, rfl⟩ := stepInst_sub_inv hs
      simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hm'; subst hm'
      rw [lOfPoly_polySub] at hlu'
      dsimp only [vAdd] at hlu'
      have hhit : addrQZHits a_u mem [s1, s2] ≥ 1 := by
        dsimp only [addrQZHits, sumList]
        rw [hm1, hm2]; dsimp only []
        by_cases hl1 : lOfPoly v1 u = true
        · obtain ⟨hs1_eq, hqz1⟩ := hinv s1 v1 hm1 hl1
          rw [b2n_decide_pos (⟨hs1_eq, hqz1⟩ : s1 = a_u ∧ isQZero v1)]; omega
        · have hl1f : lOfPoly v1 u = false := by cases hb : lOfPoly v1 u; { rfl }; { exact False.elim (hl1 hb) }
          rw [hl1f, false_bxor] at hlu'
          obtain ⟨hs2_eq, hqz2⟩ := hinv s2 v2 hm2 hlu'
          rw [b2n_decide_pos (⟨hs2_eq, hqz2⟩ : s2 = a_u ∧ isQZero v2)]; omega
      change addrQZHits a_u mem [s1, s2] = 0 at hno_hit
      omega
    | mul d s1 s2 =>
      obtain ⟨v1, v2, prod, hm1, hm2, hpm, rfl⟩ := stepInst_mul_inv hs
      simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hm'; subst hm'
      have hlz := (polyMulChecked_props (hvd s1 v1 hm1) (hvd s2 v2 hm2) hpm).2.1
      rw [hlz] at hlu'
      cases hlu'
  · rw [stepInst_other_eq hs hbd] at hm'
    exact hinv b v' hm' hlu'

theorem mulHits_ge_filtered_wedges (u : Fin 32) (a_u : Nat) (ops : List Inst) :
    ∀ (mem finalMem : Mem) (cost finalCost : Nat) (outLive : List Nat),
      runOps mem cost ops = some (finalMem, finalCost) →
      (∀ a v, memGet mem a = some v → ValidDeg v) →
      invU u a_u mem →
      traceNonMulQZHits a_u mem ops = 0 →
      traceMulQZHits a_u mem ops ≥ ((collectEssMulWedges mem ops outLive).filter (hasU u)).length := by
  induction ops with
  | nil =>
    intro _ _ _ _ _ _ _ _ _
    simp [traceMulQZHits, collectEssMulWedges]
  | cons inst rest ih =>
    intro mem finalMem cost finalCost outLive hrun hvd hinv hnm0
    unfold runOps at hrun
    cases hs : stepInst mem cost inst with
    | none => rw [hs] at hrun; cases hrun
    | some mc =>
      rcases mc with ⟨mem', cost'⟩
      rw [hs] at hrun
      obtain ⟨c0, hs0⟩ := stepInst_zero_of_some hs
      have hvd' := stepInst_preserves_validDeg hvd hs
      simp only [traceNonMulQZHits, hs0] at hnm0
      have hstep0 : (if isMulInst inst then 0 else addrQZHits a_u mem (instSrcs inst)) = 0 := by omega
      have hrest0 : traceNonMulQZHits a_u mem' rest = 0 := by omega
      have hinv' := invU_step_preserved hs hvd hinv hstep0
      have ihr := ih mem' finalMem cost' finalCost outLive hrun hvd' hinv' hrest0
      simp only [traceMulQZHits, collectEssMulWedges, hs0]
      cases inst with
      | copy _ _ => simp [isMulInst]; exact ihr
      | add _ _ _ => simp [isMulInst]; exact ihr
      | sub _ _ _ => simp [isMulInst]; exact ihr
      | mul d s1 s2 =>
        obtain ⟨v1, v2, prod, hm1, hm2, _, rfl⟩ := stepInst_mul_inv hs
        simp only [isMulInst, ite_true, hm1, hm2, memGet_memSet_eq]
        by_cases hcond : (decide (d ∈ qLiveBefore rest outLive ∧ qOfPoly prod ≠ qZero) = true)
        · rw [if_pos hcond]
          cases hh : hasU u (lOfPoly v1, lOfPoly v2)
          · rw [filter_cons_neg _ _ _ hh]
            omega
          · rw [filter_cons_pos _ _ _ hh, List.length_cons]
            dsimp [hasU] at hh
            have hhit1 : addrQZHits a_u mem [s1, s2] ≥ 1 := by
              dsimp only [addrQZHits, sumList]
              rw [hm1, hm2]; dsimp only []
              by_cases hl1 : lOfPoly v1 u = true
              · obtain ⟨hs1_eq, hqz1⟩ := hinv s1 v1 hm1 hl1
                rw [b2n_decide_pos (⟨hs1_eq, hqz1⟩ : s1 = a_u ∧ isQZero v1)]; omega
              · have hl1f : lOfPoly v1 u = false := by cases hb : lOfPoly v1 u; { rfl }; { exact False.elim (hl1 hb) }
                rw [hl1f, Bool.false_or] at hh
                obtain ⟨hs2_eq, hqz2⟩ := hinv s2 v2 hm2 hh
                rw [b2n_decide_pos (⟨hs2_eq, hqz2⟩ : s2 = a_u ∧ isQZero v2)]; omega
            dsimp only [instSrcs]
            omega
        · rw [if_neg hcond]
          omega

theorem input_4read_amplification (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hlen_in : p.inputs.length = 32)
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (u : Fin 32) :
    4 ≤ 4 * traceNonMulQZHits (nthDef 0 p.inputs u.val) (List.zip p.inputs (symbolicInputs 4)) p.ops +
        traceMulQZHits (nthDef 0 p.inputs u.val) (List.zip p.inputs (symbolicInputs 4)) p.ops := by
  let initMem := List.zip p.inputs (symbolicInputs 4)
  let a_u := nthDef 0 p.inputs u.val
  change 4 ≤ 4 * traceNonMulQZHits a_u initMem p.ops + traceMulQZHits a_u initMem p.ops
  by_cases hnm : traceNonMulQZHits a_u initMem p.ops = 0
  · have hinv0 : invU u a_u initMem := invU_initMem p.inputs hlen_in u
    have hm_ge := mulHits_ge_filtered_wedges u a_u p.ops initMem finalMem 0 opsCost p.outputs hrun
      (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1) hinv0 hnm
    have hsp := essMulWedges_span_outputs p.ops initMem finalMem 0 opsCost p.outputs [] hrun
      (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1)
      (fun a _ v hm => by
        rw [(initMem_validDeg_and_qZero p.inputs a v hm).2]
        exact inSpan_zero quadXorMod [])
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

theorem filter_gt_len_eq_countGt (S : Nat) (xs : List Nat) :
    (xs.filter (fun a => decide (a > S))).length = countGt S xs := by
  have h1 := length_eq_filter_le_add_countGt S xs
  have h2 := filter_partition_length (fun a => decide (a ≤ S)) (fun a => decide (a > S)) xs (by
    intro x _
    by_cases hx : x ≤ S
    · rw [decide_eq_true hx, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false hx, decide_eq_true (by omega)]; rfl)
  omega

theorem four_nonMul_add_mul_4_ge_112 (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hlen_in : p.inputs.length = 32)
    (hpos_in : ∀ a ∈ p.inputs, a ≥ 1)
    (hnd_in : NoDup p.inputs)
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    112 ≤ 4 * traceNonMulQZero 4 (List.zip p.inputs (symbolicInputs 4)) p.ops +
          traceMulQZero 4 (List.zip p.inputs (symbolicInputs 4)) p.ops := by
  let initMem := List.zip p.inputs (symbolicInputs 4)
  change 112 ≤ 4 * traceNonMulQZero 4 initMem p.ops + traceMulQZero 4 initMem p.ops
  let inGt4 := p.inputs.filter (fun a => decide (a > 4))
  have hnd4 : NoDup inGt4 := noDup_filter _ hnd_in
  have hgt4 : ∀ a ∈ inGt4, a > 4 := fun a ha => of_decide_eq_true (mem_filter_imp _ ha).2
  have hlen4_ge_28 : inGt4.length ≥ 28 := by
    have heq := filter_gt_len_eq_countGt 4 p.inputs
    have hge := countGt_ge_sub 4 p.inputs hpos_in hnd_in
    dsimp [inGt4]; omega
  have hper_addr : ∀ a ∈ inGt4,
      4 ≤ 4 * traceNonMulQZHits a initMem p.ops + traceMulQZHits a initMem p.ops := by
    intro a ha
    have hain : a ∈ p.inputs := (mem_filter_imp _ ha).1
    obtain ⟨idx, hidx, rfl⟩ := exists_nthDef_of_mem 0 p.inputs hain
    rw [hlen_in] at hidx
    exact input_4read_amplification p hlen_in hrun hcol ⟨idx, hidx⟩
  have hsum_ge : sumList (fun _ => 4) inGt4 ≤
      sumList (fun a => 4 * traceNonMulQZHits a initMem p.ops + traceMulQZHits a initMem p.ops) inGt4 :=
    sumList_le _ _ inGt4 hper_addr
  rw [sumList_const 4 inGt4, sumList_add] at hsum_ge
  have h4mul : ∀ xs : List Nat,
      sumList (fun a => 4 * traceNonMulQZHits a initMem p.ops) xs =
      4 * sumList (fun a => traceNonMulQZHits a initMem p.ops) xs := by
    intro xs; induction xs with
    | nil => rfl
    | cons _ tl ih => simp only [sumList_cons, ih]; omega
  rw [h4mul] at hsum_ge
  have hub_nm := sumList_nonMulHits_le 4 p.ops hnd4 hgt4 initMem
  have hub_m := sumList_mulHits_le 4 p.ops hnd4 hgt4 initMem
  omega

theorem qZero_tiers_sum_ge_220 (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hlen_in : p.inputs.length = 32)
    (hpos_in : ∀ a ∈ p.inputs, a ≥ 1)
    (hnd_in : NoDup p.inputs)
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    traceCount isQZero 0 (List.zip p.inputs (symbolicInputs 4)) p.ops +
    traceCount isQZero 1 (List.zip p.inputs (symbolicInputs 4)) p.ops +
    traceCount isQZero 4 (List.zip p.inputs (symbolicInputs 4)) p.ops +
    traceCount isQZero 9 (List.zip p.inputs (symbolicInputs 4)) p.ops +
    traceCount isQZero 16 (List.zip p.inputs (symbolicInputs 4)) p.ops +
    traceCount isQZero 25 (List.zip p.inputs (symbolicInputs 4)) p.ops ≥ 220 := by
  let initMem := List.zip p.inputs (symbolicInputs 4)
  have hsp0 := traceQZero_eq_nonMul_add_mul 0 p.ops initMem
  have hsp1 := traceQZero_eq_nonMul_add_mul 1 p.ops initMem
  have hsp4 := traceQZero_eq_nonMul_add_mul 4 p.ops initMem
  have hnm04 := traceNonMulQZero_mono (show 0 ≤ 4 by omega) p.ops initMem
  have hnm14 := traceNonMulQZero_mono (show 1 ≤ 4 by omega) p.ops initMem
  have h30 := essMulWedges_len_ge_30 p hrun hcol
  obtain ⟨hm0, hm1⟩ := traceMulQZero_0_and_1_ge_ess p.ops initMem finalMem 0 opsCost p.outputs hrun
    (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1)
  have h112 : 112 ≤ 4 * traceNonMulQZero 4 initMem p.ops + traceMulQZero 4 initMem p.ops :=
    four_nonMul_add_mul_4_ge_112 p hlen_in hpos_in hnd_in hrun hcol
  have hqz9 := traceQZeroAbove_ge_sub 9 p hrun hcol
  have hqz16 := traceQZeroAbove_ge_sub 16 p hrun hcol
  have hqz25 := traceQZeroAbove_ge_sub 25 p hrun hcol
  dsimp only [initMem] at *
  omega

/-! ### Part B: Memory-Aware `stepQLiveExact` & Joint Telescoping (`traceCount isQNonZero 1 ≥ 31`) -/

noncomputable def qnzSrcs (mem : Mem) (srcs : List Nat) : List Nat :=
  srcs.filter (fun s =>
    match memGet mem s with
    | some v => decide (isQNonZero v)
    | none => false)

noncomputable def stepQLiveExact (mem mem' : Mem) (inst : Inst) (liveAfter : List Nat) : List Nat :=
  let d := instDst inst
  let rem := liveAfter.filter (fun a => decide (a ≠ d))
  match inst with
  | .mul _ _ _ => rem
  | _ =>
    if decide (d ∈ liveAfter) then
      match memGet mem' d with
      | some vd => if decide (isQZero vd) then rem else qnzSrcs mem (instSrcs inst) ++ rem
      | none => rem
    else liveAfter

noncomputable def qLiveExactBefore : Mem → List Inst → List Nat → List Nat
  | _, [], outLive => outLive
  | mem, inst :: rest, outLive =>
    match stepInst mem 0 inst with
    | none => []
    | some (mem', _) => stepQLiveExact mem mem' inst (qLiveExactBefore mem' rest outLive)

noncomputable def collectEssMulWedgesExact : Mem → List Inst → List Nat → List (LinVec × LinVec)
  | _, [], _ => []
  | mem, inst :: rest, outLive =>
    match stepInst mem 0 inst with
    | none => []
    | some (mem', _) =>
      let liveAfter := qLiveExactBefore mem' rest outLive
      let tail := collectEssMulWedgesExact mem' rest outLive
      match inst with
      | .mul d s1 s2 =>
        match memGet mem s1, memGet mem s2, memGet mem' d with
        | some v1, some v2, some prod =>
          if decide (d ∈ liveAfter ∧ qOfPoly prod ≠ qZero) then
            (lOfPoly v1, lOfPoly v2) :: tail
          else tail
        | _, _, _ => tail
      | _ => tail

theorem mem_stepQLiveExact_of_ne (mem mem' : Mem) (inst : Inst) {liveAfter : List Nat} {a : Nat}
    (ha : a ∈ liveAfter) (hne : a ≠ instDst inst) :
    a ∈ stepQLiveExact mem mem' inst liveAfter := by
  let d := instDst inst
  have hrem : a ∈ liveAfter.filter (fun x => decide (x ≠ d)) :=
    mem_filter_of _ ha (decide_eq_true hne)
  unfold stepQLiveExact
  change a ∈ match inst with
    | .mul _ _ _ => liveAfter.filter (fun x => decide (x ≠ d))
    | _ =>
      if decide (d ∈ liveAfter) then
        match memGet mem' d with
        | some vd => if decide (isQZero vd) then liveAfter.filter (fun x => decide (x ≠ d))
                     else qnzSrcs mem (instSrcs inst) ++ liveAfter.filter (fun x => decide (x ≠ d))
        | none => liveAfter.filter (fun x => decide (x ≠ d))
      else liveAfter
  cases inst with
  | mul _ _ _ => exact hrem
  | copy _ _ | add _ _ _ | sub _ _ _ =>
    dsimp only []
    by_cases hd : (decide (d ∈ liveAfter) = true)
    · rw [if_pos hd]
      cases memGet mem' d with
      | none => exact hrem
      | some vd =>
        dsimp only []
        by_cases hqz : (decide (isQZero vd) = true)
        · rw [if_pos hqz]; exact hrem
        · rw [if_neg hqz]; exact List.mem_append_right _ hrem
    · rw [if_neg hd]; exact ha

theorem mem_stepQLiveExact_qnz (mem mem' : Mem) (inst : Inst) {liveAfter : List Nat} {s : Nat} {vd : Poly}
    (hnm : isMulInst inst = false)
    (hd_in : instDst inst ∈ liveAfter)
    (hmd : memGet mem' (instDst inst) = some vd)
    (hnqz : ¬ isQZero vd)
    (hs_in : s ∈ qnzSrcs mem (instSrcs inst)) :
    s ∈ stepQLiveExact mem mem' inst liveAfter := by
  let d := instDst inst
  unfold stepQLiveExact
  change s ∈ match inst with
    | .mul _ _ _ => liveAfter.filter (fun x => decide (x ≠ d))
    | _ =>
      if decide (d ∈ liveAfter) then
        match memGet mem' d with
        | some vd => if decide (isQZero vd) then liveAfter.filter (fun x => decide (x ≠ d))
                     else qnzSrcs mem (instSrcs inst) ++ liveAfter.filter (fun x => decide (x ≠ d))
        | none => liveAfter.filter (fun x => decide (x ≠ d))
      else liveAfter
  cases inst with
  | mul _ _ _ => cases hnm
  | copy _ _ | add _ _ _ | sub _ _ _ =>
    dsimp only []
    cases hd : decide (d ∈ liveAfter)
    · exact False.elim (of_decide_eq_false hd hd_in)
    · rw [if_pos rfl, hmd]
      dsimp only []
      cases hq : decide (isQZero vd)
      · rw [if_neg (by decide)]; exact List.mem_append_left _ hs_in
      · exact False.elim (hnqz (of_decide_eq_true hq))

theorem essMulWedgesExact_span_outputs (ops : List Inst) :
    ∀ (mem finalMem : Mem) (cost finalCost : Nat)
      (outLive : List Nat) (initWedges : List (LinVec × LinVec)),
      runOps mem cost ops = some (finalMem, finalCost) →
      (∀ a v, memGet mem a = some v → ValidDeg v) →
      (∀ a ∈ qLiveExactBefore mem ops outLive, ∀ v, memGet mem a = some v →
        InSpan quadXorMod (initWedges.map (fun uv => wedge uv.1 uv.2)) (qOfPoly v)) →
      ∀ a ∈ outLive, ∀ v, memGet finalMem a = some v →
        InSpan quadXorMod ((initWedges ++ collectEssMulWedgesExact mem ops outLive).map (fun uv => wedge uv.1 uv.2))
          (qOfPoly v) := by
  induction ops with
  | nil =>
    intro mem finalMem _ _ outLive initWedges hrun _ hlive
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, _⟩
    simpa [qLiveExactBefore, collectEssMulWedgesExact] using hlive
  | cons inst rest ih =>
    intro mem finalMem cost finalCost outLive initWedges hrun hvd hlive
    unfold runOps at hrun
    cases hs : stepInst mem cost inst with
    | none => rw [hs] at hrun; cases hrun
    | some mc =>
      rcases mc with ⟨mem', cost'⟩
      rw [hs] at hrun
      obtain ⟨c0, hs0⟩ := stepInst_zero_of_some hs
      have hvd' := stepInst_preserves_validDeg hvd hs
      let liveAfter := qLiveExactBefore mem' rest outLive
      let stepWedges : List (LinVec × LinVec) :=
        match inst with
        | .mul d s1 s2 =>
          match memGet mem s1, memGet mem s2, memGet mem' d with
          | some v1, some v2, some prod =>
            if decide (d ∈ liveAfter ∧ qOfPoly prod ≠ qZero) then [(lOfPoly v1, lOfPoly v2)] else []
          | _, _, _ => []
        | _ => []
      have hcoll_eq : collectEssMulWedgesExact mem (inst :: rest) outLive =
          stepWedges ++ collectEssMulWedgesExact mem' rest outLive := by
        simp only [collectEssMulWedgesExact, hs0]
        cases inst with
        | copy _ _ => rfl
        | add _ _ _ => rfl
        | sub _ _ _ => rfl
        | mul d s1 s2 =>
          dsimp [stepWedges]
          cases memGet mem s1 with
          | none => simp
          | some v1 =>
            cases memGet mem s2 with
            | none => simp
            | some v2 =>
              cases memGet mem' d with
              | none => simp
              | some prod =>
                dsimp only [liveAfter]
                by_cases hc : (decide (d ∈ qLiveExactBefore mem' rest outLive ∧ qOfPoly prod ≠ qZero) = true)
                · rw [if_pos hc, if_pos hc]; rfl
                · rw [if_neg hc, if_neg hc]; rfl
      have hlive_b : ∀ a ∈ stepQLiveExact mem mem' inst liveAfter, ∀ v, memGet mem a = some v →
          InSpan quadXorMod (initWedges.map (fun uv => wedge uv.1 uv.2)) (qOfPoly v) := by
        simpa [qLiveExactBefore, hs0] using hlive
      have hnext : ∀ a ∈ liveAfter, ∀ v, memGet mem' a = some v →
          InSpan quadXorMod ((initWedges ++ stepWedges).map (fun uv => wedge uv.1 uv.2)) (qOfPoly v) := by
        intro a ha v hm'
        have hmono : ∀ {q : QuadForm},
            InSpan quadXorMod (initWedges.map (fun uv => wedge uv.1 uv.2)) q →
            InSpan quadXorMod ((initWedges ++ stepWedges).map (fun uv => wedge uv.1 uv.2)) q := by
          intro q hq
          exact inSpan_mono quadXorMod _
            (fun g hg => inSpan_mem quadXorMod _ (by rw [List.map_append]; exact List.mem_append_left _ hg)) hq
        by_cases had : a = instDst inst
        · subst had
          cases inst with
          | copy dst src =>
            obtain ⟨vs, hm, hmem_eq⟩ := stepInst_copy_inv hs
            have hmd : memGet mem' dst = some vs := by rw [hmem_eq]; exact memGet_memSet_eq _ _ _
            simp only [instDst] at ha hm'
            rw [hmd] at hm'; injection hm' with hveq; subst hveq
            by_cases hqz : isQZero vs
            · rw [hqz]; exact inSpan_zero quadXorMod _
            · apply hmono
              refine hlive_b src (mem_stepQLiveExact_qnz mem mem' (.copy dst src) rfl ha hmd hqz ?_) vs hm
              exact mem_filter_of _ (List.Mem.head _) (by rw [hm]; exact decide_eq_true hqz)
          | add dst s1 s2 =>
            obtain ⟨v1, v2, hm1, hm2, hmem_eq⟩ := stepInst_add_inv hs
            have hmd : memGet mem' dst = some (polyAdd v1 v2) := by rw [hmem_eq]; exact memGet_memSet_eq _ _ _
            simp only [instDst] at ha hm'
            rw [hmd] at hm'; injection hm' with hveq; subst hveq
            by_cases hqz : isQZero (polyAdd v1 v2)
            · rw [hqz]; exact inSpan_zero quadXorMod _
            · rw [qOfPoly_polyAdd]
              apply inSpan_add quadXorMod
              · by_cases hq1 : isQZero v1
                · rw [hq1]; exact inSpan_zero quadXorMod _
                · apply hmono
                  refine hlive_b s1 (mem_stepQLiveExact_qnz mem mem' (.add dst s1 s2) rfl ha hmd hqz ?_) v1 hm1
                  exact mem_filter_of _ (List.Mem.head _) (by rw [hm1]; exact decide_eq_true hq1)
              · by_cases hq2 : isQZero v2
                · rw [hq2]; exact inSpan_zero quadXorMod _
                · apply hmono
                  refine hlive_b s2 (mem_stepQLiveExact_qnz mem mem' (.add dst s1 s2) rfl ha hmd hqz ?_) v2 hm2
                  exact mem_filter_of _ (List.Mem.tail _ (List.Mem.head _)) (by rw [hm2]; exact decide_eq_true hq2)
          | sub dst s1 s2 =>
            obtain ⟨v1, v2, hm1, hm2, hmem_eq⟩ := stepInst_sub_inv hs
            have hmd : memGet mem' dst = some (polySub v1 v2) := by rw [hmem_eq]; exact memGet_memSet_eq _ _ _
            simp only [instDst] at ha hm'
            rw [hmd] at hm'; injection hm' with hveq; subst hveq
            by_cases hqz : isQZero (polySub v1 v2)
            · rw [hqz]; exact inSpan_zero quadXorMod _
            · rw [qOfPoly_polySub]
              apply inSpan_add quadXorMod
              · by_cases hq1 : isQZero v1
                · rw [hq1]; exact inSpan_zero quadXorMod _
                · apply hmono
                  refine hlive_b s1 (mem_stepQLiveExact_qnz mem mem' (.sub dst s1 s2) rfl ha hmd hqz ?_) v1 hm1
                  exact mem_filter_of _ (List.Mem.head _) (by rw [hm1]; exact decide_eq_true hq1)
              · by_cases hq2 : isQZero v2
                · rw [hq2]; exact inSpan_zero quadXorMod _
                · apply hmono
                  refine hlive_b s2 (mem_stepQLiveExact_qnz mem mem' (.sub dst s1 s2) rfl ha hmd hqz ?_) v2 hm2
                  exact mem_filter_of _ (List.Mem.tail _ (List.Mem.head _)) (by rw [hm2]; exact decide_eq_true hq2)
          | mul dst s1 s2 =>
            obtain ⟨v1, v2, prod, hm1, hm2, hpm, hmem_eq⟩ := stepInst_mul_inv hs
            have hmd : memGet mem' dst = some prod := by rw [hmem_eq]; exact memGet_memSet_eq _ _ _
            obtain ⟨_, _, hqw, _⟩ := polyMulChecked_props (hvd s1 v1 hm1) (hvd s2 v2 hm2) hpm
            simp only [instDst] at ha hm'
            rw [hmd] at hm'; injection hm' with hveq; subst hveq
            by_cases hqz : qOfPoly prod = qZero
            · rw [hqz]; exact inSpan_zero quadXorMod _
            · have hcond : (decide (dst ∈ liveAfter ∧ qOfPoly prod ≠ qZero) = true) :=
                decide_eq_true ⟨ha, hqz⟩
              have hsw : stepWedges = [(lOfPoly v1, lOfPoly v2)] := by
                dsimp only [stepWedges]
                rw [hm1, hm2, hmd]
                dsimp only []
                rw [if_pos hcond]
              rw [hsw, hqw]
              apply inSpan_mem quadXorMod
              rw [List.map_append]; apply List.mem_append_right; simp
        · rw [stepInst_other_eq hs had] at hm'
          exact hmono (hlive_b a (mem_stepQLiveExact_of_ne mem mem' inst ha had) v hm')
      have ihr := ih mem' finalMem cost' finalCost outLive (initWedges ++ stepWedges) hrun hvd' hnext
      rw [hcoll_eq, ← List.append_assoc]
      exact ihr

theorem essMulWedgesExact_len_ge_30 (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    (collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs).length ≥ 30 := by
  let initMem := List.zip p.inputs (symbolicInputs 4)
  have hsp := essMulWedgesExact_span_outputs p.ops initMem finalMem 0 opsCost p.outputs [] hrun
    (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1)
    (fun a _ v hm => by
      rw [(initMem_validDeg_and_qZero p.inputs a v hm).2]
      exact inSpan_zero quadXorMod [])
  simp only [List.nil_append] at hsp
  obtain ⟨hlen_out, _, hnth_out⟩ := collectOutputs_props p.outputs hcol
  rw [expectedMatmulOutputs4_len] at hlen_out
  apply wedges_len_ge_30
  intro i j
  let idx := 4 * i.val + j.val
  have hidx : idx < p.outputs.length := by rw [hlen_out]; omega
  rw [← qOfPoly_expected i j]
  exact hsp (nthDef 0 p.outputs idx) (nthDef_mem 0 p.outputs idx hidx) _ (hnth_out idx hidx)

/-- Single-source replacement bound on `lowPot`: if `liveBefore = s :: rem` with `d ∈ liveAfter`
    and `isLowQ vs → isLowQ vd`, then `lowPot mem liveBefore ≤ lowPot mem' liveAfter` (zero cost!). -/
theorem single_src_lowPot_le (mem mem' : Mem) (d s : Nat) (vs vd : Poly) (liveAfter : List Nat)
    (hd_in : d ∈ liveAfter)
    (hms : memGet mem s = some vs)
    (hmd : memGet mem' d = some vd)
    (hother : ∀ a, a ≠ d → memGet mem' a = memGet mem a)
    (hlow_imp : isLowQ vs → isLowQ vd) :
    lowPot mem (s :: liveAfter.filter (fun a => decide (a ≠ d))) ≤ lowPot mem' liveAfter := by
  let rem := liveAfter.filter (fun a => decide (a ≠ d))
  let L_before := (dedupNat (s :: rem)).filter (fun a => decide (isLowCell mem a))
  let L_after := (dedupNat liveAfter).filter (fun a => decide (isLowCell mem' a))
  have hnd_before : NoDup L_before := noDup_filter _ (noDup_dedupNat _)
  have hnd_after : NoDup L_after := noDup_filter _ (noDup_dedupNat _)
  have hrem_in_after : ∀ a ∈ rem, isLowCell mem a → a ∈ L_after ∧ a ≠ d := by
    intro a harem hlow_a
    obtain ⟨halive, hane⟩ := mem_filter_imp _ harem
    have had : a ≠ d := of_decide_eq_true hane
    have hlow_a' : isLowCell mem' a := by unfold isLowCell at hlow_a ⊢; rw [hother a had]; exact hlow_a
    exact ⟨mem_filter_of _ ((mem_dedupNat liveAfter).mpr halive) (decide_eq_true hlow_a'), had⟩
  change L_before.length ≤ L_after.length
  by_cases hls : isLowQ vs
  · have hd_low : isLowCell mem' d := ⟨vd, hmd, hlow_imp hls⟩
    have hd_in_after : d ∈ L_after :=
      mem_filter_of _ ((mem_dedupNat liveAfter).mpr hd_in) (decide_eq_true hd_low)
    let L_after_rem := L_after.filter (fun a => decide (a ≠ d))
    have hle1 : L_before.length ≤ (s :: L_after_rem).length := by
      apply noDup_sublist_le 0 hnd_before
      intro a ha
      obtain ⟨hadup, hlow_b⟩ := mem_filter_imp _ ha
      rw [mem_dedupNat] at hadup
      cases hadup with
      | head => exact List.Mem.head _
      | tail _ harem =>
        obtain ⟨hin, had⟩ := hrem_in_after a harem (of_decide_eq_true hlow_b)
        exact List.Mem.tail _ (mem_filter_of _ hin (decide_eq_true had))
    have hnd_cons : NoDup (d :: L_after_rem) := by
      refine ⟨?_, noDup_filter _ hnd_after⟩
      intro hm
      exact (of_decide_eq_true (mem_filter_imp _ hm).2) rfl
    have hle2 : (d :: L_after_rem).length ≤ L_after.length := by
      apply noDup_sublist_le 0 hnd_cons
      intro x hx
      cases hx with
      | head => exact hd_in_after
      | tail _ hxr => exact (mem_filter_imp _ hxr).1
    simp only [List.length_cons] at hle1 hle2
    omega
  · apply noDup_sublist_le 0 hnd_before
    intro a ha
    obtain ⟨hadup, hlow_b⟩ := mem_filter_imp _ ha
    rw [mem_dedupNat] at hadup
    have hlow_a : isLowCell mem a := of_decide_eq_true hlow_b
    cases hadup with
    | head =>
      obtain ⟨w, hw, hlw⟩ := hlow_a
      rw [hms] at hw; injection hw with hweq; subst hweq
      exact False.elim (hls hlw)
    | tail _ harem => exact (hrem_in_after a harem hlow_a).1

/-- Unified single-step telescoping inequality for BOTH `.add` and `.sub` under `stepQLiveExact`. -/
theorem add_sub_exact_step (mem mem' : Mem) (d s1 s2 : Nat) (v1 v2 vd : Poly)
    (liveAfter : List Nat) (seen : List QuadForm)
    (hs1_pos : s1 ≥ 1) (hs2_pos : s2 ≥ 1)
    (hm1 : memGet mem s1 = some v1) (hm2 : memGet mem s2 = some v2) (hmd : memGet mem' d = some vd)
    (hother : ∀ a, a ≠ d → memGet mem' a = memGet mem a)
    (hq_eq : qOfPoly vd = qAdd (qOfPoly v1) (qOfPoly v2))
    (hseen : ∀ a v, memGet mem a = some v → isH3 (qOfPoly v) → qOfPoly v ∈ seen) :
    lowPot mem
      (if decide (d ∈ liveAfter) then
         if decide (isQZero vd) then liveAfter.filter (fun a => decide (a ≠ d))
         else qnzSrcs mem [s1, s2] ++ liveAfter.filter (fun a => decide (a ≠ d))
       else liveAfter) +
      (if decide (isH3 (qOfPoly vd) ∧ qOfPoly vd ∉ seen) then
         recHighCost ⟨qOfPoly vd, qOfPoly v1, qOfPoly v2⟩
       else 0) ≤
      lowPot mem' liveAfter + 2 * readPredCount isQNonZero 1 mem [s1, s2] := by
  let rem := liveAfter.filter (fun a => decide (a ≠ d))
  let L_after := (dedupNat liveAfter).filter (fun a => decide (isLowCell mem' a))
  have hpot_after : lowPot mem' liveAfter = L_after.length := rfl
  have hrem_in_after : ∀ a ∈ rem, isLowCell mem a → a ∈ L_after := by
    intro a harem hlow_a
    obtain ⟨halive, hane⟩ := mem_filter_imp _ harem
    have had : a ≠ d := of_decide_eq_true hane
    have hlow_a' : isLowCell mem' a := by unfold isLowCell at hlow_a ⊢; rw [hother a had]; exact hlow_a
    exact mem_filter_of _ ((mem_dedupNat liveAfter).mpr halive) (decide_eq_true hlow_a')
  have hdead_le : ¬ (d ∈ liveAfter) → lowPot mem liveAfter ≤ L_after.length := by
    intro hd_nin
    let L_b := (dedupNat liveAfter).filter (fun a => decide (isLowCell mem a))
    apply noDup_sublist_le 0 (noDup_filter _ (noDup_dedupNat _)) (xs := L_b)
    intro a ha
    obtain ⟨hadup, hlow_b⟩ := mem_filter_imp _ ha
    have halive : a ∈ liveAfter := (mem_dedupNat liveAfter).mp hadup
    have had : a ≠ d := fun he => hd_nin (by subst he; exact halive)
    have hlow_a : isLowCell mem a := of_decide_eq_true hlow_b
    have hlow_a' : isLowCell mem' a := by unfold isLowCell at hlow_a ⊢; rw [hother a had]; exact hlow_a
    exact mem_filter_of _ hadup (decide_eq_true hlow_a')
  have hrem_le : lowPot mem rem ≤ L_after.length := by
    let L_b := (dedupNat rem).filter (fun a => decide (isLowCell mem a))
    apply noDup_sublist_le 0 (noDup_filter _ (noDup_dedupNat _)) (xs := L_b)
    intro a ha
    obtain ⟨hadup, hlow_b⟩ := mem_filter_imp _ ha
    exact hrem_in_after a ((mem_dedupNat rem).mp hadup) (of_decide_eq_true hlow_b)
  let q := qOfPoly vd
  change lowPot mem (if decide (d ∈ liveAfter) then if decide (isQZero vd) then rem else qnzSrcs mem [s1, s2] ++ rem else liveAfter) +
      (if decide (isH3 q ∧ q ∉ seen) then recHighCost ⟨q, qOfPoly v1, qOfPoly v2⟩ else 0) ≤
    L_after.length + 2 * readPredCount isQNonZero 1 mem [s1, s2]
  by_cases hnew : isH3 q ∧ q ∉ seen
  · have hd_new : (decide (isH3 q ∧ q ∉ seen) = true) := decide_eq_true hnew
    rw [if_pos hd_new]
    have hq1_ne : isQNonZero v1 := by
      intro hz
      have hq2 : q = qOfPoly v2 := by dsimp [q]; rw [hq_eq, hz, zero_qAdd']
      exact hnew.2 (by rw [hq2]; exact hseen s2 v2 hm2 (by rw [← hq2]; exact hnew.1))
    have hq2_ne : isQNonZero v2 := by
      intro hz
      have hq1 : q = qOfPoly v1 := by dsimp [q]; rw [hq_eq, hz, qAdd_zero']
      exact hnew.2 (by rw [hq1]; exact hseen s1 v1 hm1 (by rw [← hq1]; exact hnew.1))
    have hs12_ne : s1 ≠ s2 := by
      intro heq; subst heq; rw [hm1] at hm2; injection hm2 with hveq; subst hveq
      have hqz : q = qZero := by dsimp [q]; rw [hq_eq, qAdd_self']
      exact hnew.1 (by rw [hqz]; exact imDimLe_mono (by omega) imDimLe_zero)
    have hqnz1 : readPredCount isQNonZero 1 mem [s1, s2] ≥ 1 := by
      dsimp only [readPredCount, sumList]
      rw [hm1, hm2]; dsimp only []
      have hgt1 : s1 > 1 ∨ s2 > 1 := by omega
      rcases hgt1 with h1 | h2
      · rw [b2n_decide_pos (⟨h1, hq1_ne⟩ : s1 > 1 ∧ isQNonZero v1)]; omega
      · rw [b2n_decide_pos (⟨h2, hq2_ne⟩ : s2 > 1 ∧ isQNonZero v2)]; omega
    let fLow : Nat → Bool := fun x => decide (isLowCell mem x)
    let lowSrcs := [s1, s2].filter fLow
    have hlow_plus_high_le_2 : lowSrcs.length + recHighCost ⟨q, qOfPoly v1, qOfPoly v2⟩ ≤ 2 := by
      have hc_disj : ∀ (s : Nat) (v : Poly), memGet mem s = some v →
          b2n (fLow s) + b2n (decide (isH3 (qOfPoly v))) ≤ 1 := by
        intro s v hmv
        dsimp only [fLow]
        by_cases hlc : isLowCell mem s
        · have hlc_copy := hlc
          obtain ⟨w, hw, _, hd2⟩ := hlc_copy
          rw [hmv] at hw; injection hw with hweq; subst hweq
          have hnh3 : ¬ isH3 (qOfPoly v) := fun hh3 => hh3 hd2
          rw [b2n_decide_pos hlc, b2n_decide_neg hnh3]; omega
        · rw [b2n_decide_neg hlc]
          have := b2n_le_one (decide (isH3 (qOfPoly v))); omega
      have hd1 := hc_disj s1 v1 hm1
      have hd2 := hc_disj s2 v2 hm2
      have hls_len : lowSrcs.length = b2n (fLow s1) + b2n (fLow s2) := by
        dsimp only [lowSrcs]
        cases hc1 : fLow s1 <;> cases hc2 : fLow s2
        · rw [filter_cons_neg fLow s1 [s2] hc1, filter_cons_neg fLow s2 [] hc2]; rfl
        · rw [filter_cons_neg fLow s1 [s2] hc1, filter_cons_pos fLow s2 [] hc2]; rfl
        · rw [filter_cons_pos fLow s1 [s2] hc1, filter_cons_neg fLow s2 [] hc2]; rfl
        · rw [filter_cons_pos fLow s1 [s2] hc1, filter_cons_pos fLow s2 [] hc2]; rfl
      unfold recHighCost
      dsimp only []
      omega
    by_cases hd_in : d ∈ liveAfter
    · rw [if_pos (decide_eq_true hd_in)]
      have hnqz : ¬ isQZero vd := fun hz => hnew.1 (by dsimp [q]; rw [hz]; exact imDimLe_mono (by omega) imDimLe_zero)
      have hd_nqz : ¬ (decide (isQZero vd) = true) := by rw [decide_eq_false hnqz]; simp
      rw [if_neg hd_nqz]
      let lb := qnzSrcs mem [s1, s2] ++ rem
      let L_b := (dedupNat lb).filter (fun a => decide (isLowCell mem a))
      have hle_lb : L_b.length ≤ (lowSrcs ++ L_after).length := by
        apply noDup_sublist_le 0 (noDup_filter _ (noDup_dedupNat _))
        intro a ha
        obtain ⟨hadup, hlow_b⟩ := mem_filter_imp _ ha
        have hlow_a : isLowCell mem a := of_decide_eq_true hlow_b
        rcases List.mem_append.mp ((mem_dedupNat lb).mp hadup) with hsrc | harem
        · exact List.mem_append_left _ (mem_filter_of fLow (mem_filter_imp _ hsrc).1 hlow_b)
        · exact List.mem_append_right _ (hrem_in_after a harem hlow_a)
      rw [List.length_append] at hle_lb
      have hpot_b : lowPot mem lb = L_b.length := rfl
      rw [hpot_b]
      omega
    · have hd_nin : ¬ (decide (d ∈ liveAfter) = true) := by rw [decide_eq_false hd_in]; simp
      rw [if_neg hd_nin]
      have hle := hdead_le hd_in
      omega
  · have hd_new : ¬ (decide (isH3 q ∧ q ∉ seen) = true) := by rw [decide_eq_false hnew]; simp
    rw [if_neg hd_new]
    by_cases hd_in : d ∈ liveAfter
    · rw [if_pos (decide_eq_true hd_in)]
      by_cases hqz : isQZero vd
      · rw [if_pos (decide_eq_true hqz)]
        omega
      · have hd_nqz : ¬ (decide (isQZero vd) = true) := by rw [decide_eq_false hqz]; simp
        rw [if_neg hd_nqz]
        by_cases hq1 : isQZero v1
        · by_cases hq2 : isQZero v2
          · exfalso; apply hqz; unfold isQZero; rw [hq_eq, hq1, hq2, zero_qAdd']
          · have hqnz_eq : qnzSrcs mem [s1, s2] = [s2] := by
              unfold qnzSrcs
              have hf1 : (match memGet mem s1 with | some v => decide (isQNonZero v) | none => false) = false := by
                rw [hm1]; exact decide_eq_false (fun h => h hq1)
              have ht2 : (match memGet mem s2 with | some v => decide (isQNonZero v) | none => false) = true := by
                rw [hm2]; exact decide_eq_true hq2
              rw [filter_cons_neg _ s1 [s2] hf1, filter_cons_pos _ s2 [] ht2]; rfl
            rw [hqnz_eq]
            have hq_v2 : qOfPoly vd = qOfPoly v2 := by rw [hq_eq, hq1, zero_qAdd']
            have hle := single_src_lowPot_le mem mem' d s2 v2 vd liveAfter hd_in hm2 hmd hother
              (fun ⟨hne, hd2⟩ => ⟨by rw [hq_v2]; exact hne, by rw [hq_v2]; exact hd2⟩)
            rw [hpot_after] at hle
            dsimp only [List.cons_append, List.nil_append]
            exact Nat.le_trans (by dsimp only [rem]; omega) (Nat.le_add_right _ _)
        · by_cases hq2 : isQZero v2
          · have hqnz_eq : qnzSrcs mem [s1, s2] = [s1] := by
              unfold qnzSrcs
              have ht1 : (match memGet mem s1 with | some v => decide (isQNonZero v) | none => false) = true := by
                rw [hm1]; exact decide_eq_true hq1
              have hf2 : (match memGet mem s2 with | some v => decide (isQNonZero v) | none => false) = false := by
                rw [hm2]; exact decide_eq_false (fun h => h hq2)
              rw [filter_cons_pos _ s1 [s2] ht1, filter_cons_neg _ s2 [] hf2]; rfl
            rw [hqnz_eq]
            have hq_v1 : qOfPoly vd = qOfPoly v1 := by rw [hq_eq, hq2, qAdd_zero']
            have hle := single_src_lowPot_le mem mem' d s1 v1 vd liveAfter hd_in hm1 hmd hother
              (fun ⟨hne, hd2⟩ => ⟨by rw [hq_v1]; exact hne, by rw [hq_v1]; exact hd2⟩)
            rw [hpot_after] at hle
            dsimp only [List.cons_append, List.nil_append]
            exact Nat.le_trans (by dsimp only [rem]; omega) (Nat.le_add_right _ _)
          · have hs12_ne : s1 ≠ s2 := by
              intro heq; subst heq; rw [hm1] at hm2; injection hm2 with hveq; subst hveq
              exact hqz (by unfold isQZero; rw [hq_eq, qAdd_self'])
            have hqnz1 : readPredCount isQNonZero 1 mem [s1, s2] ≥ 1 := by
              dsimp only [readPredCount, sumList]
              rw [hm1, hm2]; dsimp only []
              have hgt1 : s1 > 1 ∨ s2 > 1 := by omega
              rcases hgt1 with h1 | h2
              · rw [b2n_decide_pos (⟨h1, hq1⟩ : s1 > 1 ∧ isQNonZero v1)]; omega
              · rw [b2n_decide_pos (⟨h2, hq2⟩ : s2 > 1 ∧ isQNonZero v2)]; omega
            let lb := qnzSrcs mem [s1, s2] ++ rem
            let L_b := (dedupNat lb).filter (fun a => decide (isLowCell mem a))
            have hle_lb : L_b.length ≤ ([s1, s2] ++ L_after).length := by
              apply noDup_sublist_le 0 (noDup_filter _ (noDup_dedupNat _))
              intro a ha
              obtain ⟨hadup, hlow_b⟩ := mem_filter_imp _ ha
              rcases List.mem_append.mp ((mem_dedupNat lb).mp hadup) with hsrc | harem
              · exact List.mem_append_left _ (mem_filter_imp _ hsrc).1
              · exact List.mem_append_right _ (hrem_in_after a harem (of_decide_eq_true hlow_b))
            simp only [List.length_append, List.length_cons, List.length_nil] at hle_lb
            have hpot_b : lowPot mem lb = L_b.length := rfl
            rw [hpot_b]
            omega
    · have hd_nin : ¬ (decide (d ∈ liveAfter) = true) := by rw [decide_eq_false hd_in]; simp
      rw [if_neg hd_nin]
      have hle := hdead_le hd_in
      omega

/-- Quadratic reads spent on copies. A copy only transports the low-rank
potential and cannot pay for a new quadratic creation. -/
noncomputable def traceQCopyAbove (S : Nat) : Mem → List Inst → Nat
  | _, [] => 0
  | mem, inst :: rest =>
    (match inst with
    | .copy _ src => readPredCount isQNonZero S mem [src]
    | _ => 0) +
    match stepInst mem 0 inst with
    | some (mem', _) => traceQCopyAbove S mem' rest
    | none => 0

/-- A quadratic copy charged above a higher threshold is also charged above
    a lower threshold. -/
theorem traceQCopyAbove_mono {S T : Nat} (hST : S ≤ T) (ops : List Inst) (m : Mem) :
    traceQCopyAbove T m ops ≤ traceQCopyAbove S m ops := by
  induction ops generalizing m with
  | nil => simp [traceQCopyAbove]
  | cons inst rest ih =>
    have hstep : ∀ src, readPredCount isQNonZero T m [src] ≤
        readPredCount isQNonZero S m [src] := by
      intro src
      cases hv : memGet m src with
      | none => simp [readPredCount, sumList, hv]
      | some v =>
        simp only [readPredCount, sumList, hv, Nat.add_zero]
        by_cases h : src > T ∧ isQNonZero v
        · rw [b2n_decide_pos h, b2n_decide_pos
            (show src > S ∧ isQNonZero v from ⟨by omega, h.2⟩)]
          exact Nat.le_refl _
        · rw [b2n_decide_neg h]
          exact Nat.zero_le _
    have hread :
        (match inst with
         | .copy _ src => readPredCount isQNonZero T m [src]
         | _ => 0) ≤
        (match inst with
         | .copy _ src => readPredCount isQNonZero S m [src]
         | _ => 0) := by
      cases inst <;> simp [hstep]
    simp only [traceQCopyAbove]
    cases hs : stepInst m 0 inst with
    | none => simpa only [Nat.add_zero] using hread
    | some next => exact Nat.add_le_add hread (ih next.1)

theorem qLiveExact_joint_telescoping_copy (ops : List Inst) :
    ∀ (mem finalMem : Mem) (cost finalCost : Nat) (outLive : List Nat) (seen : List QuadForm),
      runOps mem cost ops = some (finalMem, finalCost) →
      (∀ a v, memGet mem a = some v → ValidDeg v) →
      (∀ a v, memGet mem a = some v → isH3 (qOfPoly v) → qOfPoly v ∈ seen) →
      lowPot mem (qLiveExactBefore mem ops outLive) +
        (collectEssMulWedgesExact mem ops outLive).length +
        sumList recHighCost (buildCreations mem seen ops) + 2 * traceQCopyAbove 1 mem ops ≤
        lowPot finalMem outLive + 2 * traceCount isQNonZero 1 mem ops := by
  induction ops with
  | nil =>
    intro mem finalMem _ _ outLive seen hrun _ _
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, _⟩
    simp [qLiveExactBefore, collectEssMulWedgesExact, buildCreations, traceCount, traceQCopyAbove]
  | cons inst rest ih =>
    intro mem finalMem cost finalCost outLive seen hrun hvd hseen
    unfold runOps at hrun
    cases hs : stepInst mem cost inst with
    | none => rw [hs] at hrun; cases hrun
    | some mc =>
      rcases mc with ⟨mem', cost'⟩
      rw [hs] at hrun
      obtain ⟨c0, hs0⟩ := stepInst_zero_of_some hs
      obtain ⟨_, hsrcs⟩ := stepInst_srcs_pos hs
      have hvd' := stepInst_preserves_validDeg hvd hs
      let liveAfter := qLiveExactBefore mem' rest outLive
      simp only [qLiveExactBefore, collectEssMulWedgesExact, buildCreations, traceCount, traceQCopyAbove, hs0]
      cases inst with
      | mul d s1 s2 =>
        obtain ⟨v1, v2, prod, hm1, hm2, hpm, hmem_eq⟩ := stepInst_mul_inv hs
        have hmd : memGet mem' d = some prod := by rw [hmem_eq]; exact memGet_memSet_eq _ _ _
        obtain ⟨_, _, hqw, _⟩ := polyMulChecked_props (hvd s1 v1 hm1) (hvd s2 v2 hm2) hpm
        have hseen' : ∀ a v, memGet mem' a = some v → isH3 (qOfPoly v) → qOfPoly v ∈ seen := by
          intro a v hm' hh3
          by_cases had : a = d
          · subst had; rw [hmd] at hm'; injection hm' with hveq; subst hveq
            exact False.elim (hh3 (by rw [hqw]; exact imDimLe_wedge _ _))
          · rw [stepInst_other_eq hs had] at hm'; exact hseen a v hm' hh3
        have ihr := ih mem' finalMem cost' finalCost outLive seen hrun hvd' hseen'
        simp only [hm1, hm2, hmd]
        let L_before := (dedupNat (stepQLiveExact mem mem' (.mul d s1 s2) liveAfter)).filter (fun a => decide (isLowCell mem a))
        let L_after := (dedupNat liveAfter).filter (fun a => decide (isLowCell mem' a))
        have hnd_before : NoDup L_before := noDup_filter _ (noDup_dedupNat _)
        have hsub_base : ∀ a ∈ L_before, a ∈ L_after ∧ a ≠ d := by
          intro a ha
          obtain ⟨hadup, hlow⟩ := mem_filter_imp _ ha
          rw [mem_dedupNat] at hadup
          obtain ⟨halive, hane⟩ := mem_filter_imp _ hadup
          have had : a ≠ d := of_decide_eq_true hane
          have hlow_a : isLowCell mem a := of_decide_eq_true hlow
          have hlow_a' : isLowCell mem' a := by
            unfold isLowCell at hlow_a ⊢; rw [stepInst_other_eq hs had]; exact hlow_a
          exact ⟨mem_filter_of _ ((mem_dedupNat liveAfter).mpr halive) (decide_eq_true hlow_a'), had⟩
        by_cases hcond : (decide (d ∈ liveAfter ∧ qOfPoly prod ≠ qZero) = true)
        · rw [if_pos hcond]
          obtain ⟨hdlive, hqne⟩ := of_decide_eq_true hcond
          have hd_low : isLowCell mem' d := ⟨prod, hmd, hqne, by rw [hqw]; exact imDimLe_wedge _ _⟩
          have hd_in_after : d ∈ L_after :=
            mem_filter_of _ ((mem_dedupNat liveAfter).mpr hdlive) (decide_eq_true hd_low)
          have hnd_cons : NoDup (d :: L_before) := ⟨fun hdb => (hsub_base d hdb).2 rfl, hnd_before⟩
          have hle := noDup_sublist_le 0 hnd_cons (ys := L_after) (fun x hx => by
            cases hx with
            | head => exact hd_in_after
            | tail _ hxb => exact (hsub_base x hxb).1)
          simp only [List.length_cons] at hle ⊢
          have hpot_b : lowPot mem (stepQLiveExact mem mem' (.mul d s1 s2) liveAfter) = L_before.length := rfl
          have hpot_a : lowPot mem' liveAfter = L_after.length := rfl
          dsimp only [liveAfter] at hpot_b hpot_a hle
          rw [hpot_b]; rw [hpot_a] at ihr
          omega
        · rw [if_neg hcond]
          have hle := noDup_sublist_le 0 hnd_before (ys := L_after) (fun x hx => (hsub_base x hx).1)
          have hpot_b : lowPot mem (stepQLiveExact mem mem' (.mul d s1 s2) liveAfter) = L_before.length := rfl
          have hpot_a : lowPot mem' liveAfter = L_after.length := rfl
          dsimp only [liveAfter] at hpot_b hpot_a hle
          rw [hpot_b]; rw [hpot_a] at ihr
          omega
      | copy d s =>
        dsimp only []
        obtain ⟨vs, hm, hmem_eq⟩ := stepInst_copy_inv hs
        have hmd : memGet mem' d = some vs := by rw [hmem_eq]; exact memGet_memSet_eq _ _ _
        have hseen' : ∀ a v, memGet mem' a = some v → isH3 (qOfPoly v) → qOfPoly v ∈ seen := by
          intro a v hm' hh3
          by_cases had : a = d
          · subst had; rw [hmd] at hm'; injection hm' with hveq; subst hveq
            exact hseen s vs hm hh3
          · rw [stepInst_other_eq hs had] at hm'; exact hseen a v hm' hh3
        have ihr := ih mem' finalMem cost' finalCost outLive seen hrun hvd' hseen'
        have hstep_copy : lowPot mem (stepQLiveExact mem mem' (.copy d s) liveAfter) ≤ lowPot mem' liveAfter := by
          unfold stepQLiveExact
          dsimp only [instDst]
          by_cases hd_in : d ∈ liveAfter
          · rw [if_pos (decide_eq_true hd_in), hmd]
            dsimp only []
            by_cases hqz : isQZero vs
            · rw [if_pos (decide_eq_true hqz)]
              apply noDup_sublist_le 0 (noDup_filter _ (noDup_dedupNat _))
              intro a ha
              obtain ⟨hadup, hlow_b⟩ := mem_filter_imp _ ha
              obtain ⟨halive, hane⟩ := mem_filter_imp _ ((mem_dedupNat _).mp hadup)
              have had : a ≠ d := of_decide_eq_true hane
              have hlow_a : isLowCell mem a := of_decide_eq_true hlow_b
              have hlow_a' : isLowCell mem' a := by unfold isLowCell at hlow_a ⊢; rw [stepInst_other_eq hs had]; exact hlow_a
              exact mem_filter_of _ ((mem_dedupNat liveAfter).mpr halive) (decide_eq_true hlow_a')
            · have hd_nqz : ¬ (decide (isQZero vs) = true) := by rw [decide_eq_false hqz]; simp
              rw [if_neg hd_nqz]
              have hqnz_s : qnzSrcs mem (instSrcs (.copy d s)) = [s] := by
                unfold qnzSrcs instSrcs
                have ht : (match memGet mem s with | some v => decide (isQNonZero v) | none => false) = true := by
                  rw [hm]; exact decide_eq_true hqz
                rw [filter_cons_pos _ s [] ht]; rfl
              rw [hqnz_s]
              exact single_src_lowPot_le mem mem' d s vs vs liveAfter hd_in hm hmd
                (fun a had => stepInst_other_eq hs had) id
          · have hd_nin : ¬ (decide (d ∈ liveAfter) = true) := by rw [decide_eq_false hd_in]; simp
            rw [if_neg hd_nin]
            apply noDup_sublist_le 0 (noDup_filter _ (noDup_dedupNat _))
            intro a ha
            obtain ⟨hadup, hlow_b⟩ := mem_filter_imp _ ha
            have halive : a ∈ liveAfter := (mem_dedupNat liveAfter).mp hadup
            have had : a ≠ d := fun he => hd_in (by subst he; exact halive)
            have hlow_a : isLowCell mem a := of_decide_eq_true hlow_b
            have hlow_a' : isLowCell mem' a := by unfold isLowCell at hlow_a ⊢; rw [stepInst_other_eq hs had]; exact hlow_a
            exact mem_filter_of _ hadup (decide_eq_true hlow_a')
        dsimp only [liveAfter] at hstep_copy
        simp only [instSrcs]
        omega
      | add d s1 s2 =>
        obtain ⟨v1, v2, hm1, hm2, hmem_eq⟩ := stepInst_add_inv hs
        have hmd : memGet mem' d = some (polyAdd v1 v2) := by rw [hmem_eq]; exact memGet_memSet_eq _ _ _
        have hs1_pos : s1 ≥ 1 := (hsrcs s1 (by simp [instSrcs])).1
        have hs2_pos : s2 ≥ 1 := (hsrcs s2 (by simp [instSrcs])).1
        have hstep := add_sub_exact_step mem mem' d s1 s2 v1 v2 (polyAdd v1 v2) liveAfter seen
          hs1_pos hs2_pos hm1 hm2 hmd (fun a had => stepInst_other_eq hs had) (qOfPoly_polyAdd v1 v2) hseen
        simp only [hm1, hm2, hmd]
        have hlb_eq : stepQLiveExact mem mem' (.add d s1 s2) liveAfter =
            (if decide (d ∈ liveAfter) then
              if decide (isQZero (polyAdd v1 v2)) then liveAfter.filter (fun a => decide (a ≠ d))
              else qnzSrcs mem [s1, s2] ++ liveAfter.filter (fun a => decide (a ≠ d))
            else liveAfter) := by
          unfold stepQLiveExact
          dsimp only [instDst, instSrcs]
          by_cases hd : (decide (d ∈ liveAfter) = true)
          · rw [if_pos hd, if_pos hd, hmd]
          · rw [if_neg hd, if_neg hd]
        rw [← hlb_eq] at hstep
        let q := qOfPoly (polyAdd v1 v2)
        by_cases hnew : isH3 q ∧ q ∉ seen
        · have hd_new : (decide (isH3 q ∧ q ∉ seen) = true) := decide_eq_true hnew
          rw [if_pos hd_new] at hstep ⊢
          have hseen' : ∀ a v, memGet mem' a = some v → isH3 (qOfPoly v) → qOfPoly v ∈ seen ++ [q] := by
            intro a v hm' hh3
            by_cases had : a = d
            · subst had; rw [hmd] at hm'; injection hm' with hveq; subst hveq
              exact List.mem_append_right _ (List.Mem.head _)
            · rw [stepInst_other_eq hs had] at hm'
              exact List.mem_append_left _ (hseen a v hm' hh3)
          have ihr := ih mem' finalMem cost' finalCost outLive (seen ++ [q]) hrun hvd' hseen'
          simp only [sumList_cons, instSrcs]
          dsimp only [liveAfter, q] at hstep ihr ⊢
          omega
        · have hd_new : ¬ (decide (isH3 q ∧ q ∉ seen) = true) := by rw [decide_eq_false hnew]; simp
          rw [if_neg hd_new] at hstep ⊢
          have hseen' : ∀ a v, memGet mem' a = some v → isH3 (qOfPoly v) → qOfPoly v ∈ seen := by
            intro a v hm' hh3
            by_cases had : a = d
            · subst had; rw [hmd] at hm'; injection hm' with hveq; subst hveq
              by_cases hmem_s : q ∈ seen
              · exact hmem_s
              · exact False.elim (hnew ⟨hh3, hmem_s⟩)
            · rw [stepInst_other_eq hs had] at hm'; exact hseen a v hm' hh3
          have ihr := ih mem' finalMem cost' finalCost outLive seen hrun hvd' hseen'
          simp only [instSrcs]
          dsimp only [liveAfter] at hstep
          omega
      | sub d s1 s2 =>
        obtain ⟨v1, v2, hm1, hm2, hmem_eq⟩ := stepInst_sub_inv hs
        have hmd : memGet mem' d = some (polySub v1 v2) := by rw [hmem_eq]; exact memGet_memSet_eq _ _ _
        have hs1_pos : s1 ≥ 1 := (hsrcs s1 (by simp [instSrcs])).1
        have hs2_pos : s2 ≥ 1 := (hsrcs s2 (by simp [instSrcs])).1
        have hstep := add_sub_exact_step mem mem' d s1 s2 v1 v2 (polySub v1 v2) liveAfter seen
          hs1_pos hs2_pos hm1 hm2 hmd (fun a had => stepInst_other_eq hs had) (qOfPoly_polySub v1 v2) hseen
        simp only [hm1, hm2, hmd]
        have hlb_eq : stepQLiveExact mem mem' (.sub d s1 s2) liveAfter =
            (if decide (d ∈ liveAfter) then
              if decide (isQZero (polySub v1 v2)) then liveAfter.filter (fun a => decide (a ≠ d))
              else qnzSrcs mem [s1, s2] ++ liveAfter.filter (fun a => decide (a ≠ d))
            else liveAfter) := by
          unfold stepQLiveExact
          dsimp only [instDst, instSrcs]
          by_cases hd : (decide (d ∈ liveAfter) = true)
          · rw [if_pos hd, if_pos hd, hmd]
          · rw [if_neg hd, if_neg hd]
        rw [← hlb_eq] at hstep
        let q := qOfPoly (polySub v1 v2)
        by_cases hnew : isH3 q ∧ q ∉ seen
        · have hd_new : (decide (isH3 q ∧ q ∉ seen) = true) := decide_eq_true hnew
          rw [if_pos hd_new] at hstep ⊢
          have hseen' : ∀ a v, memGet mem' a = some v → isH3 (qOfPoly v) → qOfPoly v ∈ seen ++ [q] := by
            intro a v hm' hh3
            by_cases had : a = d
            · subst had; rw [hmd] at hm'; injection hm' with hveq; subst hveq
              exact List.mem_append_right _ (List.Mem.head _)
            · rw [stepInst_other_eq hs had] at hm'
              exact List.mem_append_left _ (hseen a v hm' hh3)
          have ihr := ih mem' finalMem cost' finalCost outLive (seen ++ [q]) hrun hvd' hseen'
          simp only [sumList_cons, instSrcs]
          dsimp only [liveAfter, q] at hstep ihr ⊢
          omega
        · have hd_new : ¬ (decide (isH3 q ∧ q ∉ seen) = true) := by rw [decide_eq_false hnew]; simp
          rw [if_neg hd_new] at hstep ⊢
          have hseen' : ∀ a v, memGet mem' a = some v → isH3 (qOfPoly v) → qOfPoly v ∈ seen := by
            intro a v hm' hh3
            by_cases had : a = d
            · subst had; rw [hmd] at hm'; injection hm' with hveq; subst hveq
              by_cases hmem_s : q ∈ seen
              · exact hmem_s
              · exact False.elim (hnew ⟨hh3, hmem_s⟩)
            · rw [stepInst_other_eq hs had] at hm'; exact hseen a v hm' hh3
          have ihr := ih mem' finalMem cost' finalCost outLive seen hrun hvd' hseen'
          simp only [instSrcs]
          dsimp only [liveAfter] at hstep
          omega

/-- The final outputs have zero low-rank potential, so the joint potential
    charges both exact essential products and the high-rank creation reads. -/
theorem joint_quadratic_reads_copy (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    (collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs).length + 32 +
      2 * traceQCopyAbove 1 (List.zip p.inputs (symbolicInputs 4)) p.ops ≤
      2 * traceCount isQNonZero 1 (List.zip p.inputs (symbolicInputs 4)) p.ops := by
  let initMem := List.zip p.inputs (symbolicInputs 4)
  have htel := qLiveExact_joint_telescoping_copy p.ops initMem finalMem 0 opsCost p.outputs [] hrun
    (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1)
    (fun a v hm hh3 => False.elim (hh3 (by
      rw [(initMem_validDeg_and_qZero p.inputs a v hm).2]
      exact imDimLe_mono (by omega) imDimLe_zero)))
  obtain ⟨hvlog, hfin_seen, _, _⟩ :=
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
  have hpot_final : lowPot finalMem p.outputs = 0 := by
    unfold lowPot
    suffices ∀ xs : List Nat, (∀ x ∈ xs, x ∈ p.outputs) →
        xs.filter (fun a => decide (isLowCell finalMem a)) = [] by
      rw [this (dedupNat p.outputs) (fun x hx => (mem_dedupNat p.outputs).mp hx)]; rfl
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons x tl ih =>
      have hxout := hxs x (List.Mem.head _)
      obtain ⟨idx, hidx, rfl⟩ := exists_nthDef_of_mem 0 p.outputs hxout
      have hm_final := hnth_out idx hidx
      rw [hlen_out] at hidx
      have hnl : ¬ isLowCell finalMem (nthDef 0 p.outputs idx) := by
        rintro ⟨v, hm, _, hd2⟩
        rw [hm_final] at hm; injection hm with hveq; rw [← hveq] at hd2
        have hq_eq : qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx) = cOutIdx ⟨idx, hidx⟩ := by
          have : idx = 4 * (idx / 4) + idx % 4 := by omega
          conv => lhs; rw [this]
          exact qOfPoly_expected ⟨idx / 4, by omega⟩ ⟨idx % 4, by omega⟩
        rw [hq_eq] at hd2
        exact cOutIdx_not_imDimLe_7 ⟨idx, hidx⟩ (imDimLe_mono (by omega) hd2)
      rw [filter_cons_neg _ _ tl (decide_eq_false hnl)]
      exact ih (fun y hy => hxs y (List.Mem.tail _ hy))
  dsimp only [initMem] at *
  omega

/-- The exact-product bound with all quadratic reads charged at tier one. -/
theorem joint_quadratic_reads (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    (collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs).length + 32 ≤
      2 * traceCount isQNonZero 1 (List.zip p.inputs (symbolicInputs 4)) p.ops := by
  have h := joint_quadratic_reads_copy p hrun hcol
  omega

theorem qLiveExact_joint_telescoping (ops : List Inst) :
    ∀ (mem finalMem : Mem) (cost finalCost : Nat) (outLive : List Nat) (seen : List QuadForm),
      runOps mem cost ops = some (finalMem, finalCost) →
      (∀ a v, memGet mem a = some v → ValidDeg v) →
      (∀ a v, memGet mem a = some v → isH3 (qOfPoly v) → qOfPoly v ∈ seen) →
      lowPot mem (qLiveExactBefore mem ops outLive) +
        (collectEssMulWedgesExact mem ops outLive).length +
        sumList recHighCost (buildCreations mem seen ops) ≤
        lowPot finalMem outLive + 2 * traceCount isQNonZero 1 mem ops := by
  intro mem finalMem cost finalCost outLive seen hrun hvd hseen
  have h := qLiveExact_joint_telescoping_copy ops mem finalMem cost finalCost outLive seen hrun hvd hseen
  omega

theorem traceQNonZero_1_ge_31 (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    traceCount isQNonZero 1 (List.zip p.inputs (symbolicInputs 4)) p.ops ≥ 31 := by
  have hjoint := joint_quadratic_reads p hrun hcol
  have hproducts := essMulWedgesExact_len_ge_30 p hrun hcol
  omega

/-! ### Master Unconditional Lower Bound (`p.cost ≥ 363`) -/

theorem matmul4x4_cost_ge_363 (p : Program) (hv : ValidMatmul4x4 p) :
    p.cost ≥ 363 := by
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
  have hqz220 := qZero_tiers_sum_ge_220 p hlen_in hpos_in hnd_in hrun hcol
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

end Matmul4x4.Proofs.FourUse
