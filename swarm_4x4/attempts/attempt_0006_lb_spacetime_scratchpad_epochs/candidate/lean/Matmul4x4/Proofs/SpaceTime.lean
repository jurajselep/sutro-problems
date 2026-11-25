/-
  Multi-Tier Scratchpad Span, Backward `qLive` Potential, and Quadratic Hierarchy Lower Bounds:
  1. Disjoint read-event partition into `QZeroReads`, `LowQReads` (`1 ≤ imDim ≤ 2`), `HighQReads` (`imDim ≥ 3`).
  2. Multi-tier scratchpad span (`S ∈ {0, 1, 4, 9, 16, 25}`): `traceQZeroAbove S ≥ 32 - S`.
  3. Essential `.mul` backward liveness + `lowPot` potential: `traceQZeroAbove 0 ≥ 60` & `traceLowQAbove 0 ≥ 30`.
  4. Chronological `H_3` creation hierarchy: `traceHighQAbove 0 ≥ 32` & `traceQNonZeroAbove 1 ≥ 25`.
  5. Combined unconditional lower bound: `ValidMatmul4x4 p → p.cost ≥ 302`.
-/
import Matmul4x4.Locked.Spec
import Matmul4x4.Proofs.Pigeonhole
import Matmul4x4.Proofs.TierDecomp
import Matmul4x4.Proofs.Algebra

namespace Matmul4x4.Proofs.SpaceTime

open Classical
open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp Matmul4x4.Proofs.Algebra

/-! ### Part 1: Memory Lookup / Update & `dedupNat` Helpers -/

theorem memGet_memSet_eq (mem : Mem) (a : Nat) (v : Poly) :
    memGet (memSet mem a v) a = some v := by
  simp [memGet, memSet]

theorem find_filter_ne : ∀ (mem : Mem) {a b : Nat}, b ≠ a →
    (mem.filter (fun kv => kv.1 != a)).find? (fun kv => kv.1 == b) =
    mem.find? (fun kv => kv.1 == b)
  | [], _, _, _ => rfl
  | (k, v) :: rest, a, b, hba => by
    by_cases hka : k = a
    · subst hka
      have hkb : (k == b) = false := by simp; exact Ne.symm hba
      simp [List.filter, hkb, find_filter_ne rest hba]
    · have hne : (k != a) = true := by simp [hka]
      simp only [List.filter, hne, ↓reduceIte, List.find?]
      cases k == b
      · exact find_filter_ne rest hba
      · rfl

theorem memGet_memSet_ne (mem : Mem) {a b : Nat} (v : Poly) (hba : b ≠ a) :
    memGet (memSet mem a v) b = memGet mem b := by
  unfold memGet memSet
  have hab : (a == b) = false := by simp; exact Ne.symm hba
  simp only [List.find?, hab]
  rw [find_filter_ne mem hba]

theorem memGet_zip_mem {ks : List Nat} {vs : List Poly} {a : Nat} {v : Poly}
    (h : memGet (List.zip ks vs) a = some v) : v ∈ vs := by
  unfold memGet at h
  suffices ∀ (xs : List Nat) (ys : List Poly),
      match (List.zip xs ys).find? (fun kv => kv.1 == a) with
      | some (_, w) => some w = some v → w ∈ ys
      | none => True by
    have hmain := this ks vs
    cases hf : (List.zip ks vs).find? (fun kv => kv.1 == a) with
    | none => simp [hf] at h
    | some kv =>
      simp only [hf] at h hmain
      exact hmain h
  intro xs ys
  induction xs generalizing ys with
  | nil => simp
  | cons x xs' ih =>
    cases ys with
    | nil => simp
    | cons y ys' =>
      simp only [List.zip_cons_cons, List.find?]
      split
      · intro heq; injection heq with hw; subst hw; exact List.Mem.head _
      · have ihr := ih ys'
        cases (List.zip xs' ys').find? (fun kv => kv.1 == a) with
        | none => trivial
        | some kv => intro heq; exact List.Mem.tail _ (ihr heq)

theorem initMem_validDeg_and_qZero (ks : List Nat) :
    ∀ a v, memGet (List.zip ks (symbolicInputs 4)) a = some v →
      ValidDeg v ∧ qOfPoly v = qZero := by
  intro a v hm
  have hmem := memGet_zip_mem hm
  simp only [symbolicInputs, List.mem_map] at hmem
  obtain ⟨u, _, rfl⟩ := hmem
  refine ⟨?_, ?_⟩
  · intro mc hmc
    simp at hmc; subst hmc; simp
  · apply qOfPoly_eq_zero_of_maxDeg_le_one
    simp [maxDeg]

noncomputable def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs => if decide (x ∈ xs) then dedupNat xs else x :: dedupNat xs

theorem mem_dedupNat {y : Nat} : ∀ {xs : List Nat}, y ∈ dedupNat xs ↔ y ∈ xs
  | [] => Iff.rfl
  | x :: xs => by
    simp only [dedupNat]
    split
    · next hx =>
      have hxin : x ∈ xs := of_decide_eq_true hx
      rw [mem_dedupNat]
      constructor
      · exact List.Mem.tail x
      · intro hy
        cases hy with
        | head => exact hxin
        | tail _ h => exact h
    · simp only [List.mem_cons, mem_dedupNat]

theorem noDup_dedupNat : ∀ (xs : List Nat), NoDup (dedupNat xs)
  | [] => trivial
  | x :: xs => by
    simp only [dedupNat]
    split
    · exact noDup_dedupNat xs
    · next hx =>
      refine ⟨?_, noDup_dedupNat xs⟩
      intro hm
      rw [mem_dedupNat] at hm
      exact hx (decide_eq_true hm)

/-- Any `NoDup` list whose elements all appear in `ys` (even if `ys` has duplicates) has `xs.length ≤ ys.length`. -/
theorem noDup_sublist_le {α : Type} (d : α) {xs ys : List α}
    (hnd : NoDup xs) (hsub : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length := by
  have hex : ∀ x ∈ xs, ∃ k, k < ys.length ∧ nthDef d ys k = x := by
    intro x hx
    have hy := hsub x hx
    induction ys with
    | nil => cases hy
    | cons y ys' ih =>
      cases hy with
      | head => exact ⟨0, by simp, rfl⟩
      | tail _ hm =>
        obtain ⟨k, hk, heq⟩ := ih hm
        exact ⟨k + 1, by simp; omega, heq⟩
  let g : Nat → Nat := fun i =>
    if hi : i < xs.length then
      Classical.choose (hex (nthDef d xs i) (nthDef_mem d xs i hi))
    else 0
  apply inj_le ys.length xs.length g
  · intro i hi
    simp only [g, hi, ↓reduceDIte]
    exact (Classical.choose_spec (hex (nthDef d xs i) (nthDef_mem d xs i hi))).1
  · intro i j hi hj heq
    simp only [g, hi, hj, ↓reduceDIte] at heq
    have hi_eq := (Classical.choose_spec (hex (nthDef d xs i) (nthDef_mem d xs i hi))).2
    have hj_eq := (Classical.choose_spec (hex (nthDef d xs j) (nthDef_mem d xs j hj))).2
    rw [heq] at hi_eq
    rw [hi_eq] at hj_eq
    exact nthDef_inj_of_noDup d xs hnd i j hi hj hj_eq.symm

/-! ### Part 2: Disjoint Read Partition Along Execution Traces -/

def isQZero (v : Poly) : Prop := qOfPoly v = qZero
def isQNonZero (v : Poly) : Prop := qOfPoly v ≠ qZero
def isLowQ (v : Poly) : Prop := qOfPoly v ≠ qZero ∧ ImDimLe (qOfPoly v) 2
def isHighQ (v : Poly) : Prop := ¬ ImDimLe (qOfPoly v) 2

noncomputable def readPredCount (P : Poly → Prop) (S : Nat) (mem : Mem) (srcs : List Nat) : Nat :=
  sumList (fun s =>
    match memGet mem s with
    | some v => b2n (decide (s > S ∧ P v))
    | none => 0) srcs

noncomputable def traceCount (P : Poly → Prop) (S : Nat) : Mem → List Inst → Nat
  | _, [] => 0
  | mem, inst :: rest =>
    readPredCount P S mem (instSrcs inst) +
    match stepInst mem 0 inst with
    | some (mem', _) => traceCount P S mem' rest
    | none => 0

theorem stepInst_mem_indep_cost : ∀ (mem : Mem) (c1 c2 : Nat) (inst : Inst),
    (stepInst mem c1 inst).map Prod.fst = (stepInst mem c2 inst).map Prod.fst := by
  intro mem c1 c2 inst
  cases inst <;> simp only [stepInst]
  · split
    · rfl
    · cases memGet mem _ <;> rfl
  · split
    · rfl
    · cases memGet mem _ <;> cases memGet mem _ <;> rfl
  · split
    · rfl
    · cases memGet mem _ <;> cases memGet mem _ <;> rfl
  · split
    · rfl
    · cases memGet mem _ <;> cases memGet mem _ <;> simp
      cases polyMulChecked _ _ <;> rfl

theorem stepInst_zero_of_some {mem mem' : Mem} {cost cost' : Nat} {inst : Inst}
    (h : stepInst mem cost inst = some (mem', cost')) :
    ∃ c0, stepInst mem 0 inst = some (mem', c0) := by
  have heq := stepInst_mem_indep_cost mem cost 0 inst
  rw [h] at heq
  cases hs0 : stepInst mem 0 inst with
  | none => simp [hs0] at heq
  | some mc0 =>
    rcases mc0 with ⟨m0, c0⟩
    simp only [hs0, Option.map_some, Option.some.injEq] at heq
    subst heq
    exact ⟨c0, rfl⟩

theorem stepInst_preserves_validDeg {mem mem' : Mem} {cost cost' : Nat} {inst : Inst}
    (hvd : ∀ a v, memGet mem a = some v → ValidDeg v)
    (hs : stepInst mem cost inst = some (mem', cost')) :
    ∀ a v, memGet mem' a = some v → ValidDeg v := by
  cases inst with
  | copy dst src =>
    unfold stepInst at hs
    split at hs; { simp at hs }
    cases hm : memGet mem src with
    | none => simp [hm] at hs
    | some vs =>
      simp only [hm, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, _⟩
      intro a v hget
      by_cases had : a = dst
      · subst had; rw [memGet_memSet_eq] at hget; injection hget with hv; subst hv
        exact hvd src vs hm
      · rw [memGet_memSet_ne _ _ had] at hget; exact hvd a v hget
  | add dst s1 s2 =>
    unfold stepInst at hs
    split at hs; { simp at hs }
    cases hm1 : memGet mem s1 with
    | none => simp [hm1] at hs
    | some v1 =>
      cases hm2 : memGet mem s2 with
      | none => simp [hm1, hm2] at hs
      | some v2 =>
        simp only [hm1, hm2, Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, _⟩
        intro a v hget
        by_cases had : a = dst
        · subst had; rw [memGet_memSet_eq] at hget; injection hget with hv; subst hv
          exact validDeg_polyAddSign 1 (hvd s1 v1 hm1) (hvd s2 v2 hm2)
        · rw [memGet_memSet_ne _ _ had] at hget; exact hvd a v hget
  | sub dst s1 s2 =>
    unfold stepInst at hs
    split at hs; { simp at hs }
    cases hm1 : memGet mem s1 with
    | none => simp [hm1] at hs
    | some v1 =>
      cases hm2 : memGet mem s2 with
      | none => simp [hm1, hm2] at hs
      | some v2 =>
        simp only [hm1, hm2, Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, _⟩
        intro a v hget
        by_cases had : a = dst
        · subst had; rw [memGet_memSet_eq] at hget; injection hget with hv; subst hv
          exact validDeg_polyAddSign (-1) (hvd s1 v1 hm1) (hvd s2 v2 hm2)
        · rw [memGet_memSet_ne _ _ had] at hget; exact hvd a v hget
  | mul dst s1 s2 =>
    unfold stepInst at hs
    split at hs; { simp at hs }
    cases hm1 : memGet mem s1 with
    | none => simp [hm1] at hs
    | some v1 =>
      cases hm2 : memGet mem s2 with
      | none => simp [hm1, hm2] at hs
      | some v2 =>
        cases hpm : polyMulChecked v1 v2 with
        | none => simp [hm1, hm2, hpm] at hs
        | some prod =>
          simp only [hm1, hm2, hpm, Option.some.injEq, Prod.mk.injEq] at hs
          rcases hs with ⟨rfl, _⟩
          have hp := (polyMulChecked_props (hvd s1 v1 hm1) (hvd s2 v2 hm2) hpm).1
          intro a v hget
          by_cases had : a = dst
          · subst had; rw [memGet_memSet_eq] at hget; injection hget with hv; subst hv
            exact hp
          · rw [memGet_memSet_ne _ _ had] at hget; exact hvd a v hget

theorem opsReadsAbove_eq_two_split (S : Nat) :
    ∀ (ops : List Inst) {mem finalMem : Mem} {cost finalCost : Nat},
      runOps mem cost ops = some (finalMem, finalCost) →
      sumList (fun i => countGt S (instSrcs i)) ops =
        traceCount isQZero S mem ops + traceCount isQNonZero S mem ops
  | [], _, _, _, _, _ => rfl
  | inst :: rest, mem, finalMem, cost, finalCost, hrun => by
    unfold runOps at hrun
    cases hs : stepInst mem cost inst with
    | none => simp [hs] at hrun
    | some mc =>
      rcases mc with ⟨mem', cost'⟩
      simp only [hs] at hrun
      obtain ⟨c0, hs0⟩ := stepInst_zero_of_some hs
      have hsrc := (stepInst_srcs_pos hs).2
      have ih := opsReadsAbove_eq_two_split S rest hrun
      have hinst : countGt S (instSrcs inst) =
          readPredCount isQZero S mem (instSrcs inst) +
          readPredCount isQNonZero S mem (instSrcs inst) := by
        unfold countGt readPredCount
        suffices ∀ xs : List Nat, (∀ s ∈ xs, ∃ v, memGet mem s = some v) →
            sumList (fun a => b2n (decide (a > S))) xs =
            sumList (fun s => match memGet mem s with | some v => b2n (decide (s > S ∧ isQZero v)) | none => 0) xs +
            sumList (fun s => match memGet mem s with | some v => b2n (decide (s > S ∧ isQNonZero v)) | none => 0) xs by
          exact this (instSrcs inst) (fun s hmem => (hsrc s hmem).2)
        intro xs hxs
        induction xs with
        | nil => rfl
        | cons x tl ihtl =>
          obtain ⟨v, hv⟩ := hxs x (List.Mem.head _)
          have iht := ihtl (fun s hm => hxs s (List.Mem.tail _ hm))
          simp only [sumList, hv]
          by_cases hxS : x > S <;> by_cases hqz : qOfPoly v = qZero <;>
            simp [isQZero, isQNonZero, hxS, hqz, b2n] <;> omega
      simp only [sumList, traceCount, hs0]
      omega

theorem opsReadsAbove_0_eq_three_split :
    ∀ (ops : List Inst) {mem finalMem : Mem} {cost finalCost : Nat},
      runOps mem cost ops = some (finalMem, finalCost) →
      sumList (fun i => countGt 0 (instSrcs i)) ops =
        traceCount isQZero 0 mem ops + traceCount isLowQ 0 mem ops + traceCount isHighQ 0 mem ops
  | [], _, _, _, _, _ => rfl
  | inst :: rest, mem, finalMem, cost, finalCost, hrun => by
    unfold runOps at hrun
    cases hs : stepInst mem cost inst with
    | none => simp [hs] at hrun
    | some mc =>
      rcases mc with ⟨mem', cost'⟩
      simp only [hs] at hrun
      obtain ⟨c0, hs0⟩ := stepInst_zero_of_some hs
      have hsrc := (stepInst_srcs_pos hs).2
      have ih := opsReadsAbove_0_eq_three_split rest hrun
      have hinst : countGt 0 (instSrcs inst) =
          readPredCount isQZero 0 mem (instSrcs inst) +
          readPredCount isLowQ 0 mem (instSrcs inst) +
          readPredCount isHighQ 0 mem (instSrcs inst) := by
        unfold countGt readPredCount
        suffices ∀ xs : List Nat, (∀ s ∈ xs, s ≥ 1 ∧ ∃ v, memGet mem s = some v) →
            sumList (fun a => b2n (decide (a > 0))) xs =
            sumList (fun s => match memGet mem s with | some v => b2n (decide (s > 0 ∧ isQZero v)) | none => 0) xs +
            sumList (fun s => match memGet mem s with | some v => b2n (decide (s > 0 ∧ isLowQ v)) | none => 0) xs +
            sumList (fun s => match memGet mem s with | some v => b2n (decide (s > 0 ∧ isHighQ v)) | none => 0) xs by
          exact this (instSrcs inst) hsrc
        intro xs hxs
        induction xs with
        | nil => rfl
        | cons x tl ihtl =>
          obtain ⟨hxpos, v, hv⟩ := hxs x (List.Mem.head _)
          have iht := ihtl (fun s hm => hxs s (List.Mem.tail _ hm))
          have hx0 : x > 0 := by omega
          simp only [sumList, hv, hx0, true_and]
          by_cases hqz : qOfPoly v = qZero
          · have hd2 : ImDimLe (qOfPoly v) 2 := by
              rw [hqz]; exact imDimLe_mono (by omega) imDimLe_zero
            simp [isQZero, isLowQ, isHighQ, hqz, hd2, b2n]; omega
          · by_cases hd2 : ImDimLe (qOfPoly v) 2 <;>
              simp [isQZero, isLowQ, isHighQ, hqz, hd2, b2n] <;> omega
      simp only [sumList, traceCount, hs0]
      omega

/-! ### Part 3: Multi-Tier Scratchpad Span (`traceQZeroAbove S ≥ 32 - S` for ALL `S`) -/

def ImInSpan (gs : List LinVec) (q : QuadForm) : Prop :=
  ∀ r : Fin 32, InSpan linXorMod gs (iota q r)

theorem imInSpan_mono {gs1 gs2 : List LinVec} {q : QuadForm}
    (hsub : ∀ g ∈ gs1, g ∈ gs2) (hq : ImInSpan gs1 q) : ImInSpan gs2 q := by
  intro r
  exact inSpan_mono linXorMod gs1 (fun g hg => inSpan_mem linXorMod gs2 (hsub g hg)) (hq r)

def scratchInitVecs (S : Nat) (mem : Mem) : List LinVec :=
  myFilterMap (fun a => (memGet mem a).map lOfPoly) ((List.range S).map (· + 1))

theorem scratchInitVecs_len_le (S : Nat) (mem : Mem) :
    (scratchInitVecs S mem).length ≤ S := by
  unfold scratchInitVecs
  have hle := myFilterMap_len_le (fun a => (memGet mem a).map lOfPoly) ((List.range S).map (· + 1))
  simp at hle
  exact hle

theorem mem_scratchInitVecs (S : Nat) (mem : Mem) {a : Nat} {v : Poly}
    (ha1 : a ≥ 1) (haS : a ≤ S) (hm : memGet mem a = some v) :
    lOfPoly v ∈ scratchInitVecs S mem := by
  unfold scratchInitVecs
  apply mem_myFilterMap_of (fun x => (memGet mem x).map lOfPoly) (x := a)
  · rw [List.mem_map]
    refine ⟨a - 1, ?_, by omega⟩
    rw [List.mem_range]
    omega
  · simp [hm]

theorem scratchpad_span_invariant (S : Nat) :
    ∀ (ops : List Inst) (mem finalMem : Mem) (cost finalCost : Nat)
      (written : List Nat) (gs : List LinVec),
      runOps mem cost ops = some (finalMem, finalCost) →
      (∀ a v, memGet mem a = some v → ValidDeg v) →
      (∀ a v, memGet mem a = some v → a ∉ written → qOfPoly v = qZero) →
      (∀ a v, memGet mem a = some v → a ≥ 1 → (a ≤ S ∨ a ∈ written) → InSpan linXorMod gs (lOfPoly v)) →
      (∀ a v, memGet mem a = some v → ImInSpan gs (qOfPoly v)) →
      ∃ gsFinal : List LinVec,
        gsFinal.length ≤ gs.length + traceCount isQZero S mem ops ∧
        (∀ a v, memGet finalMem a = some v → ImInSpan gsFinal (qOfPoly v))
  | [], mem, finalMem, cost, finalCost, _, gs, hrun, _, _, _, hq => by
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, _⟩
    exact ⟨gs, by simp [traceCount], hq⟩
  | inst :: rest, mem, finalMem, cost, finalCost, written, gs, hrun, hvd, hunw, hlin, hq => by
    unfold runOps at hrun
    cases hs : stepInst mem cost inst with
    | none => simp [hs] at hrun
    | some mc =>
      rcases mc with ⟨mem', cost'⟩
      simp only [hs] at hrun
      obtain ⟨c0, hs0⟩ := stepInst_zero_of_some hs
      obtain ⟨hdpos, hsrcs⟩ := stepInst_srcs_pos hs
      let newVecs : List LinVec :=
        myFilterMap (fun s =>
          if decide (s > S ∧ s ∉ written) then (memGet mem s).map lOfPoly else none) (instSrcs inst)
      have hnew_len : newVecs.length ≤ readPredCount isQZero S mem (instSrcs inst) := by
        dsimp [newVecs]
        unfold readPredCount
        suffices ∀ xs : List Nat, (∀ s ∈ xs, ∃ v, memGet mem s = some v) →
            (myFilterMap (fun s =>
              if decide (s > S ∧ s ∉ written) then (memGet mem s).map lOfPoly else none) xs).length ≤
            sumList (fun s => match memGet mem s with | some v => b2n (decide (s > S ∧ isQZero v)) | none => 0) xs by
          exact this (instSrcs inst) (fun s hm => (hsrcs s hm).2)
        intro xs hxs
        induction xs with
        | nil => exact Nat.le_refl 0
        | cons x tl ihtl =>
          obtain ⟨vx, hvx⟩ := hxs x (List.Mem.head _)
          have iht := ihtl (fun s hm => hxs s (List.Mem.tail _ hm))
          simp only [myFilterMap, sumList, hvx]
          by_cases hxcond : x > S ∧ x ∉ written
          · have hq0 : isQZero vx := hunw x vx hvx hxcond.2
            have hd1 : decide (x > S ∧ x ∉ written) = true := decide_eq_true hxcond
            have hd2 : decide (x > S ∧ isQZero vx) = true := decide_eq_true ⟨hxcond.1, hq0⟩
            simp [hd1, hd2, b2n]; omega
          · have hd1 : decide (x > S ∧ x ∉ written) = false := decide_eq_false hxcond
            simp [hd1]; omega
      let gs' := gs ++ newVecs
      have hsrc_in_gs' : ∀ s ∈ instSrcs inst, ∀ v, memGet mem s = some v → InSpan linXorMod gs' (lOfPoly v) := by
        intro s hsmem v hv
        have hs1 := (hsrcs s hsmem).1
        by_cases hsw : s ≤ S ∨ s ∈ written
        · exact inSpan_mono linXorMod gs
            (fun g hg => inSpan_mem linXorMod gs' (List.mem_append_left _ hg))
            (hlin s v hv hs1 hsw)
        · have hgt : s > S ∧ s ∉ written := by
            refine ⟨?_, fun hw => hsw (Or.inr hw)⟩
            by_cases hle : s ≤ S
            · exact False.elim (hsw (Or.inl hle))
            · omega
          apply inSpan_mem linXorMod gs'
          apply List.mem_append_right
          dsimp [newVecs]
          exact mem_myFilterMap_of _ hsmem (by simp [decide_eq_true hgt, hv])
      have hvd' := stepInst_preserves_validDeg hvd hs
      let written' := instDst inst :: written
      have hunw' : ∀ a v, memGet mem' a = some v → a ∉ written' → qOfPoly v = qZero := by
        intro a v hm' hanw
        have had : a ≠ instDst inst := fun he => hanw (by simp [written', he])
        have haw : a ∉ written := fun hw => hanw (List.Mem.tail _ hw)
        -- Notice `stepInst` sets `mem' = memSet mem (instDst inst) _`!
        have hm_eq : memGet mem' a = memGet mem a := by
          cases inst <;> unfold stepInst at hs <;> simp only [instDst] at had
          · split at hs; { simp at hs }
            cases hm : memGet mem _ with
            | none => simp [hm] at hs
            | some _ => simp only [hm, Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, _⟩; exact memGet_memSet_ne _ _ had
          · split at hs; { simp at hs }
            cases hm1 : memGet mem _ <;> cases hm2 : memGet mem _ <;> simp [hm1, hm2] at hs
            rcases hs with ⟨rfl, _⟩; exact memGet_memSet_ne _ _ had
          · split at hs; { simp at hs }
            cases hm1 : memGet mem _ <;> cases hm2 : memGet mem _ <;> simp [hm1, hm2] at hs
            rcases hs with ⟨rfl, _⟩; exact memGet_memSet_ne _ _ had
          · split at hs; { simp at hs }
            cases hm1 : memGet mem _ <;> cases hm2 : memGet mem _ <;> simp [hm1, hm2] at hs
            cases hpm : polyMulChecked _ _ <;> simp [hpm] at hs
            rcases hs with ⟨rfl, _⟩; exact memGet_memSet_ne _ _ had
        rw [hm_eq] at hm'
        exact hunw a v hm' haw
      -- Check `hlin'` and `hq'` on the written destination `instDst inst`!
      have hdst_props : ∀ vd, memGet mem' (instDst inst) = some vd →
          InSpan linXorMod gs' (lOfPoly vd) ∧ ImInSpan gs' (qOfPoly vd) := by
        cases inst with
        | copy dst src =>
          unfold stepInst at hs; split at hs; { simp at hs }
          cases hm : memGet mem src with
          | none => simp [hm] at hs
          | some vs =>
            simp only [hm, Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, _⟩
            intro vd hvd_get
            simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hvd_get; subst hvd_get
            exact ⟨hsrc_in_gs' src (by simp [instSrcs]) vs hm,
                   imInSpan_mono (fun g hg => List.mem_append_left _ hg) (hq src vs hm)⟩
        | add dst s1 s2 =>
          unfold stepInst at hs; split at hs; { simp at hs }
          cases hm1 : memGet mem s1 with
          | none => simp [hm1] at hs
          | some v1 =>
            cases hm2 : memGet mem s2 with
            | none => simp [hm1, hm2] at hs
            | some v2 =>
              simp only [hm1, hm2, Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, _⟩
              intro vd hvd_get
              simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hvd_get; subst hvd_get
              refine ⟨?_, ?_⟩
              · rw [lOfPoly_polyAdd]
                exact inSpan_add linXorMod gs'
                  (hsrc_in_gs' s1 (by simp [instSrcs]) v1 hm1)
                  (hsrc_in_gs' s2 (by simp [instSrcs]) v2 hm2)
              · intro r
                rw [qOfPoly_polyAdd]
                exact inSpan_add linXorMod gs'
                  (imInSpan_mono (fun g hg => List.mem_append_left _ hg) (hq s1 v1 hm1) r)
                  (imInSpan_mono (fun g hg => List.mem_append_left _ hg) (hq s2 v2 hm2) r)
        | sub dst s1 s2 =>
          unfold stepInst at hs; split at hs; { simp at hs }
          cases hm1 : memGet mem s1 with
          | none => simp [hm1] at hs
          | some v1 =>
            cases hm2 : memGet mem s2 with
            | none => simp [hm1, hm2] at hs
            | some v2 =>
              simp only [hm1, hm2, Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, _⟩
              intro vd hvd_get
              simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hvd_get; subst hvd_get
              refine ⟨?_, ?_⟩
              · rw [lOfPoly_polySub]
                exact inSpan_add linXorMod gs'
                  (hsrc_in_gs' s1 (by simp [instSrcs]) v1 hm1)
                  (hsrc_in_gs' s2 (by simp [instSrcs]) v2 hm2)
              · intro r
                rw [qOfPoly_polySub]
                exact inSpan_add linXorMod gs'
                  (imInSpan_mono (fun g hg => List.mem_append_left _ hg) (hq s1 v1 hm1) r)
                  (imInSpan_mono (fun g hg => List.mem_append_left _ hg) (hq s2 v2 hm2) r)
        | mul dst s1 s2 =>
          unfold stepInst at hs; split at hs; { simp at hs }
          cases hm1 : memGet mem s1 with
          | none => simp [hm1] at hs
          | some v1 =>
            cases hm2 : memGet mem s2 with
            | none => simp [hm1, hm2] at hs
            | some v2 =>
              cases hpm : polyMulChecked v1 v2 with
              | none => simp [hm1, hm2, hpm] at hs
              | some prod =>
                simp only [hm1, hm2, hpm, Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, _⟩
                obtain ⟨_, hlz, hqw, _⟩ := polyMulChecked_props (hvd s1 v1 hm1) (hvd s2 v2 hm2) hpm
                intro vd hvd_get
                simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hvd_get; subst hvd_get
                refine ⟨by rw [hlz]; exact inSpan_zero linXorMod gs', ?_⟩
                intro r
                rw [hqw, iota_wedge]
                exact inSpan_add linXorMod gs'
                  (inSpan_vScale gs' _ (hsrc_in_gs' s2 (by simp [instSrcs]) v2 hm2))
                  (inSpan_vScale gs' _ (hsrc_in_gs' s1 (by simp [instSrcs]) v1 hm1))
      have hmem_ne : ∀ {a : Nat}, a ≠ instDst inst → memGet mem' a = memGet mem a := by
        intro a had
        cases inst <;> unfold stepInst at hs <;> simp only [instDst] at had
        · split at hs; { simp at hs }
          cases hm : memGet mem _ <;> simp [hm] at hs
          rcases hs with ⟨rfl, _⟩; exact memGet_memSet_ne _ _ had
        · split at hs; { simp at hs }
          cases hm1 : memGet mem _ <;> cases hm2 : memGet mem _ <;> simp [hm1, hm2] at hs
          rcases hs with ⟨rfl, _⟩; exact memGet_memSet_ne _ _ had
        · split at hs; { simp at hs }
          cases hm1 : memGet mem _ <;> cases hm2 : memGet mem _ <;> simp [hm1, hm2] at hs
          rcases hs with ⟨rfl, _⟩; exact memGet_memSet_ne _ _ had
        · split at hs; { simp at hs }
          cases hm1 : memGet mem _ <;> cases hm2 : memGet mem _ <;> simp [hm1, hm2] at hs
          cases hpm : polyMulChecked _ _ <;> simp [hpm] at hs
          rcases hs with ⟨rfl, _⟩; exact memGet_memSet_ne _ _ had
      have hlin' : ∀ a v, memGet mem' a = some v → a ≥ 1 → (a ≤ S ∨ a ∈ written') → InSpan linXorMod gs' (lOfPoly v) := by
        intro a v hm' ha1 hasw
        by_cases had : a = instDst inst
        · subst had; exact (hdst_props v hm').1
        · rw [hmem_ne had] at hm'
          have hasw0 : a ≤ S ∨ a ∈ written := by
            rcases hasw with hle | hmemw
            · exact Or.inl hle
            · cases hmemw with
              | head => exact False.elim (had rfl)
              | tail _ hw => exact Or.inr hw
          exact inSpan_mono linXorMod gs
            (fun g hg => inSpan_mem linXorMod gs' (List.mem_append_left _ hg))
            (hlin a v hm' ha1 hasw0)
      have hq' : ∀ a v, memGet mem' a = some v → ImInSpan gs' (qOfPoly v) := by
        intro a v hm'
        by_cases had : a = instDst inst
        · subst had; exact (hdst_props v hm').2
        · rw [hmem_ne had] at hm'
          exact imInSpan_mono (fun g hg => List.mem_append_left _ hg) (hq a v hm')
      obtain ⟨gsFinal, hlenF, hqF⟩ :=
        scratchpad_span_invariant S rest mem' finalMem cost' finalCost written' gs' hrun hvd' hunw' hlin' hq'
      refine ⟨gsFinal, ?_, hqF⟩
      simp only [traceCount, hs0]
      have hgslen : gs'.length = gs.length + newVecs.length := List.length_append
      omega

theorem traceQZeroAbove_ge_sub (S : Nat) (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    traceCount isQZero S (List.zip p.inputs (symbolicInputs 4)) p.ops ≥ 32 - S := by
  let initMem := List.zip p.inputs (symbolicInputs 4)
  let gs0 := scratchInitVecs S initMem
  obtain ⟨gsFinal, hlenF, hqF⟩ :=
    scratchpad_span_invariant S p.ops initMem finalMem 0 opsCost [] gs0 hrun
      (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1)
      (fun a v hm _ => (initMem_validDeg_and_qZero p.inputs a v hm).2)
      (fun a v hm ha1 hsw => by
        rcases hsw with hle | hw
        · exact inSpan_mem linXorMod gs0 (mem_scratchInitVecs S initMem ha1 hle hm)
        · cases hw)
      (fun a v hm r => by
        rw [(initMem_validDeg_and_qZero p.inputs a v hm).2]
        exact inSpan_zero linXorMod gs0)
  -- Show `ImInSpan gsFinal (omegaMat4 idMat4)`!
  obtain ⟨hlen_out, _, hnth_out⟩ := collectOutputs_props p.outputs hcol
  rw [expectedMatmulOutputs4_len] at hlen_out
  have hcout_im : ∀ i j : Fin 4, ImInSpan gsFinal (cOut i j) := by
    intro i j
    let idx := 4 * i.val + j.val
    have hidx : idx < p.outputs.length := by rw [hlen_out]; omega
    have hm := hnth_out idx hidx
    rw [← qOfPoly_expected i j]
    exact hqF _ _ hm
  have homega_im : ∀ r : Fin 32, InSpan linXorMod gsFinal (iota (omegaMat4 idMat4) r) := by
    intro r
    unfold omegaMat4
    suffices ∀ ls : List (Fin 16),
        InSpan linXorMod gsFinal (iota (ls.foldr (fun idx acc =>
          qAdd (qScale (idMat4 ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩)
                       (cOut ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩)) acc) qZero) r) by
      exact this (List.finRange 16)
    intro ls
    induction ls with
    | nil => exact inSpan_zero linXorMod gsFinal
    | cons idx tl ih =>
      simp only [List.foldr_cons]
      have hiota_add : ∀ x y : QuadForm, iota (qAdd x y) r = vAdd (iota x r) (iota y r) := fun _ _ => rfl
      rw [hiota_add]
      apply inSpan_add linXorMod gsFinal _ ih
      cases idMat4 ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩
      · exact inSpan_zero linXorMod gsFinal
      · have hsc : qScale true (cOut ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩) =
                   cOut ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩ := by
          funext a b; simp [qScale]
        rw [hsc]
        exact hcout_im _ _ r
  have hid : ∀ i j : Fin 4, matMul4 idMat4 idMat4 i j = idMat4 i j := by decide
  have h32 := invertible_mat4_imDim_32 hid hid gsFinal homega_im
  have hgs0 := scratchInitVecs_len_le S initMem
  omega

/-! ### Part 4: Backward `qLive` + Essential `.mul`s (`≥ 30`) + `lowPot` Potential -/

noncomputable def stepQLive (inst : Inst) (liveAfter : List Nat) : List Nat :=
  let rem := liveAfter.filter (fun a => decide (a ≠ instDst inst))
  match inst with
  | .copy _ s => if decide (instDst inst ∈ liveAfter) then s :: rem else liveAfter
  | .add _ s1 s2 => if decide (instDst inst ∈ liveAfter) then s1 :: s2 :: rem else liveAfter
  | .sub _ s1 s2 => if decide (instDst inst ∈ liveAfter) then s1 :: s2 :: rem else liveAfter
  | .mul _ _ _ => rem

noncomputable def qLiveBefore : List Inst → List Nat → List Nat
  | [], liveAfter => liveAfter
  | inst :: rest, outLive => stepQLive inst (qLiveBefore rest outLive)

noncomputable def collectEssMulWedges : Mem → List Inst → List Nat → List (LinVec × LinVec)
  | _, [], _ => []
  | mem, inst :: rest, outLive =>
    match stepInst mem 0 inst with
    | none => []
    | some (mem', _) =>
      let liveAfter := qLiveBefore rest outLive
      let tail := collectEssMulWedges mem' rest outLive
      match inst with
      | .mul d s1 s2 =>
        match memGet mem s1, memGet mem s2, memGet mem' d with
        | some v1, some v2, some prod =>
          if decide (d ∈ liveAfter ∧ qOfPoly prod ≠ qZero) then
            (lOfPoly v1, lOfPoly v2) :: tail
          else tail
        | _, _, _ => tail
      | _ => tail

theorem essMulWedges_span_outputs :
    ∀ (ops : List Inst) (mem finalMem : Mem) (cost finalCost : Nat)
      (outLive : List Nat) (initWedges : List (LinVec × LinVec)),
      runOps mem cost ops = some (finalMem, finalCost) →
      (∀ a v, memGet mem a = some v → ValidDeg v) →
      (∀ a ∈ qLiveBefore ops outLive, ∀ v, memGet mem a = some v →
        InSpan quadXorMod (initWedges.map (fun uv => wedge uv.1 uv.2)) (qOfPoly v)) →
      ∀ a ∈ outLive, ∀ v, memGet finalMem a = some v →
        InSpan quadXorMod ((initWedges ++ collectEssMulWedges mem ops outLive).map (fun uv => wedge uv.1 uv.2))
          (qOfPoly v)
  | [], mem, finalMem, cost, finalCost, outLive, initWedges, hrun, _, hlive => by
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, _⟩
    simpa [qLiveBefore, collectEssMulWedges] using hlive
  | inst :: rest, mem, finalMem, cost, finalCost, outLive, initWedges, hrun, hvd, hlive => by
    unfold runOps at hrun
    cases hs : stepInst mem cost inst with
    | none => simp [hs] at hrun
    | some mc =>
      rcases mc with ⟨mem', cost'⟩
      simp only [hs] at hrun
      obtain ⟨c0, hs0⟩ := stepInst_zero_of_some hs
      have hvd' := stepInst_preserves_validDeg hvd hs
      let liveAfter := qLiveBefore rest outLive
      let stepWedges : List (LinVec × LinVec) :=
        match inst with
        | .mul d s1 s2 =>
          match memGet mem s1, memGet mem s2, memGet mem' d with
          | some v1, some v2, some prod =>
            if decide (d ∈ liveAfter ∧ qOfPoly prod ≠ qZero) then [(lOfPoly v1, lOfPoly v2)] else []
          | _, _, _ => []
        | _ => []
      have hcoll_eq : collectEssMulWedges mem (inst :: rest) outLive =
          stepWedges ++ collectEssMulWedges mem' rest outLive := by
        simp only [collectEssMulWedges, hs0]
        cases inst with
        | copy _ _ => rfl
        | add _ _ _ => rfl
        | sub _ _ _ => rfl
        | mul d s1 s2 =>
          dsimp [stepWedges]
          cases memGet mem s1 <;> cases memGet mem s2 <;> cases memGet mem' d <;> simp
          split <;> rfl
      have hnext : ∀ a ∈ liveAfter, ∀ v, memGet mem' a = some v →
          InSpan quadXorMod ((initWedges ++ stepWedges).map (fun uv => wedge uv.1 uv.2)) (qOfPoly v) := by
        intro a ha v hm'
        have hmono : ∀ {q : QuadForm},
            InSpan quadXorMod (initWedges.map (fun uv => wedge uv.1 uv.2)) q →
            InSpan quadXorMod ((initWedges ++ stepWedges).map (fun uv => wedge uv.1 uv.2)) q := by
          intro q hq
          exact inSpan_mono quadXorMod _
            (fun g hg => inSpan_mem quadXorMod _ (by rw [List.map_append]; exact List.mem_append_left _ hg)) hq
        cases inst with
        | copy dst src =>
          unfold stepInst at hs; split at hs; { simp at hs }
          cases hm : memGet mem src with
          | none => simp [hm] at hs
          | some vs =>
            simp only [hm, Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, _⟩
            by_cases had : a = dst
            · subst had; rw [memGet_memSet_eq] at hm'; injection hm' with hv; subst hv
              apply hmono
              apply hlive src _ vs hm
              simp [qLiveBefore, stepQLive, instDst, decide_eq_true ha]
            · rw [memGet_memSet_ne _ _ had] at hm'
              apply hmono
              apply hlive a _ v hm'
              simp only [qLiveBefore, stepQLive, instDst]
              split
              · exact List.Mem.tail _ (by simp [List.mem_filter]; exact ⟨ha, had⟩)
              · exact ha
        | add dst s1 s2 =>
          unfold stepInst at hs; split at hs; { simp at hs }
          cases hm1 : memGet mem s1 with
          | none => simp [hm1] at hs
          | some v1 =>
            cases hm2 : memGet mem s2 with
            | none => simp [hm1, hm2] at hs
            | some v2 =>
              simp only [hm1, hm2, Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, _⟩
              by_cases had : a = dst
              · subst had; rw [memGet_memSet_eq] at hm'; injection hm' with hv; subst hv
                rw [qOfPoly_polyAdd]
                apply inSpan_add quadXorMod
                · apply hmono; apply hlive s1 _ v1 hm1
                  simp [qLiveBefore, stepQLive, instDst, decide_eq_true ha]
                · apply hmono; apply hlive s2 _ v2 hm2
                  simp [qLiveBefore, stepQLive, instDst, decide_eq_true ha]
              · rw [memGet_memSet_ne _ _ had] at hm'
                apply hmono; apply hlive a _ v hm'
                simp only [qLiveBefore, stepQLive, instDst]
                split
                · exact List.Mem.tail _ (List.Mem.tail _ (by simp [List.mem_filter]; exact ⟨ha, had⟩))
                · exact ha
        | sub dst s1 s2 =>
          unfold stepInst at hs; split at hs; { simp at hs }
          cases hm1 : memGet mem s1 with
          | none => simp [hm1] at hs
          | some v1 =>
            cases hm2 : memGet mem s2 with
            | none => simp [hm1, hm2] at hs
            | some v2 =>
              simp only [hm1, hm2, Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, _⟩
              by_cases had : a = dst
              · subst had; rw [memGet_memSet_eq] at hm'; injection hm' with hv; subst hv
                rw [qOfPoly_polySub]
                apply inSpan_add quadXorMod
                · apply hmono; apply hlive s1 _ v1 hm1
                  simp [qLiveBefore, stepQLive, instDst, decide_eq_true ha]
                · apply hmono; apply hlive s2 _ v2 hm2
                  simp [qLiveBefore, stepQLive, instDst, decide_eq_true ha]
              · rw [memGet_memSet_ne _ _ had] at hm'
                apply hmono; apply hlive a _ v hm'
                simp only [qLiveBefore, stepQLive, instDst]
                split
                · exact List.Mem.tail _ (List.Mem.tail _ (by simp [List.mem_filter]; exact ⟨ha, had⟩))
                · exact ha
        | mul dst s1 s2 =>
          unfold stepInst at hs; split at hs; { simp at hs }
          cases hm1 : memGet mem s1 with
          | none => simp [hm1] at hs
          | some v1 =>
            cases hm2 : memGet mem s2 with
            | none => simp [hm1, hm2] at hs
            | some v2 =>
              cases hpm : polyMulChecked v1 v2 with
              | none => simp [hm1, hm2, hpm] at hs
              | some prod =>
                simp only [hm1, hm2, hpm, Option.some.injEq, Prod.mk.injEq] at hs
                rcases hs with ⟨rfl, _⟩
                obtain ⟨_, _, hqw, _⟩ := polyMulChecked_props (hvd s1 v1 hm1) (hvd s2 v2 hm2) hpm
                by_cases had : a = dst
                · subst had; rw [memGet_memSet_eq] at hm'; injection hm' with hv; subst hv
                  by_cases hqz : qOfPoly prod = qZero
                  · rw [hqz]; exact inSpan_zero quadXorMod _
                  · have hcond : decide (a ∈ liveAfter ∧ qOfPoly prod ≠ qZero) = true :=
                      decide_eq_true ⟨ha, hqz⟩
                    have hsw : stepWedges = [(lOfPoly v1, lOfPoly v2)] := by
                      dsimp [stepWedges]
                      simp [hm1, hm2, memGet_memSet_eq, hcond]
                    rw [hsw, hqw]
                    apply inSpan_mem quadXorMod
                    rw [List.map_append]; apply List.mem_append_right; simp
                · rw [memGet_memSet_ne _ _ had] at hm'
                  apply hmono; apply hlive a _ v hm'
                  simp [qLiveBefore, stepQLive, instDst, List.mem_filter]
                  exact ⟨ha, had⟩
      have ih := essMulWedges_span_outputs rest mem' finalMem cost' finalCost outLive
        (initWedges ++ stepWedges) hrun hvd' hnext
      rw [hcoll_eq, ← List.append_assoc]
      exact ih

theorem essMulWedges_len_ge_30 (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    (collectEssMulWedges (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs).length ≥ 30 := by
  let initMem := List.zip p.inputs (symbolicInputs 4)
  have hsp := essMulWedges_span_outputs p.ops initMem finalMem 0 opsCost p.outputs [] hrun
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

theorem traceQZeroAbove_0_ge_two_mul_ess :
    ∀ (ops : List Inst) (mem finalMem : Mem) (cost finalCost : Nat) (outLive : List Nat),
      runOps mem cost ops = some (finalMem, finalCost) →
      (∀ a v, memGet mem a = some v → ValidDeg v) →
      traceCount isQZero 0 mem ops ≥ 2 * (collectEssMulWedges mem ops outLive).length
  | [], _, _, _, _, _, _, _ => by simp [traceCount, collectEssMulWedges]
  | inst :: rest, mem, finalMem, cost, finalCost, outLive, hrun, hvd => by
    unfold runOps at hrun
    cases hs : stepInst mem cost inst with
    | none => simp [hs] at hrun
    | some mc =>
      rcases mc with ⟨mem', cost'⟩
      simp only [hs] at hrun
      obtain ⟨c0, hs0⟩ := stepInst_zero_of_some hs
      have hvd' := stepInst_preserves_validDeg hvd hs
      have ih := traceQZeroAbove_0_ge_two_mul_ess rest mem' finalMem cost' finalCost outLive hrun hvd'
      simp only [traceCount, collectEssMulWedges, hs0]
      cases inst with
      | copy _ _ => omega
      | add _ _ _ => omega
      | sub _ _ _ => omega
      | mul d s1 s2 =>
        obtain ⟨_, hsrcs⟩ := stepInst_srcs_pos hs
        unfold stepInst at hs; split at hs; { simp at hs }
        cases hm1 : memGet mem s1 with
        | none => simp [hm1] at hs
        | some v1 =>
          cases hm2 : memGet mem s2 with
          | none => simp [hm1, hm2] at hs
          | some v2 =>
            cases hpm : polyMulChecked v1 v2 with
            | none => simp [hm1, hm2, hpm] at hs
            | some prod =>
              simp only [hm1, hm2, hpm, Option.some.injEq, Prod.mk.injEq] at hs
              rcases hs with ⟨rfl, _⟩
              simp only [memGet_memSet_eq]
              split
              · next hcond =>
                obtain ⟨_, hqne⟩ := of_decide_eq_true hcond
                obtain ⟨hq1z, hq2z⟩ := (polyMulChecked_props (hvd s1 v1 hm1) (hvd s2 v2 hm2) hpm).2.2.2 hqne
                have hs1pos : s1 > 0 := by have := (hsrcs s1 (by simp [instSrcs])).1; omega
                have hs2pos : s2 > 0 := by have := (hsrcs s2 (by simp [instSrcs])).1; omega
                have hr2 : readPredCount isQZero 0 mem [s1, s2] = 2 := by
                  simp [readPredCount, sumList, hm1, hm2, isQZero, hs1pos, hs2pos, hq1z, hq2z, b2n]
                simp only [instSrcs, hr2, List.length_cons]
                omega
              · omega

def isLowCell (mem : Mem) (a : Nat) : Prop :=
  ∃ v, memGet mem a = some v ∧ isLowQ v

noncomputable def lowPot (mem : Mem) (live : List Nat) : Nat :=
  ((dedupNat live).filter (fun a => decide (isLowCell mem a))).length

theorem lowPot_step_telescoping :
    ∀ (ops : List Inst) (mem finalMem : Mem) (cost finalCost : Nat) (outLive : List Nat),
      runOps mem cost ops = some (finalMem, finalCost) →
      (∀ a v, memGet mem a = some v → ValidDeg v) →
      lowPot mem (qLiveBefore ops outLive) + (collectEssMulWedges mem ops outLive).length ≤
        lowPot finalMem outLive + traceCount isLowQ 0 mem ops
  | [], mem, finalMem, _, _, outLive, hrun, _ => by
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, _⟩
    simp [qLiveBefore, collectEssMulWedges, traceCount]
  | inst :: rest, mem, finalMem, cost, finalCost, outLive, hrun, hvd => by
    unfold runOps at hrun
    cases hs : stepInst mem cost inst with
    | none => simp [hs] at hrun
    | some mc =>
      rcases mc with ⟨mem', cost'⟩
      simp only [hs] at hrun
      obtain ⟨c0, hs0⟩ := stepInst_zero_of_some hs
      obtain ⟨_, hsrcs⟩ := stepInst_srcs_pos hs
      have hvd' := stepInst_preserves_validDeg hvd hs
      have ih := lowPot_step_telescoping rest mem' finalMem cost' finalCost outLive hrun hvd'
      let liveAfter := qLiveBefore rest outLive
      let liveBefore := stepQLive inst liveAfter
      let L_before := (dedupNat liveBefore).filter (fun a => decide (isLowCell mem a))
      let L_after := (dedupNat liveAfter).filter (fun a => decide (isLowCell mem' a))
      have hnd_before : NoDup L_before := noDup_filter _ (noDup_dedupNat _)
      have hmem_ne : ∀ {a : Nat}, a ≠ instDst inst → memGet mem' a = memGet mem a := by
        intro a had
        cases inst <;> unfold stepInst at hs <;> simp only [instDst] at had
        · split at hs; { simp at hs }
          cases hm : memGet mem _ <;> simp [hm] at hs
          rcases hs with ⟨rfl, _⟩; exact memGet_memSet_ne _ _ had
        · split at hs; { simp at hs }
          cases hm1 : memGet mem _ <;> cases hm2 : memGet mem _ <;> simp [hm1, hm2] at hs
          rcases hs with ⟨rfl, _⟩; exact memGet_memSet_ne _ _ had
        · split at hs; { simp at hs }
          cases hm1 : memGet mem _ <;> cases hm2 : memGet mem _ <;> simp [hm1, hm2] at hs
          rcases hs with ⟨rfl, _⟩; exact memGet_memSet_ne _ _ had
        · split at hs; { simp at hs }
          cases hm1 : memGet mem _ <;> cases hm2 : memGet mem _ <;> simp [hm1, hm2] at hs
          cases hpm : polyMulChecked _ _ <;> simp [hpm] at hs
          rcases hs with ⟨rfl, _⟩; exact memGet_memSet_ne _ _ had
      simp only [qLiveBefore, collectEssMulWedges, traceCount, hs0]
      -- Case split on whether `inst` is an essential productive `.mul` or not!
      have hstep_ineq :
          L_before.length +
          (match inst with
           | .mul d s1 s2 =>
             match memGet mem s1, memGet mem s2, memGet mem' d with
             | some _, some _, some prod => if decide (d ∈ liveAfter ∧ qOfPoly prod ≠ qZero) then 1 else 0
             | _, _, _ => 0
           | _ => 0) ≤
          L_after.length + readPredCount isLowQ 0 mem (instSrcs inst) := by
        cases inst with
        | mul d s1 s2 =>
          have hl_eq : liveBefore = liveAfter.filter (fun a => decide (a ≠ d)) := rfl
          unfold stepInst at hs; split at hs; { simp at hs }
          cases hm1 : memGet mem s1 with
          | none => simp [hm1] at hs
          | some v1 =>
            cases hm2 : memGet mem s2 with
            | none => simp [hm1, hm2] at hs
            | some v2 =>
              cases hpm : polyMulChecked v1 v2 with
              | none => simp [hm1, hm2, hpm] at hs
              | some prod =>
                have hmem_d : memGet mem' d = some prod := by
                  simp only [hm1, hm2, hpm, Option.some.injEq, Prod.mk.injEq] at hs
                  rcases hs with ⟨rfl, _⟩; exact memGet_memSet_eq _ _ _
                simp only [hm1, hm2, hmem_d]
                have hsub_base : ∀ a ∈ L_before, a ∈ L_after ∧ a ≠ d := by
                  intro a ha
                  obtain ⟨hadup, hlow⟩ := mem_filter_imp _ ha
                  rw [mem_dedupNat, hl_eq, List.mem_filter] at hadup
                  obtain ⟨halive, hane⟩ := hadup
                  have had : a ≠ d := of_decide_eq_true hane
                  have hlow_a : isLowCell mem a := of_decide_eq_true hlow
                  have hlow_a' : isLowCell mem' a := by
                    unfold isLowCell at hlow_a ⊢
                    rw [hmem_ne had]; exact hlow_a
                  refine ⟨?_, had⟩
                  -- show `a ∈ L_after`
                  have hmem_filt : ∀ {x : Nat} {xs : List Nat} {p : Nat → Bool},
                      x ∈ xs → p x = true → x ∈ xs.filter p := by
                    intro x xs p hxin hpx
                    induction xs with
                    | nil => cases hxin
                    | cons y ys ihy =>
                      simp only [List.filter]
                      cases hxin with
                      | head => simp [hpx]
                      | tail _ hyin => split <;> simp [ihy hyin]
                  exact hmem_filt (mem_dedupNat.mpr halive) (decide_eq_true hlow_a')
                split
                · next hcond =>
                  obtain ⟨hdlive, hqne⟩ := of_decide_eq_true hcond
                  obtain ⟨_, _, hqw, _⟩ := polyMulChecked_props (hvd s1 v1 hm1) (hvd s2 v2 hm2) hpm
                  have hd_low : isLowCell mem' d :=
                    ⟨prod, hmem_d, hqne, by rw [hqw]; exact imDimLe_wedge _ _⟩
                  have hd_in_after : d ∈ L_after := by
                    have hmem_filt : ∀ {x : Nat} {xs : List Nat} {p : Nat → Bool},
                        x ∈ xs → p x = true → x ∈ xs.filter p := by
                      intro x xs p hxin hpx
                      induction xs with
                      | nil => cases hxin
                      | cons y ys ihy =>
                        simp only [List.filter]
                        cases hxin with
                        | head => simp [hpx]
                        | tail _ hyin => split <;> simp [ihy hyin]
                    exact hmem_filt (mem_dedupNat.mpr hdlive) (decide_eq_true hd_low)
                  have hd_not_before : d ∉ L_before := fun hdb => (hsub_base d hdb).2 rfl
                  have hnd_cons : NoDup (d :: L_before) := ⟨hd_not_before, hnd_before⟩
                  have hle := noDup_sublist_le 0 hnd_cons (ys := L_after) (fun x hx => by
                    cases hx with
                    | head => exact hd_in_after
                    | tail _ hxb => exact (hsub_base x hxb).1)
                  simp at hle; omega
                · have hle := noDup_sublist_le 0 hnd_before (ys := L_after) (fun x hx => (hsub_base x hx).1)
                  omega
        | copy d s =>
          let lowSrcs := (instSrcs (.copy d s)).filter (fun x => decide (isLowCell mem x))
          have hlowSrcs_len : lowSrcs.length = readPredCount isLowQ 0 mem (instSrcs (.copy d s)) := by
            have hspos : s > 0 := by have := (hsrcs s (by simp [instSrcs])).1; omega
            obtain ⟨vs, hvs⟩ := (hsrcs s (by simp [instSrcs])).2
            simp [lowSrcs, instSrcs, readPredCount, sumList, hvs, hspos, isLowCell, b2n]
            by_cases hl : isLowQ vs <;> simp [hl]
          have hsub : ∀ a ∈ L_before, a ∈ lowSrcs ++ L_after := by
            intro a ha
            obtain ⟨hadup, hlow⟩ := mem_filter_imp _ ha
            rw [mem_dedupNat] at hadup
            have hlow_a : isLowCell mem a := of_decide_eq_true hlow
            by_cases hrem : a ∈ liveAfter ∧ a ≠ d
            · apply List.mem_append_right
              have hlow_a' : isLowCell mem' a := by
                unfold isLowCell at hlow_a ⊢; rw [hmem_ne hrem.2]; exact hlow_a
              have hmem_filt : ∀ {x : Nat} {xs : List Nat} {p : Nat → Bool},
                  x ∈ xs → p x = true → x ∈ xs.filter p := by
                intro x xs p hxin hpx
                induction xs with
                | nil => cases hxin
                | cons y ys ihy =>
                  simp only [List.filter]
                  cases hxin with
                  | head => simp [hpx]
                  | tail _ hyin => split <;> simp [ihy hyin]
              exact hmem_filt (mem_dedupNat.mpr hrem.1) (decide_eq_true hlow_a')
            · apply List.mem_append_left
              dsimp [liveBefore, stepQLive, instDst] at hadup
              split at hadup
              · cases hadup with
                | head =>
                  simp [lowSrcs, instSrcs, decide_eq_true hlow_a]
                | tail _ hfilt =>
                  rw [List.mem_filter] at hfilt
                  exact False.elim (hrem ⟨hfilt.1, of_decide_eq_true hfilt.2⟩)
              · next hnotd =>
                have had : a ≠ d := fun he => by subst he; exact hnotd (decide_eq_true hadup)
                exact False.elim (hrem ⟨hadup, had⟩)
          have hle := noDup_sublist_le 0 hnd_before hsub
          rw [List.length_append, hlowSrcs_len] at hle
          omega
        | add d s1 s2 =>
          let lowSrcs := (instSrcs (.add d s1 s2)).filter (fun x => decide (isLowCell mem x))
          have hlowSrcs_len : lowSrcs.length = readPredCount isLowQ 0 mem (instSrcs (.add d s1 s2)) := by
            have hs1pos : s1 > 0 := by have := (hsrcs s1 (by simp [instSrcs])).1; omega
            have hs2pos : s2 > 0 := by have := (hsrcs s2 (by simp [instSrcs])).1; omega
            obtain ⟨v1, hv1⟩ := (hsrcs s1 (by simp [instSrcs])).2
            obtain ⟨v2, hv2⟩ := (hsrcs s2 (by simp [instSrcs])).2
            simp [lowSrcs, instSrcs, readPredCount, sumList, hv1, hv2, hs1pos, hs2pos, isLowCell, b2n]
            by_cases hl1 : isLowQ v1 <;> by_cases hl2 : isLowQ v2 <;> simp [hl1, hl2] <;> omega
          have hsub : ∀ a ∈ L_before, a ∈ lowSrcs ++ L_after := by
            intro a ha
            obtain ⟨hadup, hlow⟩ := mem_filter_imp _ ha
            rw [mem_dedupNat] at hadup
            have hlow_a : isLowCell mem a := of_decide_eq_true hlow
            by_cases hrem : a ∈ liveAfter ∧ a ≠ d
            · apply List.mem_append_right
              have hlow_a' : isLowCell mem' a := by
                unfold isLowCell at hlow_a ⊢; rw [hmem_ne hrem.2]; exact hlow_a
              have hmem_filt : ∀ {x : Nat} {xs : List Nat} {p : Nat → Bool},
                  x ∈ xs → p x = true → x ∈ xs.filter p := by
                intro x xs p hxin hpx
                induction xs with
                | nil => cases hxin
                | cons y ys ihy =>
                  simp only [List.filter]
                  cases hxin with
                  | head => simp [hpx]
                  | tail _ hyin => split <;> simp [ihy hyin]
              exact hmem_filt (mem_dedupNat.mpr hrem.1) (decide_eq_true hlow_a')
            · apply List.mem_append_left
              dsimp [liveBefore, stepQLive, instDst] at hadup
              split at hadup
              · cases hadup with
                | head => simp [lowSrcs, instSrcs, decide_eq_true hlow_a]
                | tail _ htl =>
                  cases htl with
                  | head =>
                    simp only [lowSrcs, instSrcs, List.filter]
                    split <;> simp [decide_eq_true hlow_a]
                  | tail _ hfilt =>
                    rw [List.mem_filter] at hfilt
                    exact False.elim (hrem ⟨hfilt.1, of_decide_eq_true hfilt.2⟩)
              · next hnotd =>
                have had : a ≠ d := fun he => by subst he; exact hnotd (decide_eq_true hadup)
                exact False.elim (hrem ⟨hadup, had⟩)
          have hle := noDup_sublist_le 0 hnd_before hsub
          rw [List.length_append, hlowSrcs_len] at hle
          omega
        | sub d s1 s2 =>
          let lowSrcs := (instSrcs (.sub d s1 s2)).filter (fun x => decide (isLowCell mem x))
          have hlowSrcs_len : lowSrcs.length = readPredCount isLowQ 0 mem (instSrcs (.sub d s1 s2)) := by
            have hs1pos : s1 > 0 := by have := (hsrcs s1 (by simp [instSrcs])).1; omega
            have hs2pos : s2 > 0 := by have := (hsrcs s2 (by simp [instSrcs])).1; omega
            obtain ⟨v1, hv1⟩ := (hsrcs s1 (by simp [instSrcs])).2
            obtain ⟨v2, hv2⟩ := (hsrcs s2 (by simp [instSrcs])).2
            simp [lowSrcs, instSrcs, readPredCount, sumList, hv1, hv2, hs1pos, hs2pos, isLowCell, b2n]
            by_cases hl1 : isLowQ v1 <;> by_cases hl2 : isLowQ v2 <;> simp [hl1, hl2] <;> omega
          have hsub : ∀ a ∈ L_before, a ∈ lowSrcs ++ L_after := by
            intro a ha
            obtain ⟨hadup, hlow⟩ := mem_filter_imp _ ha
            rw [mem_dedupNat] at hadup
            have hlow_a : isLowCell mem a := of_decide_eq_true hlow
            by_cases hrem : a ∈ liveAfter ∧ a ≠ d
            · apply List.mem_append_right
              have hlow_a' : isLowCell mem' a := by
                unfold isLowCell at hlow_a ⊢; rw [hmem_ne hrem.2]; exact hlow_a
              have hmem_filt : ∀ {x : Nat} {xs : List Nat} {p : Nat → Bool},
                  x ∈ xs → p x = true → x ∈ xs.filter p := by
                intro x xs p hxin hpx
                induction xs with
                | nil => cases hxin
                | cons y ys ihy =>
                  simp only [List.filter]
                  cases hxin with
                  | head => simp [hpx]
                  | tail _ hyin => split <;> simp [ihy hyin]
              exact hmem_filt (mem_dedupNat.mpr hrem.1) (decide_eq_true hlow_a')
            · apply List.mem_append_left
              dsimp [liveBefore, stepQLive, instDst] at hadup
              split at hadup
              · cases hadup with
                | head => simp [lowSrcs, instSrcs, decide_eq_true hlow_a]
                | tail _ htl =>
                  cases htl with
                  | head =>
                    simp only [lowSrcs, instSrcs, List.filter]
                    split <;> simp [decide_eq_true hlow_a]
                  | tail _ hfilt =>
                    rw [List.mem_filter] at hfilt
                    exact False.elim (hrem ⟨hfilt.1, of_decide_eq_true hfilt.2⟩)
              · next hnotd =>
                have had : a ≠ d := fun he => by subst he; exact hnotd (decide_eq_true hadup)
                exact False.elim (hrem ⟨hadup, had⟩)
          have hle := noDup_sublist_le 0 hnd_before hsub
          rw [List.length_append, hlowSrcs_len] at hle
          omega
      -- Combine `hstep_ineq` and `ih`!
      have hlen_case : (match inst with
          | .mul d s1 s2 =>
            match memGet mem s1, memGet mem s2, memGet mem' d with
            | some v1, some v2, some prod =>
              if decide (d ∈ liveAfter ∧ qOfPoly prod ≠ qZero) then
                (lOfPoly v1, lOfPoly v2) :: collectEssMulWedges mem' rest outLive
              else collectEssMulWedges mem' rest outLive
            | _, _, _ => collectEssMulWedges mem' rest outLive
          | _ => collectEssMulWedges mem' rest outLive).length =
          (match inst with
           | .mul d s1 s2 =>
             match memGet mem s1, memGet mem s2, memGet mem' d with
             | some _, some _, some prod => if decide (d ∈ liveAfter ∧ qOfPoly prod ≠ qZero) then 1 else 0
             | _, _, _ => 0
           | _ => 0) + (collectEssMulWedges mem' rest outLive).length := by
        cases inst with
        | copy _ _ => simp
        | add _ _ _ => simp
        | sub _ _ _ => simp
        | mul d s1 s2 =>
          cases memGet mem s1 <;> cases memGet mem s2 <;> cases memGet mem' d <;> simp
          split <;> simp <;> omega
      rw [hlen_case]
      change L_before.length + _ ≤ _
      change L_after.length + _ ≤ _ at ih
      omega

theorem traceLowQAbove_0_ge_30 (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    traceCount isLowQ 0 (List.zip p.inputs (symbolicInputs 4)) p.ops ≥ 30 := by
  let initMem := List.zip p.inputs (symbolicInputs 4)
  have htel := lowPot_step_telescoping p.ops initMem finalMem 0 opsCost p.outputs hrun
    (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1)
  have h30 := essMulWedges_len_ge_30 p hrun hcol
  have hpot_init : lowPot initMem (qLiveBefore p.ops p.outputs) = 0 := by
    unfold lowPot
    suffices ∀ xs : List Nat, xs.filter (fun a => decide (isLowCell initMem a)) = [] by
      rw [this]; rfl
    intro xs
    induction xs with
    | nil => rfl
    | cons x tl ih =>
      have hnl : ¬ isLowCell initMem x := by
        rintro ⟨v, hm, hqne, _⟩
        exact hqne (initMem_validDeg_and_qZero p.inputs x v hm).2
      simp [List.filter, hnl, ih]
  have hpot_final : lowPot finalMem p.outputs = 0 := by
    obtain ⟨hlen, _, hnth⟩ := collectOutputs_props p.outputs hcol
    rw [expectedMatmulOutputs4_len] at hlen
    unfold lowPot
    suffices ∀ xs : List Nat, (∀ x ∈ xs, x ∈ p.outputs) →
        xs.filter (fun a => decide (isLowCell finalMem a)) = [] by
      rw [this (dedupNat p.outputs) (fun x hx => mem_dedupNat.mp hx)]; rfl
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons x tl ih =>
      have hxout := hxs x (List.Mem.head _)
      have hex_idx : ∃ idx, idx < p.outputs.length ∧ nthDef 0 p.outputs idx = x := by
        induction p.outputs with
        | nil => cases hxout
        | cons y ys ihy =>
          cases hxout with
          | head => exact ⟨0, by simp, rfl⟩
          | tail _ hm =>
            obtain ⟨k, hk, he⟩ := ihy hm
            exact ⟨k + 1, by simp; omega, he⟩
      obtain ⟨idx, hidx, rfl⟩ := hex_idx
      have hm_final := hnth idx hidx
      rw [hlen] at hidx
      have hnl : ¬ isLowCell finalMem (nthDef 0 p.outputs idx) := by
        rintro ⟨v, hm, _, hd2⟩
        rw [hm_final] at hm; injection hm with rfl
        have hq_eq : qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx) = omegaMask (pow2 idx) := by
          have h1 : idx = 4 * (idx / 4) + idx % 4 := by omega
          have h2 : qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx) = cOutIdx ⟨idx, hidx⟩ := by
            conv => lhs; rw [h1]
            exact qOfPoly_expected ⟨idx / 4, by omega⟩ ⟨idx % 4, by omega⟩
          have h3 : ∀ (f : Fin 16), omegaMask (pow2 f.val) = cOutIdx f := by
            -- Prove `comb quadXorMod cOutList (pow2 k) = nthDef qZero cOutList k`!
            have hcomb_pow : ∀ (ws : List QuadForm) (k : Nat), k < ws.length →
                comb quadXorMod ws (pow2 k) = nthDef qZero ws k := by
              intro ws
              induction ws with
              | nil => intro _ hk; simp at hk
              | cons w ws' ihw =>
                intro k hk
                cases k with
                | zero => simp [pow2, comb, comb_zero, quadXorMod.add_zero, nthDef]
                | succ k' =>
                  simp only [pow2, comb, nthDef]
                  have hmod : (2 * pow2 k') % 2 = 0 := by omega
                  have hdiv : (2 * pow2 k') / 2 = pow2 k' := by omega
                  simp [hmod, hdiv, ihw k' (by simp at hk; omega)]
            intro f
            unfold omegaMask
            have hclen : cOutList.length = 16 := by decide
            rw [hcomb_pow cOutList f.val (by rw [hclen]; exact f.isLt)]
            revert f; decide
          rw [h2, ← h3 ⟨idx, hidx⟩]
        rw [hq_eq] at hd2
        exact omegaMask_not_imDimLe_7 (pow2_strict_mono hidx) (pow2_pos idx) (imDimLe_mono (by omega) hd2)
      simp [List.filter, hnl, ih (fun y hy => hxs y (List.Mem.tail _ hy))]
  omega

/-! ### Part 5: Forward `H_3` Creation Hierarchy (`traceHighQAbove 0 ≥ 32` & `traceQNonZeroAbove 1 ≥ 25`) -/

def isH3 (q : QuadForm) : Prop := ¬ ImDimLe q 2
def isH5 (q : QuadForm) : Prop := ¬ ImDimLe q 4

theorem isH3_of_isH5 {q : QuadForm} (h : isH5 q) : isH3 q :=
  fun hd2 => h (imDimLe_mono (by omega) hd2)

structure CreationRec where
  q  : QuadForm
  q1 : QuadForm
  q2 : QuadForm

def recHighCost (r : CreationRec) : Nat :=
  b2n (decide (isH3 r.q1)) + b2n (decide (isH3 r.q2))

noncomputable def buildCreations : Mem → List QuadForm → List Inst → List CreationRec
  | _, _, [] => []
  | mem, seen, inst :: rest =>
    match stepInst mem 0 inst with
    | none => []
    | some (mem', _) =>
      match inst with
      | .add d s1 s2 | .sub d s1 s2 =>
        match memGet mem s1, memGet mem s2, memGet mem' d with
        | some v1, some v2, some vd =>
          let q := qOfPoly vd
          if decide (isH3 q ∧ q ∉ seen) then
            ⟨q, qOfPoly v1, qOfPoly v2⟩ :: buildCreations mem' (seen ++ [q]) rest
          else buildCreations mem' seen rest
        | _, _, _ => buildCreations mem' seen rest
      | _ => buildCreations mem' seen rest

/-- Structural validity of a chronological creation log `recs` starting after `seen`. -/
def ValidCreationLog : List QuadForm → List CreationRec → Prop
  | _, [] => True
  | seen, r :: rest =>
    isH3 r.q ∧
    r.q ∉ seen ∧
    r.q = qAdd r.q1 r.q2 ∧
    r.q1 ≠ qZero ∧
    r.q2 ≠ qZero ∧
    (isH3 r.q1 → r.q1 ∈ seen) ∧
    (isH3 r.q2 → r.q2 ∈ seen) ∧
    ValidCreationLog (seen ++ [r.q]) rest

theorem validCreationLog_noDup :
    ∀ (recs : List CreationRec) (seen : List QuadForm),
      ValidCreationLog seen recs →
      (∀ r ∈ recs, r.q ∉ seen) ∧ NoDup (recs.map CreationRec.q)
  | [], _, _ => ⟨fun _ h => by cases h, trivial⟩
  | r :: rest, seen, ⟨_, hnot, _, _, _, _, _, hrest⟩ => by
    obtain ⟨hall, hnd⟩ := validCreationLog_noDup rest (seen ++ [r.q]) hrest
    refine ⟨?_, ?_, hnd⟩
    · intro x hx
      cases hx with
      | head => exact hnot
      | tail _ hxr =>
        intro hxs
        exact hall x hxr (List.mem_append_left _ hxs)
    · intro hmem
      simp only [List.mem_map] at hmem
      obtain ⟨x, hxr, hxeq⟩ := hmem
      exact hall x hxr (by rw [hxeq]; exact List.mem_append_right _ (List.Mem.head _))

theorem buildCreations_props :
    ∀ (ops : List Inst) (mem finalMem : Mem) (cost finalCost : Nat) (seen : List QuadForm),
      runOps mem cost ops = some (finalMem, finalCost) →
      (∀ a v, memGet mem a = some v → ValidDeg v) →
      (∀ a v, memGet mem a = some v → isH3 (qOfPoly v) → qOfPoly v ∈ seen) →
      let recs := buildCreations mem seen ops
      ValidCreationLog seen recs ∧
      (∀ a v, memGet finalMem a = some v → isH3 (qOfPoly v) → qOfPoly v ∈ seen ++ recs.map CreationRec.q) ∧
      traceCount isQNonZero 1 mem ops ≥ recs.length ∧
      traceCount isHighQ 0 mem ops ≥ sumList recHighCost recs
  | [], mem, finalMem, _, _, seen, hrun, _, hseen => by
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, _⟩
    simp only [buildCreations, List.map_nil, List.append_nil, traceCount, sumList, List.length_nil]
    exact ⟨trivial, hseen, Nat.le_refl 0, Nat.le_refl 0⟩
  | inst :: rest, mem, finalMem, cost, finalCost, seen, hrun, hvd, hseen => by
    unfold runOps at hrun
    cases hs : stepInst mem cost inst with
    | none => simp [hs] at hrun
    | some mc =>
      rcases mc with ⟨mem', cost'⟩
      simp only [hs] at hrun
      obtain ⟨c0, hs0⟩ := stepInst_zero_of_some hs
      obtain ⟨_, hsrcs⟩ := stepInst_srcs_pos hs
      have hvd' := stepInst_preserves_validDeg hvd hs
      cases inst with
      | copy d s =>
        have hseen' : ∀ a v, memGet mem' a = some v → isH3 (qOfPoly v) → qOfPoly v ∈ seen := by
          unfold stepInst at hs; split at hs; { simp at hs }
          cases hm : memGet mem s with
          | none => simp [hm] at hs
          | some vs =>
            simp only [hm, Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, _⟩
            intro a v hm' hh3
            by_cases had : a = d
            · subst had; rw [memGet_memSet_eq] at hm'; injection hm' with rfl; exact hseen s v hm hh3
            · rw [memGet_memSet_ne _ _ had] at hm'; exact hseen a v hm' hh3
        obtain ⟨hvlog, hfin, hqnz, hhi⟩ := buildCreations_props rest mem' finalMem cost' finalCost seen hrun hvd' hseen'
        simp only [buildCreations, traceCount, hs0]
        exact ⟨hvlog, hfin, by omega, by omega⟩
      | mul d s1 s2 =>
        have hseen' : ∀ a v, memGet mem' a = some v → isH3 (qOfPoly v) → qOfPoly v ∈ seen := by
          unfold stepInst at hs; split at hs; { simp at hs }
          cases hm1 : memGet mem s1 with
          | none => simp [hm1] at hs
          | some v1 =>
            cases hm2 : memGet mem s2 with
            | none => simp [hm1, hm2] at hs
            | some v2 =>
              cases hpm : polyMulChecked v1 v2 with
              | none => simp [hm1, hm2, hpm] at hs
              | some prod =>
                simp only [hm1, hm2, hpm, Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, _⟩
                obtain ⟨_, _, hqw, _⟩ := polyMulChecked_props (hvd s1 v1 hm1) (hvd s2 v2 hm2) hpm
                intro a v hm' hh3
                by_cases had : a = d
                · subst had; rw [memGet_memSet_eq] at hm'; injection hm' with rfl
                  exact False.elim (hh3 (by rw [hqw]; exact imDimLe_wedge _ _))
                · rw [memGet_memSet_ne _ _ had] at hm'; exact hseen a v hm' hh3
        obtain ⟨hvlog, hfin, hqnz, hhi⟩ := buildCreations_props rest mem' finalMem cost' finalCost seen hrun hvd' hseen'
        simp only [buildCreations, traceCount, hs0]
        exact ⟨hvlog, hfin, by omega, by omega⟩
      | add d s1 s2 =>
        unfold stepInst at hs; split at hs; { simp at hs }
        cases hm1 : memGet mem s1 with
        | none => simp [hm1] at hs
        | some v1 =>
          cases hm2 : memGet mem s2 with
          | none => simp [hm1, hm2] at hs
          | some v2 =>
            have hmem_d : memGet mem' d = some (polyAdd v1 v2) := by
              simp only [hm1, hm2, Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, _⟩
              exact memGet_memSet_eq _ _ _
            have hmem_ne : ∀ {a : Nat}, a ≠ d → memGet mem' a = memGet mem a := by
              intro a had
              simp only [hm1, hm2, Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, _⟩
              exact memGet_memSet_ne _ _ had
            simp only [buildCreations, traceCount, hs0, hm1, hm2, hmem_d]
            let q := qOfPoly (polyAdd v1 v2)
            have hq_eq : q = qAdd (qOfPoly v1) (qOfPoly v2) := qOfPoly_polyAdd v1 v2
            by_cases hnew : isH3 q ∧ q ∉ seen
            · have hd_new : decide (isH3 q ∧ q ∉ seen) = true := decide_eq_true hnew
              simp only [hd_new, ↓reduceIte]
              have hq1_ne : qOfPoly v1 ≠ qZero := by
                intro hz
                have hq2 : q = qOfPoly v2 := by rw [hq_eq, hz, quadXorMod.zero_add]
                have hh3_2 : isH3 (qOfPoly v2) := by rw [← hq2]; exact hnew.1
                exact hnew.2 (by rw [hq2]; exact hseen s2 v2 hm2 hh3_2)
              have hq2_ne : qOfPoly v2 ≠ qZero := by
                intro hz
                have hq1 : q = qOfPoly v1 := by rw [hq_eq, hz, quadXorMod.add_zero]
                have hh3_1 : isH3 (qOfPoly v1) := by rw [← hq1]; exact hnew.1
                exact hnew.2 (by rw [hq1]; exact hseen s1 v1 hm1 hh3_1)
              have hs12_ne : s1 ≠ s2 := by
                intro heq; subst heq; rw [hm1] at hm2; injection hm2 with rfl
                have hqz : q = qZero := by rw [hq_eq, quadXorMod.add_self]
                exact hnew.1 (by rw [hqz]; exact imDimLe_mono (by omega) imDimLe_zero)
              have hs1pos : s1 ≥ 1 := (hsrcs s1 (by simp [instSrcs])).1
              have hs2pos : s2 ≥ 1 := (hsrcs s2 (by simp [instSrcs])).1
              have hgt1 : s1 > 1 ∨ s2 > 1 := by omega
              have hstep_qnz : readPredCount isQNonZero 1 mem [s1, s2] ≥ 1 := by
                simp only [readPredCount, sumList, hm1, hm2, isQNonZero]
                rcases hgt1 with h1 | h2
                · have ht : decide (s1 > 1 ∧ qOfPoly v1 ≠ qZero) = true := decide_eq_true ⟨h1, hq1_ne⟩
                  simp [ht, b2n]; omega
                · have ht : decide (s2 > 1 ∧ qOfPoly v2 ≠ qZero) = true := decide_eq_true ⟨h2, hq2_ne⟩
                  simp [ht, b2n]; omega
              have hstep_hi : readPredCount isHighQ 0 mem [s1, s2] =
                  recHighCost ⟨q, qOfPoly v1, qOfPoly v2⟩ := by
                have hs1_0 : s1 > 0 := by omega
                have hs2_0 : s2 > 0 := by omega
                simp [readPredCount, sumList, hm1, hm2, hs1_0, hs2_0, isHighQ, isH3, recHighCost]
              have hseen' : ∀ a v, memGet mem' a = some v → isH3 (qOfPoly v) → qOfPoly v ∈ seen ++ [q] := by
                intro a v hm' hh3
                by_cases had : a = d
                · subst had; rw [hmem_d] at hm'; injection hm' with rfl
                  exact List.mem_append_right _ (List.Mem.head _)
                · rw [hmem_ne had] at hm'
                  exact List.mem_append_left _ (hseen a v hm' hh3)
              obtain ⟨hvlog, hfin, hqnz, hhi⟩ :=
                buildCreations_props rest mem' finalMem cost' finalCost (seen ++ [q]) hrun hvd' hseen'
              refine ⟨⟨hnew.1, hnew.2, hq_eq, hq1_ne, hq2_ne,
                       fun h1 => hseen s1 v1 hm1 h1, fun h2 => hseen s2 v2 hm2 h2, hvlog⟩, ?_, ?_, ?_⟩
              · intro a v hm' hh3
                have hf := hfin a v hm' hh3
                simpa [List.append_assoc] using hf
              · simp only [instSrcs, List.length_cons]; omega
              · simp only [instSrcs, sumList, hstep_hi]; omega
            · have hd_new : decide (isH3 q ∧ q ∉ seen) = false := decide_eq_false hnew
              simp only [hd_new, Bool.false_eq_true, ↓reduceIte]
              have hseen' : ∀ a v, memGet mem' a = some v → isH3 (qOfPoly v) → qOfPoly v ∈ seen := by
                intro a v hm' hh3
                by_cases had : a = d
                · subst had; rw [hmem_d] at hm'; injection hm' with rfl
                  by_cases hmem_s : q ∈ seen
                  · exact hmem_s
                  · exact False.elim (hnew ⟨hh3, hmem_s⟩)
                · rw [hmem_ne had] at hm'; exact hseen a v hm' hh3
              obtain ⟨hvlog, hfin, hqnz, hhi⟩ :=
                buildCreations_props rest mem' finalMem cost' finalCost seen hrun hvd' hseen'
              exact ⟨hvlog, hfin, by omega, by omega⟩
      | sub d s1 s2 =>
        unfold stepInst at hs; split at hs; { simp at hs }
        cases hm1 : memGet mem s1 with
        | none => simp [hm1] at hs
        | some v1 =>
          cases hm2 : memGet mem s2 with
          | none => simp [hm1, hm2] at hs
          | some v2 =>
            have hmem_d : memGet mem' d = some (polySub v1 v2) := by
              simp only [hm1, hm2, Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, _⟩
              exact memGet_memSet_eq _ _ _
            have hmem_ne : ∀ {a : Nat}, a ≠ d → memGet mem' a = memGet mem a := by
              intro a had
              simp only [hm1, hm2, Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, _⟩
              exact memGet_memSet_ne _ _ had
            simp only [buildCreations, traceCount, hs0, hm1, hm2, hmem_d]
            let q := qOfPoly (polySub v1 v2)
            have hq_eq : q = qAdd (qOfPoly v1) (qOfPoly v2) := qOfPoly_polySub v1 v2
            by_cases hnew : isH3 q ∧ q ∉ seen
            · have hd_new : decide (isH3 q ∧ q ∉ seen) = true := decide_eq_true hnew
              simp only [hd_new, ↓reduceIte]
              have hq1_ne : qOfPoly v1 ≠ qZero := by
                intro hz
                have hq2 : q = qOfPoly v2 := by rw [hq_eq, hz, quadXorMod.zero_add]
                have hh3_2 : isH3 (qOfPoly v2) := by rw [← hq2]; exact hnew.1
                exact hnew.2 (by rw [hq2]; exact hseen s2 v2 hm2 hh3_2)
              have hq2_ne : qOfPoly v2 ≠ qZero := by
                intro hz
                have hq1 : q = qOfPoly v1 := by rw [hq_eq, hz, quadXorMod.add_zero]
                have hh3_1 : isH3 (qOfPoly v1) := by rw [← hq1]; exact hnew.1
                exact hnew.2 (by rw [hq1]; exact hseen s1 v1 hm1 hh3_1)
              have hs12_ne : s1 ≠ s2 := by
                intro heq; subst heq; rw [hm1] at hm2; injection hm2 with rfl
                have hqz : q = qZero := by rw [hq_eq, quadXorMod.add_self]
                exact hnew.1 (by rw [hqz]; exact imDimLe_mono (by omega) imDimLe_zero)
              have hs1pos : s1 ≥ 1 := (hsrcs s1 (by simp [instSrcs])).1
              have hs2pos : s2 ≥ 1 := (hsrcs s2 (by simp [instSrcs])).1
              have hgt1 : s1 > 1 ∨ s2 > 1 := by omega
              have hstep_qnz : readPredCount isQNonZero 1 mem [s1, s2] ≥ 1 := by
                simp only [readPredCount, sumList, hm1, hm2, isQNonZero]
                rcases hgt1 with h1 | h2
                · have ht : decide (s1 > 1 ∧ qOfPoly v1 ≠ qZero) = true := decide_eq_true ⟨h1, hq1_ne⟩
                  simp [ht, b2n]; omega
                · have ht : decide (s2 > 1 ∧ qOfPoly v2 ≠ qZero) = true := decide_eq_true ⟨h2, hq2_ne⟩
                  simp [ht, b2n]; omega
              have hstep_hi : readPredCount isHighQ 0 mem [s1, s2] =
                  recHighCost ⟨q, qOfPoly v1, qOfPoly v2⟩ := by
                have hs1_0 : s1 > 0 := by omega
                have hs2_0 : s2 > 0 := by omega
                simp [readPredCount, sumList, hm1, hm2, hs1_0, hs2_0, isHighQ, isH3, recHighCost]
              have hseen' : ∀ a v, memGet mem' a = some v → isH3 (qOfPoly v) → qOfPoly v ∈ seen ++ [q] := by
                intro a v hm' hh3
                by_cases had : a = d
                · subst had; rw [hmem_d] at hm'; injection hm' with rfl
                  exact List.mem_append_right _ (List.Mem.head _)
                · rw [hmem_ne had] at hm'
                  exact List.mem_append_left _ (hseen a v hm' hh3)
              obtain ⟨hvlog, hfin, hqnz, hhi⟩ :=
                buildCreations_props rest mem' finalMem cost' finalCost (seen ++ [q]) hrun hvd' hseen'
              refine ⟨⟨hnew.1, hnew.2, hq_eq, hq1_ne, hq2_ne,
                       fun h1 => hseen s1 v1 hm1 h1, fun h2 => hseen s2 v2 hm2 h2, hvlog⟩, ?_, ?_, ?_⟩
              · intro a v hm' hh3
                have hf := hfin a v hm' hh3
                simpa [List.append_assoc] using hf
              · simp only [instSrcs, List.length_cons]; omega
              · simp only [instSrcs, sumList, hstep_hi]; omega
            · have hd_new : decide (isH3 q ∧ q ∉ seen) = false := decide_eq_false hnew
              simp only [hd_new, Bool.false_eq_true, ↓reduceIte]
              have hseen' : ∀ a v, memGet mem' a = some v → isH3 (qOfPoly v) → qOfPoly v ∈ seen := by
                intro a v hm' hh3
                by_cases had : a = d
                · subst had; rw [hmem_d] at hm'; injection hm' with rfl
                  by_cases hmem_s : q ∈ seen
                  · exact hmem_s
                  · exact False.elim (hnew ⟨hh3, hmem_s⟩)
                · rw [hmem_ne had] at hm'; exact hseen a v hm' hh3
              obtain ⟨hvlog, hfin, hqnz, hhi⟩ :=
                buildCreations_props rest mem' finalMem cost' finalCost seen hrun hvd' hseen'
              exact ⟨hvlog, hfin, by omega, by omega⟩

theorem cOutIdx_not_imDimLe_7 (idx : Fin 16) : ¬ ImDimLe (cOutIdx idx) 7 := by
  have hcomb_pow : ∀ (ws : List QuadForm) (k : Nat), k < ws.length →
      comb quadXorMod ws (pow2 k) = nthDef qZero ws k := by
    intro ws
    induction ws with
    | nil => intro _ hk; simp at hk
    | cons w ws' ihw =>
      intro k hk
      cases k with
      | zero => simp [pow2, comb, comb_zero, quadXorMod.add_zero, nthDef]
      | succ k' =>
        simp only [pow2, comb, nthDef]
        have hmod : (2 * pow2 k') % 2 = 0 := by omega
        have hdiv : (2 * pow2 k') / 2 = pow2 k' := by omega
        simp [hmod, hdiv, ihw k' (by simp at hk; omega)]
  have hclen : cOutList.length = 16 := by decide
  have heq : omegaMask (pow2 idx.val) = cOutIdx idx := by
    unfold omegaMask
    rw [hcomb_pow cOutList idx.val (by rw [hclen]; exact idx.isLt)]
    revert idx; decide
  rw [← heq]
  exact omegaMask_not_imDimLe_7 (pow2_strict_mono idx.isLt) (pow2_pos idx.val)

theorem cOut_pair_not_imDimLe_7 {q1 q2 : QuadForm}
    (h1 : q1 ∈ cOutList) (h2 : q2 ∈ cOutList) (hne : q1 ≠ q2) :
    ¬ ImDimLe (qAdd q1 q2) 7 := by
  simp only [cOutList, List.mem_map, List.mem_finRange, true_and] at h1 h2
  obtain ⟨i1, rfl⟩ := h1
  obtain ⟨i2, rfl⟩ := h2
  have hi_ne : i1 ≠ i2 := fun he => hne (congrArg cOutIdx he)
  have hcomb_pow : ∀ (ws : List QuadForm) (k : Nat), k < ws.length →
      comb quadXorMod ws (pow2 k) = nthDef qZero ws k := by
    intro ws
    induction ws with
    | nil => intro _ hk; simp at hk
    | cons w ws' ihw =>
      intro k hk
      cases k with
      | zero => simp [pow2, comb, comb_zero, quadXorMod.add_zero, nthDef]
      | succ k' =>
        simp only [pow2, comb, nthDef]
        have hmod : (2 * pow2 k') % 2 = 0 := by omega
        have hdiv : (2 * pow2 k') / 2 = pow2 k' := by omega
        simp [hmod, hdiv, ihw k' (by simp at hk; omega)]
  have hclen : cOutList.length = 16 := by decide
  have hnth_eq : ∀ f : Fin 16, nthDef qZero cOutList f.val = cOutIdx f := by decide
  have hm1 : comb quadXorMod cOutList (pow2 i1.val) = cOutIdx i1 := by
    rw [hcomb_pow cOutList i1.val (by rw [hclen]; exact i1.isLt), hnth_eq]
  have hm2 : comb quadXorMod cOutList (pow2 i2.val) = cOutIdx i2 := by
    rw [hcomb_pow cOutList i2.val (by rw [hclen]; exact i2.isLt), hnth_eq]
  let m := maskXor 16 (pow2 i1.val) (pow2 i2.val)
  have hm_lt : m < pow2 16 := maskXor_lt_pow2 16 _ _
  have hm_comb : omegaMask m = qAdd (cOutIdx i1) (cOutIdx i2) := by
    unfold omegaMask
    have hcx := comb_maskXor quadXorMod cOutList (pow2 i1.val) (pow2 i2.val)
    rw [hclen] at hcx
    rw [hcx, hm1, hm2]
  have hm_pos : m > 0 := by
    by_cases hmz : m = 0
    · have hz : omegaMask m = qZero := by rw [hmz]; exact comb_zero quadXorMod cOutList
      rw [hm_comb] at hz
      have heq_c : cOutIdx i1 = cOutIdx i2 := by
        have := congrArg (qAdd (cOutIdx i1)) hz
        rw [← quadXorMod.add_assoc, quadXorMod.add_self, quadXorMod.zero_add, quadXorMod.add_zero] at this
        exact this.symm
      exact False.elim (hne heq_c)
    · omega
  rw [← hm_comb]
  exact omegaMask_not_imDimLe_7 hm_lt hm_pos

noncomputable def highParent (r : CreationRec) : QuadForm :=
  if decide (¬ isH3 r.q1) then r.q2 else r.q1

noncomputable def lowParent (r : CreationRec) : QuadForm :=
  if decide (¬ isH3 r.q1) then r.q1 else r.q2

/-- Purely combinatorial theorem on any `ValidCreationLog [] recs` containing `cOutList`:
    `recs.length ≥ 25` AND `sumList recHighCost recs ≥ 32`! -/
theorem creation_hierarchy_bounds (recs : List CreationRec)
    (hvlog : ValidCreationLog [] recs)
    (hcout : ∀ q ∈ cOutList, q ∈ recs.map CreationRec.q) :
    recs.length ≥ 25 ∧ sumList recHighCost recs ≥ 32 := by
  have hnd_recs : NoDup (recs.map CreationRec.q) := (validCreationLog_noDup recs [] hvlog).2
  -- Extract basic properties of every `r ∈ recs`:
  have hrec_props : ∀ r ∈ recs,
      isH3 r.q ∧ r.q = qAdd r.q1 r.q2 ∧ r.q1 ≠ qZero ∧ r.q2 ≠ qZero := by
    suffices ∀ (rs : List CreationRec) (seen : List QuadForm),
        ValidCreationLog seen rs →
        ∀ r ∈ rs, isH3 r.q ∧ r.q = qAdd r.q1 r.q2 ∧ r.q1 ≠ qZero ∧ r.q2 ≠ qZero by
      exact this recs [] hvlog
    intro rs seen hv r hr
    induction rs generalizing seen with
    | nil => cases hr
    | cons hd tl ih =>
      rcases hv with ⟨h1, _, h3, h4, h5, _, _, hrest⟩
      cases hr with
      | head => exact ⟨h1, h3, h4, h5⟩
      | tail _ htl => exact ih (seen ++ [hd.q]) hrest htl
  -- Also every `isH3` parent of any `r ∈ recs` is ALSO in `recs.map CreationRec.q`!
  have hparent_in_recs : ∀ r ∈ recs,
      (isH3 r.q1 → r.q1 ∈ recs.map CreationRec.q) ∧
      (isH3 r.q2 → r.q2 ∈ recs.map CreationRec.q) := by
    suffices ∀ (rs : List CreationRec) (seen : List QuadForm),
        ValidCreationLog seen rs →
        ∀ r ∈ rs,
          (isH3 r.q1 → r.q1 ∈ seen ++ rs.map CreationRec.q) ∧
          (isH3 r.q2 → r.q2 ∈ seen ++ rs.map CreationRec.q) by
      simpa using this recs [] hvlog
    intro rs seen hv r hr
    induction rs generalizing seen with
    | nil => cases hr
    | cons hd tl ih =>
      rcases hv with ⟨_, _, _, _, _, hp1, hp2, hrest⟩
      cases hr with
      | head =>
        exact ⟨fun h1 => List.mem_append_left _ (hp1 h1),
               fun h2 => List.mem_append_left _ (hp2 h2)⟩
      | tail _ htl =>
        have ih_r := ih (seen ++ [hd.q]) hrest htl
        simpa [List.append_assoc] using ih_r
  -- Partition `recs` into `outRecs` (`r.q ∈ cOutList`) and `nonOutRecs` (`r.q ∉ cOutList`)!
  let outRecs := recs.filter (fun r => decide (r.q ∈ cOutList))
  let nonOutRecs := recs.filter (fun r => decide (r.q ∉ cOutList))
  have hlen_split : recs.length = outRecs.length + nonOutRecs.length := by
    dsimp [outRecs, nonOutRecs]
    induction recs with
    | nil => rfl
    | cons r tl ih =>
      simp only [List.length_cons, List.filter]
      by_cases hc : r.q ∈ cOutList <;> simp [hc] <;> omega
  have hcost_split : sumList recHighCost recs =
      sumList recHighCost outRecs + sumList recHighCost nonOutRecs := by
    dsimp [outRecs, nonOutRecs]
    induction recs with
    | nil => rfl
    | cons r tl ih =>
      simp only [sumList, List.filter]
      by_cases hc : r.q ∈ cOutList <;> simp [hc, sumList] <;> omega
  -- Helper: filtering `recs` preserves `NoDup` on `.map CreationRec.q`!
  have hnd_map_filter : ∀ (P : CreationRec → Bool),
      NoDup ((recs.filter P).map CreationRec.q) := by
    intro P
    suffices ∀ (rs : List CreationRec), NoDup (rs.map CreationRec.q) →
        NoDup ((rs.filter P).map CreationRec.q) by
      exact this recs hnd_recs
    intro rs hnd
    induction rs with
    | nil => trivial
    | cons r tl ih =>
      simp only [List.map_cons] at hnd
      rcases hnd with ⟨hnot, hnd_tl⟩
      simp only [List.filter]
      split
      · simp only [List.map_cons]
        refine ⟨?_, ih hnd_tl⟩
        intro hm
        rw [List.mem_map] at hm
        obtain ⟨x, hxf, hxq⟩ := hm
        exact hnot (by rw [List.mem_map]; exact ⟨x, (mem_filter_imp P hxf).1, hxq⟩)
      · exact ih hnd_tl
  -- `outRecs.length = 16`!
  have hout_len : outRecs.length = 16 := by
    have hclen : cOutList.length = 16 := by decide
    have hnd_cout : NoDup cOutList := by
      -- From `cOutIdx_ne` via index injectivity
      have hinj : ∀ i j, i < cOutList.length → j < cOutList.length →
          nthDef qZero cOutList i = nthDef qZero cOutList j → i = j := by
        intro i j hi hj heq
        have hp1 := evalCOutPivot_cOutList i j (by rw [hclen] at hi; exact hi) (by rw [hclen] at hj; exact hj)
        have hp2 := evalCOutPivot_cOutList j j (by rw [hclen] at hj; exact hj) (by rw [hclen] at hj; exact hj)
        rw [heq, hp2] at hp1
        simp at hp1; omega
      suffices ∀ (xs : List QuadForm),
          (∀ i j, i < xs.length → j < xs.length → nthDef qZero xs i = nthDef qZero xs j → i = j) →
          NoDup xs by
        exact this cOutList hinj
      intro xs hxs
      induction xs with
      | nil => trivial
      | cons x rest ih =>
        refine ⟨?_, ih (fun i j hi hj he => by
          have := hxs (i + 1) (j + 1) (by simp; omega) (by simp; omega) he; omega)⟩
        intro hm
        have hex : ∃ k, k < rest.length ∧ nthDef qZero rest k = x := by
          induction rest with
          | nil => cases hm
          | cons y ys ihy =>
            cases hm with
            | head => exact ⟨0, by simp, rfl⟩
            | tail _ h => obtain ⟨k, hk, he⟩ := ihy h; exact ⟨k + 1, by simp; omega, he⟩
        obtain ⟨k, hk, he⟩ := hex
        have := hxs 0 (k + 1) (by simp) (by simp; omega) (by simpa [nthDef] using he.symm)
        omega
    have hnd_outq : NoDup (outRecs.map CreationRec.q) := hnd_map_filter _
    have hle1 : cOutList.length ≤ (outRecs.map CreationRec.q).length := by
      apply noDup_sublist_le qZero hnd_cout
      intro q hq
      have hqin := hcout q hq
      rw [List.mem_map] at hqin ⊢
      obtain ⟨r, hr, rfl⟩ := hqin
      refine ⟨r, ?_, rfl⟩
      have hmem_filt : ∀ {x : CreationRec} {xs : List CreationRec} {p : CreationRec → Bool},
          x ∈ xs → p x = true → x ∈ xs.filter p := by
        intro x xs p hxin hpx
        induction xs with
        | nil => cases hxin
        | cons y ys ihy =>
          simp only [List.filter]
          cases hxin with
          | head => simp [hpx]
          | tail _ hyin => split <;> simp [ihy hyin]
      exact hmem_filt hr (decide_eq_true hq)
    have hle2 : (outRecs.map CreationRec.q).length ≤ cOutList.length := by
      apply noDup_sublist_le qZero hnd_outq
      intro q hq
      rw [List.mem_map] at hq
      obtain ⟨r, hrf, rfl⟩ := hq
      exact of_decide_eq_true (mem_filter_imp _ hrf).2
    rw [List.length_map] at hle1 hle2
    omega
  -- Split `outRecs` into `type1` (at least one parent `ImDimLe _ 2`) and `type2` (both `isH3`)!
  let type1 := outRecs.filter (fun r => decide (¬ isH3 r.q1 ∨ ¬ isH3 r.q2))
  let type2 := outRecs.filter (fun r => decide (isH3 r.q1 ∧ isH3 r.q2))
  let k := type1.length
  have hout_split_len : outRecs.length = k + type2.length := by
    dsimp [k, type1, type2]
    induction outRecs with
    | nil => rfl
    | cons r tl ih =>
      simp only [List.length_cons, List.filter]
      by_cases h1 : isH3 r.q1 <;> by_cases h2 : isH3 r.q2 <;> simp [h1, h2] <;> omega
  have hout_split_cost : sumList recHighCost outRecs = sumList recHighCost type1 + sumList recHighCost type2 := by
    dsimp [type1, type2]
    induction outRecs with
    | nil => rfl
    | cons r tl ih =>
      simp only [sumList, List.filter]
      by_cases h1 : isH3 r.q1 <;> by_cases h2 : isH3 r.q2 <;> simp [h1, h2, sumList] <;> omega
  -- Properties of `type1` elements:
  have htype1_props : ∀ r ∈ type1,
      r ∈ recs ∧ r.q ∈ cOutList ∧
      r.q = qAdd (highParent r) (lowParent r) ∧
      ImDimLe (lowParent r) 2 ∧
      lowParent r ≠ qZero ∧
      isH5 (highParent r) ∧
      highParent r ∉ cOutList ∧
      recHighCost r ≥ 1 := by
    intro r hr1
    obtain ⟨hrout, hdisj⟩ := mem_filter_imp _ hr1
    have hcond : ¬ isH3 r.q1 ∨ ¬ isH3 r.q2 := of_decide_eq_true hdisj
    obtain ⟨hr_recs, hrcout_b⟩ := mem_filter_imp _ hrout
    have hrcout : r.q ∈ cOutList := of_decide_eq_true hrcout_b
    obtain ⟨_, hrq_add, hq1_ne, hq2_ne⟩ := hrec_props r hr_recs
    have hrq_not7 : ¬ ImDimLe r.q 7 := by
      have hm := hrcout
      simp only [cOutList, List.mem_map, List.mem_finRange, true_and] at hm
      obtain ⟨idx, heq⟩ := hm
      rw [← heq]; exact cOutIdx_not_imDimLe_7 idx
    have hhl : r.q = qAdd (highParent r) (lowParent r) ∧
               ImDimLe (lowParent r) 2 ∧ lowParent r ≠ qZero := by
      unfold highParent lowParent
      by_cases hn1 : ¬ isH3 r.q1
      · simp only [decide_eq_true hn1, ↓reduceIte]
        have hd2 : ImDimLe r.q1 2 := Decidable.of_not_not hn1
        exact ⟨by rw [hrq_add, quadXorMod.add_comm], hd2, hq1_ne⟩
      · simp only [decide_eq_false hn1, Bool.false_eq_true, ↓reduceIte]
        have hn2 : ¬ isH3 r.q2 := by rcases hcond with h | h; { exact False.elim (hn1 h) }; exact h
        exact ⟨hrq_add, Decidable.of_not_not hn2, hq2_ne⟩
    obtain ⟨hadd_hl, hlow2, hlow_ne⟩ := hhl
    have hh5 : isH5 (highParent r) := by
      intro hd4
      exact hrq_not7 (imDimLe_mono (by omega) (by rw [hadd_hl]; exact imDimLe_add hd4 hlow2))
    have hh_not_out : highParent r ∉ cOutList := by
      intro hmem_out
      by_cases heq_p : r.q = highParent r
      · have hlow_z : lowParent r = qZero := by
          have := congrArg (qAdd (highParent r)) hadd_hl
          rw [← heq_p] at this
          rw [quadXorMod.add_self, ← quadXorMod.add_assoc, quadXorMod.add_self, quadXorMod.zero_add] at this
          exact this.symm
        exact hlow_ne hlow_z
      · have hpair_not7 := cOut_pair_not_imDimLe_7 hrcout hmem_out heq_p
        have hpair_eq : qAdd r.q (highParent r) = lowParent r := by
          rw [hadd_hl, quadXorMod.add_comm (highParent r) (lowParent r),
              quadXorMod.add_assoc, quadXorMod.add_self, quadXorMod.add_zero]
        rw [hpair_eq] at hpair_not7
        exact hpair_not7 (imDimLe_mono (by omega) hlow2)
    have hcost1 : recHighCost r ≥ 1 := by
      have hh3 : isH3 (highParent r) := isH3_of_isH5 hh5
      unfold highParent at hh3
      unfold recHighCost
      by_cases hn1 : ¬ isH3 r.q1
      · simp only [decide_eq_true hn1, ↓reduceIte] at hh3
        simp [decide_eq_true hh3, b2n]
      · simp only [decide_eq_false hn1, Bool.false_eq_true, ↓reduceIte] at hh3
        simp [decide_eq_true hh3, b2n]; omega
    exact ⟨hr_recs, hrcout, hadd_hl, hlow2, hlow_ne, hh5, hh_not_out, hcost1⟩
  -- Pairwise distinctness of `type1.map highParent`!
  have hnd_highParents : NoDup (type1.map highParent) := by
    have hnd_t1q : NoDup (type1.map CreationRec.q) := by
      -- `type1` is a filter of `outRecs` which is a filter of `recs`
      have hsub_filt : ∀ (rs : List CreationRec) (P Q : CreationRec → Bool),
          NoDup (rs.map CreationRec.q) → NoDup (((rs.filter P).filter Q).map CreationRec.q) := by
        intro rs P Q hnd
        have h1 : ∀ (xs : List CreationRec) (F : CreationRec → Bool),
            NoDup (xs.map CreationRec.q) → NoDup ((xs.filter F).map CreationRec.q) := by
          intro xs F hnd_x
          induction xs with
          | nil => trivial
          | cons hd tl ih =>
            rcases hnd_x with ⟨hn, htl⟩
            simp only [List.filter]
            split
            · refine ⟨?_, ih htl⟩
              intro hm; rw [List.mem_map] at hm; obtain ⟨z, hzf, hzq⟩ := hm
              exact hn (by rw [List.mem_map]; exact ⟨z, (mem_filter_imp F hzf).1, hzq⟩)
            · exact ih htl
        exact h1 _ Q (h1 _ P hnd)
      exact hsub_filt recs _ _ hnd_recs
    -- Lift `NoDup (xs.map CreationRec.q)` to `NoDup (xs.map highParent)` via injectivity on `type1`!
    suffices ∀ xs : List CreationRec,
        (∀ x ∈ xs, x ∈ type1) → NoDup (xs.map CreationRec.q) → NoDup (xs.map highParent) by
      exact this type1 (fun _ h => h) hnd_t1q
    intro xs hxs hnd_xq
    induction xs with
    | nil => trivial
    | cons x tl ih =>
      rcases hnd_xq with ⟨hxnot, hnd_tl⟩
      refine ⟨?_, ih (fun y hy => hxs y (List.Mem.tail _ hy)) hnd_tl⟩
      intro hm
      rw [List.mem_map] at hm
      obtain ⟨y, hytl, hyeq⟩ := hm
      obtain ⟨_, hxcout, hxadd, hxlow2, _, _, _, _⟩ := htype1_props x (hxs x (List.Mem.head _))
      obtain ⟨_, hycout, hyadd, hylow2, _, _, _, _⟩ := htype1_props y (hxs y (List.Mem.tail _ hytl))
      have hxy_qne : x.q ≠ y.q := fun he => hxnot (by rw [List.mem_map]; exact ⟨y, hytl, he.symm⟩)
      have hpnot7 := cOut_pair_not_imDimLe_7 hxcout hycout hxy_qne
      have hpeq : qAdd x.q y.q = qAdd (lowParent x) (lowParent y) := by
        rw [hxadd, hyadd, hyeq]
        funext a b
        change bxor (bxor (highParent y a b) (lowParent x a b))
                    (bxor (highParent y a b) (lowParent y a b)) =
               bxor (lowParent x a b) (lowParent y a b)
        cases (highParent y a b) <;> cases (lowParent x a b) <;> cases (lowParent y a b) <;> rfl
      rw [hpeq] at hpnot7
      exact hpnot7 (imDimLe_mono (by omega) (imDimLe_add hxlow2 hylow2))
  -- Split `nonOutRecs` into `b34Recs` (`ImDimLe _ 4`) and `m5Recs` (`isH5 _`)!
  let b34Recs := nonOutRecs.filter (fun x => decide (ImDimLe x.q 4))
  let m5Recs := nonOutRecs.filter (fun x => decide (isH5 x.q))
  have hnonOut_len : nonOutRecs.length = b34Recs.length + m5Recs.length := by
    dsimp [b34Recs, m5Recs]
    induction nonOutRecs with
    | nil => rfl
    | cons x tl ih =>
      simp only [List.length_cons, List.filter]
      by_cases h4 : ImDimLe x.q 4 <;> simp [isH5, h4] <;> omega
  -- Every `highParent r` (`r ∈ type1`) belongs to `m5Recs.map CreationRec.q`, so `m5Recs.length ≥ k`!
  have hm5_ge_k : m5Recs.length ≥ k := by
    have hsub : ∀ hp ∈ type1.map highParent, hp ∈ m5Recs.map CreationRec.q := by
      intro hp hhp
      rw [List.mem_map] at hhp
      obtain ⟨r, hr1, rfl⟩ := hhp
      obtain ⟨hr_recs, _, _, _, _, hh5, hh_not_out, _⟩ := htype1_props r hr1
      have hpin_recs : highParent r ∈ recs.map CreationRec.q := by
        obtain ⟨hp1_in, hp2_in⟩ := hparent_in_recs r hr_recs
        have hh3 : isH3 (highParent r) := isH3_of_isH5 hh5
        unfold highParent at hh3 ⊢
        split at hh3 ⊢
        · exact hp2_in hh3
        · exact hp1_in hh3
      rw [List.mem_map] at hpin_recs ⊢
      obtain ⟨x, hx_recs, hxeq⟩ := hpin_recs
      refine ⟨x, ?_, hxeq⟩
      have hmem_filt : ∀ {z : CreationRec} {zs : List CreationRec} {p : CreationRec → Bool},
          z ∈ zs → p z = true → z ∈ zs.filter p := by
        intro z zs p hzin hpz
        induction zs with
        | nil => cases hzin
        | cons y ys ihy =>
          simp only [List.filter]
          cases hzin with
          | head => simp [hpz]
          | tail _ hyin => split <;> simp [ihy hyin]
      apply hmem_filt
      · exact hmem_filt hx_recs (decide_eq_true (by rw [hxeq]; exact hh_not_out))
      · exact decide_eq_true (by rw [hxeq]; exact hh5)
    have hle := noDup_sublist_le qZero hnd_highParents hsub
    simp only [List.length_map] at hle
    exact hle
  -- Every `x ∈ m5Recs` has `recHighCost x ≥ 1`!
  have hm5_cost : ∀ x ∈ m5Recs, recHighCost x ≥ 1 := by
    intro x hxm5
    obtain ⟨hx_non, hxh5_b⟩ := mem_filter_imp _ hxm5
    have hxh5 : isH5 x.q := of_decide_eq_true hxh5_b
    obtain ⟨hx_recs, _⟩ := mem_filter_imp _ hx_non
    obtain ⟨_, hxq_add, _, _⟩ := hrec_props x hx_recs
    have hor : isH3 x.q1 ∨ isH3 x.q2 := by
      by_cases h1 : isH3 x.q1
      · exact Or.inl h1
      · by_cases h2 : isH3 x.q2
        · exact Or.inr h2
        · exfalso
          exact hxh5 (by rw [hxq_add]; exact imDimLe_add (Decidable.of_not_not h1) (Decidable.of_not_not h2))
    unfold recHighCost
    rcases hor with h1 | h2
    · simp [decide_eq_true h1, b2n]; omega
    · simp [decide_eq_true h2, b2n]; omega
  -- Therefore `sumList recHighCost recs ≥ 32`!
  have hcost_t1 : sumList recHighCost type1 ≥ k := by
    have hge1 : ∀ r ∈ type1, 1 ≤ recHighCost r := fun r hr => (htype1_props r hr).2.2.2.2.2.2.2
    have h1 := sumList_le (fun _ => 1) recHighCost type1 hge1
    have hones : ∀ (xs : List CreationRec), sumList (fun _ => 1) xs = xs.length := by
      intro xs; induction xs with | nil => rfl | cons _ tl ih => simp [sumList, ih]; omega
    rw [hones] at h1
    exact h1
  have hcost_t2 : sumList recHighCost type2 ≥ 2 * type2.length := by
    have hge2 : ∀ r ∈ type2, 2 ≤ recHighCost r := by
      intro r hr2
      obtain ⟨h1, h2⟩ := of_decide_eq_true (mem_filter_imp _ hr2).2
      simp [recHighCost, decide_eq_true h1, decide_eq_true h2, b2n]
    have h2 := sumList_le (fun _ => 2) recHighCost type2 hge2
    have htwos : ∀ (xs : List CreationRec), sumList (fun _ => 2) xs = 2 * xs.length := by
      intro xs; induction xs with | nil => rfl | cons _ tl ih => simp [sumList, ih]; omega
    rw [htwos] at h2
    exact h2
  have hcost_nonOut : sumList recHighCost nonOutRecs ≥ m5Recs.length := by
    have hge_m5 : sumList recHighCost nonOutRecs ≥ sumList recHighCost m5Recs := by
      dsimp [m5Recs]
      induction nonOutRecs with
      | nil => exact Nat.le_refl 0
      | cons x tl ih =>
        simp only [sumList, List.filter]
        split <;> simp [sumList] <;> omega
    have h1 := sumList_le (fun _ => 1) recHighCost m5Recs hm5_cost
    have hones : ∀ (xs : List CreationRec), sumList (fun _ => 1) xs = xs.length := by
      intro xs; induction xs with | nil => rfl | cons _ tl ih => simp [sumList, ih]; omega
    rw [hones] at h1
    omega
  have hhigh_ge_32 : sumList recHighCost recs ≥ 32 := by omega
  -- Next, prove `b34Recs.length ≥ 1` using the FIRST `isH5` element in `recs`!
  have hb34_ge_1 : b34Recs.length ≥ 1 := by
    -- Find an element `q_b34 ∈ recs.map CreationRec.q` with `ImDimLe q_b34 4` and `q_b34 ∉ cOutList`!
    have hex_b34 : ∃ p ∈ recs.map CreationRec.q, ImDimLe p 4 ∧ p ∉ cOutList := by
      suffices ∀ (rs : List CreationRec) (seen : List QuadForm),
          ValidCreationLog seen rs →
          (∀ s ∈ seen, ImDimLe s 4) →
          (∃ r ∈ rs, isH5 r.q) →
          ∃ p ∈ seen ++ rs.map CreationRec.q, ImDimLe p 4 by
        have hc0_in : cOutIdx ⟨0, by decide⟩ ∈ recs.map CreationRec.q :=
          hcout _ (by simp [cOutList, List.mem_map]; exact ⟨⟨0, by decide⟩, rfl⟩)
        rw [List.mem_map] at hc0_in
        obtain ⟨r0, hr0, hr0_eq⟩ := hc0_in
        have hr0_h5 : isH5 r0.q := by
          rw [hr0_eq]; exact fun hd4 => cOutIdx_not_imDimLe_7 ⟨0, by decide⟩ (imDimLe_mono (by omega) hd4)
        obtain ⟨p, hpin, hp4⟩ := this recs [] hvlog (fun _ h => by cases h) ⟨r0, hr0, hr0_h5⟩
        simp only [List.nil_append] at hpin
        refine ⟨p, hpin, hp4, ?_⟩
        intro hp_cout
        simp only [cOutList, List.mem_map, List.mem_finRange, true_and] at hp_cout
        obtain ⟨idx, rfl⟩ := hp_cout
        exact cOutIdx_not_imDimLe_7 idx (imDimLe_mono (by omega) hp4)
      intro rs seen hv hseen4 hex5
      induction rs generalizing seen with
      | nil => obtain ⟨_, h, _⟩ := hex5; cases h
      | cons hd tl ih =>
        rcases hv with ⟨_, _, hadd, _, _, hp1, hp2, hrest⟩
        by_cases hhd5 : isH5 hd.q
        · -- `hd` IS the first `isH5` element! At least one parent is `isH3`, hence `∈ seen`, hence `ImDimLe _ 4`!
          have hor : isH3 hd.q1 ∨ isH3 hd.q2 := by
            by_cases h1 : isH3 hd.q1
            · exact Or.inl h1
            · by_cases h2 : isH3 hd.q2
              · exact Or.inr h2
              · exfalso
                exact hhd5 (by rw [hadd]; exact imDimLe_add (Decidable.of_not_not h1) (Decidable.of_not_not h2))
          rcases hor with h1 | h2
          · exact ⟨hd.q1, List.mem_append_left _ (hp1 h1), hseen4 hd.q1 (hp1 h1)⟩
          · exact ⟨hd.q2, List.mem_append_left _ (hp2 h2), hseen4 hd.q2 (hp2 h2)⟩
        · have hd4 : ImDimLe hd.q 4 := Decidable.of_not_not hhd5
          exact ⟨hd.q, List.mem_append_right _ (List.Mem.head _), hd4⟩
    obtain ⟨p, hpin, hp4, hp_nout⟩ := hex_b34
    rw [List.mem_map] at hpin
    obtain ⟨x, hx_recs, rfl⟩ := hpin
    have hxb34 : x ∈ b34Recs := by
      have hmem_filt : ∀ {z : CreationRec} {zs : List CreationRec} {P : CreationRec → Bool},
          z ∈ zs → P z = true → z ∈ zs.filter P := by
        intro z zs P hzin hpz
        induction zs with
        | nil => cases hzin
        | cons y ys ihy =>
          simp only [List.filter]
          cases hzin with
          | head => simp [hpz]
          | tail _ hyin => split <;> simp [ihy hyin]
      exact hmem_filt (hmem_filt hx_recs (decide_eq_true hp_nout)) (decide_eq_true hp4)
    cases hb : b34Recs with
    | nil => rw [hb] at hxb34; cases hxb34
    | cons _ _ => simp
  -- Finally, chronological induction along `recs` shows `cOutList ⊆ InSpan quadXorMod genQ`!
  let genQ : List QuadForm :=
    (b34Recs.map CreationRec.q) ++ (m5Recs.map CreationRec.q) ++ (type1.map lowParent)
  have hnonOut_in_genQ : ∀ q, q ∈ recs.map CreationRec.q → q ∉ cOutList → InSpan quadXorMod genQ q := by
    intro q hqin hqnout
    rw [List.mem_map] at hqin
    obtain ⟨x, hx_recs, rfl⟩ := hqin
    have hmem_filt : ∀ {z : CreationRec} {zs : List CreationRec} {P : CreationRec → Bool},
        z ∈ zs → P z = true → z ∈ zs.filter P := by
      intro z zs P hzin hpz
      induction zs with
      | nil => cases hzin
      | cons y ys ihy =>
        simp only [List.filter]
        cases hzin with
        | head => simp [hpz]
        | tail _ hyin => split <;> simp [ihy hyin]
    have hx_non : x ∈ nonOutRecs := hmem_filt hx_recs (decide_eq_true hqnout)
    apply inSpan_mem quadXorMod genQ
    by_cases h4 : ImDimLe x.q 4
    · have hxb : x ∈ b34Recs := hmem_filt hx_non (decide_eq_true h4)
      dsimp [genQ]
      exact List.mem_append_left _ (List.mem_append_left _ (by rw [List.mem_map]; exact ⟨x, hxb, rfl⟩))
    · have hxm : x ∈ m5Recs := hmem_filt hx_non (decide_eq_true h4)
      dsimp [genQ]
      exact List.mem_append_left _ (List.mem_append_right _ (by rw [List.mem_map]; exact ⟨x, hxm, rfl⟩))
  have hchron_span : ∀ q ∈ recs.map CreationRec.q, q ∈ cOutList → InSpan quadXorMod genQ q := by
    suffices ∀ (rs : List CreationRec) (seen : List QuadForm),
        ValidCreationLog seen rs →
        (∀ r ∈ rs, r ∈ recs) →
        (∀ s ∈ seen, s ∈ recs.map CreationRec.q ∧ (s ∈ cOutList → InSpan quadXorMod genQ s)) →
        ∀ q ∈ rs.map CreationRec.q, q ∈ cOutList → InSpan quadXorMod genQ q by
      exact this recs [] hvlog (fun _ h => h) (fun _ h => by cases h)
    intro rs seen hv hrs_sub hseen_sp
    induction rs generalizing seen with
    | nil => intro _ h; cases h
    | cons hd tl ih =>
      rcases hv with ⟨_, _, hadd, _, _, hp1, hp2, hrest⟩
      have hhd_recs : hd ∈ recs := hrs_sub hd (List.Mem.head _)
      have hhd_span : hd.q ∈ cOutList → InSpan quadXorMod genQ hd.q := by
        intro hhd_cout
        have hmem_filt : ∀ {z : CreationRec} {zs : List CreationRec} {P : CreationRec → Bool},
            z ∈ zs → P z = true → z ∈ zs.filter P := by
          intro z zs P hzin hpz
          induction zs with
          | nil => cases hzin
          | cons y ys ihy =>
            simp only [List.filter]
            cases hzin with
            | head => simp [hpz]
            | tail _ hyin => split <;> simp [ihy hyin]
        have hhd_out : hd ∈ outRecs := hmem_filt hhd_recs (decide_eq_true hhd_cout)
        by_cases h12 : ¬ isH3 hd.q1 ∨ ¬ isH3 hd.q2
        · have hhd_t1 : hd ∈ type1 := hmem_filt hhd_out (decide_eq_true h12)
          obtain ⟨_, _, hhl_add, _, _, hh5, hh_nout, _⟩ := htype1_props hd hhd_t1
          rw [hhl_add]
          apply inSpan_add quadXorMod genQ
          · have hpin_recs : highParent hd ∈ recs.map CreationRec.q := by
              obtain ⟨hp1_in, hp2_in⟩ := hparent_in_recs hd hhd_recs
              have hh3 : isH3 (highParent hd) := isH3_of_isH5 hh5
              unfold highParent at hh3 ⊢
              split at hh3 ⊢
              · exact hp2_in hh3
              · exact hp1_in hh3
            exact hnonOut_in_genQ (highParent hd) hpin_recs hh_nout
          · apply inSpan_mem quadXorMod genQ
            dsimp [genQ]
            exact List.mem_append_right _ (by rw [List.mem_map]; exact ⟨hd, hhd_t1, rfl⟩)
        · have hboth : isH3 hd.q1 ∧ isH3 hd.q2 := by
            by_cases h1 : isH3 hd.q1
            · by_cases h2 : isH3 hd.q2
              · exact ⟨h1, h2⟩
              · exact False.elim (h12 (Or.inr h2))
            · exact False.elim (h12 (Or.inl h1))
          have hs1_seen := hp1 hboth.1
          have hs2_seen := hp2 hboth.2
          rw [hadd]
          apply inSpan_add quadXorMod genQ
          · by_cases hc1 : hd.q1 ∈ cOutList
            · exact (hseen_sp hd.q1 hs1_seen).2 hc1
            · exact hnonOut_in_genQ hd.q1 (hseen_sp hd.q1 hs1_seen).1 hc1
          · by_cases hc2 : hd.q2 ∈ cOutList
            · exact (hseen_sp hd.q2 hs2_seen).2 hc2
            · exact hnonOut_in_genQ hd.q2 (hseen_sp hd.q2 hs2_seen).1 hc2
      have hseen' : ∀ s ∈ seen ++ [hd.q], s ∈ recs.map CreationRec.q ∧ (s ∈ cOutList → InSpan quadXorMod genQ s) := by
        intro s hs
        rcases List.mem_append.mp hs with hs0 | hshd
        · exact hseen_sp s hs0
        · simp at hshd; subst hshd
          exact ⟨by rw [List.mem_map]; exact ⟨hd, hhd_recs, rfl⟩, hhd_span⟩
      intro q hq hq_cout
      simp only [List.map_cons] at hq
      cases hq with
      | head => exact hhd_span hq_cout
      | tail _ hq_tl =>
        exact ih (seen ++ [hd.q]) hrest (fun r hr => hrs_sub r (List.Mem.tail _ hr)) hseen' q hq_tl hq_cout
  -- Apply `pivots_le_length` to `cOutList` (`length = 16`) and `genQ`!
  have hclen : cOutList.length = 16 := by decide
  have h16_le_gen : 16 ≤ genQ.length := by
    have hle := pivots_le_length quadXorMod genQ cOutList evalCOutPivot
      evalCOutPivot_zero evalCOutPivot_add
      (fun i j hi hj => evalCOutPivot_cOutList i j (by rw [hclen] at hi; exact hi) (by rw [hclen] at hj; exact hj))
      (fun q hq => hchron_span q (hcout q hq) hq)
    rw [hclen] at hle
    exact hle
  have hgen_len : genQ.length = b34Recs.length + m5Recs.length + k := by
    simp [genQ, k]
  refine ⟨?_, hhigh_ge_32⟩
  omega

/-! ### Part 6: Master Space-Time + Algebra Lower Bound (`p.cost ≥ 302`) -/

theorem matmul4x4_cost_ge_302 (p : Program) (hv : ValidMatmul4x4 p) :
    p.cost ≥ 302 := by
  obtain ⟨_, _, _, finalMem, opsCost, hrun, hcol⟩ := unpack_valid p hv
  let initMem := List.zip p.inputs (symbolicInputs 4)
  have hops_pos := runOps_srcs_pos p.ops hrun
  have hout_pos := (collectOutputs_props p.outputs hcol).2.1
  have htier := cost_ge_tier_sum p hops_pos hout_pos
  have hexit := exitReads_sum_ge_50 hcol
  -- Tier `S = 0`: `60 + 30 + 32 = 122`
  have hsplit0 := opsReadsAbove_0_eq_three_split p.ops hrun
  have h30_ess := essMulWedges_len_ge_30 p hrun hcol
  have hqz0_2m := traceQZeroAbove_0_ge_two_mul_ess p.ops initMem finalMem 0 opsCost p.outputs hrun
    (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1)
  have hlow0 := traceLowQAbove_0_ge_30 p hrun hcol
  -- `buildCreations` bounds (`traceHighQAbove 0 ≥ 32` & `traceQNonZeroAbove 1 ≥ 25`):
  obtain ⟨hvlog, hfin_seen, hqnz1_ge, hhi0_ge⟩ :=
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
    simp only [cOutList, List.mem_map, List.mem_finRange, true_and] at hq
    obtain ⟨idx, rfl⟩ := hq
    have hidx : idx.val < p.outputs.length := by rw [hlen_out]; exact idx.isLt
    have hm := hnth_out idx.val hidx
    have hq_eq : qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val) = cOutIdx idx := by
      have : idx.val = 4 * (idx.val / 4) + idx.val % 4 := by omega
      conv => lhs; rw [this]
      exact qOfPoly_expected ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩
    rw [← hq_eq]
    exact hfin_seen _ _ hm (fun hd2 => cOutIdx_not_imDimLe_7 idx (imDimLe_mono (by omega) hd2))
  obtain ⟨hrecs_25, hhigh_32⟩ := creation_hierarchy_bounds (buildCreations initMem [] p.ops) hvlog hcout_in_recs
  -- Tiers `S = 1, 4, 9, 16, 25`:
  have hsplit1 := opsReadsAbove_eq_two_split 1 p.ops hrun
  have hsplit4 := opsReadsAbove_eq_two_split 4 p.ops hrun
  have hsplit9 := opsReadsAbove_eq_two_split 9 p.ops hrun
  have hsplit16 := opsReadsAbove_eq_two_split 16 p.ops hrun
  have hsplit25 := opsReadsAbove_eq_two_split 25 p.ops hrun
  have hqz1 := traceQZeroAbove_ge_sub 1 p hrun hcol
  have hqz4 := traceQZeroAbove_ge_sub 4 p hrun hcol
  have hqz9 := traceQZeroAbove_ge_sub 9 p hrun hcol
  have hqz16 := traceQZeroAbove_ge_sub 16 p hrun hcol
  have hqz25 := traceQZeroAbove_ge_sub 25 p hrun hcol
  unfold opsReadsAbove at htier
  omega

end Matmul4x4.Proofs.SpaceTime