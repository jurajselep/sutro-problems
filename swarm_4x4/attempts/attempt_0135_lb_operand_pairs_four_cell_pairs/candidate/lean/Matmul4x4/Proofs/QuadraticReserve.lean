import Matmul4x4.Proofs.FourUse

namespace Matmul4x4.Proofs.QuadraticReserve
open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Classical

private theorem qAdd_zero' (x : QuadForm) : qAdd x qZero = x := by funext a b; exact bxor_false (x a b)
private theorem zero_qAdd' (x : QuadForm) : qAdd qZero x = x := by funext a b; exact false_bxor (x a b)
private theorem qAdd_self' (x : QuadForm) : qAdd x x = qZero := by funext a b; exact bxor_self (x a b)

private theorem addSub (mem mem' : Mem) (d s1 s2 : Nat) (v1 v2 vd : Poly)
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
      lowPot mem' liveAfter + (if isQZero vd then 0 else readPredCount isQNonZero 0 mem [s1, s2]) := by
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
    L_after.length + (if isQZero vd then 0 else readPredCount isQNonZero 0 mem [s1, s2])
  by_cases hz : isQZero vd
  · have hnone : ¬ (isH3 q ∧ q ∉ seen) := by
      intro h
      exact h.1 (by dsimp [q]; rw [hz]; exact imDimLe_mono (by decide) imDimLe_zero)
    rw [if_pos hz, if_neg (show ¬ decide (isH3 q ∧ q ∉ seen) = true from
      fun h => hnone (of_decide_eq_true h))]
    by_cases hd : d ∈ liveAfter
    · simpa [hd, hz] using hrem_le
    · simpa [hd] using hdead_le hd
  rw [if_neg hz]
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
    have hqnz0 : readPredCount isQNonZero 0 mem [s1, s2] = 2 := by
      simp [readPredCount, sumList, hm1, hm2, hq1_ne, hq2_ne, show 0 < s1 by omega, show 0 < s2 by omega, b2n]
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
            have hqnz0 : readPredCount isQNonZero 0 mem [s1, s2] = 2 := by
              simp [readPredCount, sumList, hm1, hm2, show isQNonZero v1 from hq1, show isQNonZero v2 from hq2, show 0 < s1 by omega, show 0 < s2 by omega, b2n]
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

/-- Quadratic source reads of ADD/SUB operations with quadratic-zero output. -/
noncomputable def cancellationAt (threshold : Nat) : Mem → List Inst → Nat
  | _, [] => 0
  | mem, inst :: rest =>
    match stepInst mem 0 inst with
    | none => 0
    | some (next, _) =>
      (match inst with
       | .add d _ _ | .sub d _ _ =>
         if ((memGet next d).map (fun v => decide (isQZero v))).getD false then
           readPredCount isQNonZero threshold mem (instSrcs inst) else 0
       | _ => 0) + cancellationAt threshold next rest

theorem cancellationAt_one (m : Mem) (ops : List Inst) :
    cancellationAt 1 m ops = cancellationReads m ops := by
  induction ops generalizing m with
  | nil => rfl
  | cons i rest ih =>
    simp only [cancellationAt, cancellationReads]
    cases stepInst m 0 i with
    | none => rfl
    | some mc => rcases mc with ⟨m', cost⟩; exact congrArg (fun n => _ + n) (ih m')

theorem cancellationAt_mono {a b : Nat} (h : a ≤ b) (m : Mem) (ops : List Inst) :
    cancellationAt b m ops ≤ cancellationAt a m ops := by
  induction ops generalizing m with
  | nil => exact Nat.le_refl _
  | cons i rest ih =>
    simp only [cancellationAt]
    cases stepInst m 0 i with
    | none => exact Nat.le_refl _
    | some mc =>
      rcases mc with ⟨m', cost⟩
      have ht := ih m'
      have hp := readPredCount_mono (P := isQNonZero) h m (instSrcs i)
      cases i <;> dsimp only [] <;> first | simpa only [Nat.zero_add] using ht | split <;> omega

theorem scan_zero (ops : List Inst) :
    ∀ (mem finalMem : Mem) (cost finalCost : Nat) (outLive : List Nat) (seen : List QuadForm),
      runOps mem cost ops = some (finalMem, finalCost) →
      (∀ a v, memGet mem a = some v → ValidDeg v) →
      (∀ a v, memGet mem a = some v → isH3 (qOfPoly v) → qOfPoly v ∈ seen) →
      lowPot mem (qLiveExactBefore mem ops outLive) +
        (collectEssMulWedgesExact mem ops outLive).length +
        sumList recHighCost (buildCreations mem seen ops) + cancellationAt 0 mem ops ≤
        lowPot finalMem outLive + traceCount isQNonZero 0 mem ops := by
  induction ops with
  | nil =>
    intro mem finalMem _ _ outLive seen hrun _ _
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, _⟩
    simp [qLiveExactBefore, collectEssMulWedgesExact, buildCreations, traceCount, cancellationAt]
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
      simp only [qLiveExactBefore, collectEssMulWedgesExact, buildCreations, traceCount, cancellationAt, hs0]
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
        omega
      | add d s1 s2 =>
        obtain ⟨v1, v2, hm1, hm2, hmem_eq⟩ := stepInst_add_inv hs
        have hmd : memGet mem' d = some (polyAdd v1 v2) := by rw [hmem_eq]; exact memGet_memSet_eq _ _ _
        have hs1_pos : s1 ≥ 1 := (hsrcs s1 (by simp [instSrcs])).1
        have hs2_pos : s2 ≥ 1 := (hsrcs s2 (by simp [instSrcs])).1
        have hstep := addSub mem mem' d s1 s2 v1 v2 (polyAdd v1 v2) liveAfter seen
          hs1_pos hs2_pos hm1 hm2 hmd (fun a had => stepInst_other_eq hs had) (qOfPoly_polyAdd v1 v2) hseen
        simp only [hm1, hm2, hmd, Option.map_some, Option.getD_some]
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
          by_cases hz : isQZero (polyAdd v1 v2) <;> simp [hz] at hstep ⊢ <;> omega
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
          by_cases hz : isQZero (polyAdd v1 v2) <;> simp [hz] at hstep ⊢ <;> omega
      | sub d s1 s2 =>
        obtain ⟨v1, v2, hm1, hm2, hmem_eq⟩ := stepInst_sub_inv hs
        have hmd : memGet mem' d = some (polySub v1 v2) := by rw [hmem_eq]; exact memGet_memSet_eq _ _ _
        have hs1_pos : s1 ≥ 1 := (hsrcs s1 (by simp [instSrcs])).1
        have hs2_pos : s2 ≥ 1 := (hsrcs s2 (by simp [instSrcs])).1
        have hstep := addSub mem mem' d s1 s2 v1 v2 (polySub v1 v2) liveAfter seen
          hs1_pos hs2_pos hm1 hm2 hmd (fun a had => stepInst_other_eq hs had) (qOfPoly_polySub v1 v2) hseen
        simp only [hm1, hm2, hmd, Option.map_some, Option.getD_some]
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
          by_cases hz : isQZero (polySub v1 v2) <;> simp [hz] at hstep ⊢ <;> omega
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
          by_cases hz : isQZero (polySub v1 v2) <;> simp [hz] at hstep ⊢ <;> omega

/-- The final outputs have zero low-rank potential, so the joint potential
    charges both exact essential products and the high-rank creation reads. -/
theorem reserve_zero (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    (collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs).length + 32 +
      cancellationAt 0 (List.zip p.inputs (symbolicInputs 4)) p.ops ≤
      traceCount isQNonZero 0 (List.zip p.inputs (symbolicInputs 4)) p.ops := by
  let initMem := List.zip p.inputs (symbolicInputs 4)
  have htel := scan_zero p.ops initMem finalMem 0 opsCost p.outputs [] hrun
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

theorem reserve (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    (collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs).length + 32 +
      cancellationReads (List.zip p.inputs (symbolicInputs 4)) p.ops ≤
      traceCount isQNonZero 0 (List.zip p.inputs (symbolicInputs 4)) p.ops := by
  have h₀ := reserve_zero p hrun hcol
  have hc := cancellationAt_mono (by decide : 0 ≤ 1)
    (List.zip p.inputs (symbolicInputs 4)) p.ops
  rw [cancellationAt_one] at hc
  omega

end Matmul4x4.Proofs.QuadraticReserve
