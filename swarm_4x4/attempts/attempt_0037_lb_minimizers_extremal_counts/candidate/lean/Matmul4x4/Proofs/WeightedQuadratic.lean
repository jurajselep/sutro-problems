import Matmul4x4.Proofs.FourUse

namespace Matmul4x4.Proofs.FourUse
open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Classical

private theorem weighted_zero_qAdd (q : QuadForm) : qAdd qZero q = q := by
  funext a b
  exact false_bxor (q a b)

private theorem weighted_qAdd_zero (q : QuadForm) : qAdd q qZero = q := by
  funext a b
  exact bxor_false (q a b)

private theorem weighted_qAdd_self (q : QuadForm) : qAdd q q = qZero := by
  funext a b
  exact bxor_self (q a b)

private theorem lowPot_subset (mem : Mem) {xs ys : List Nat}
    (h : ∀ a ∈ xs, isLowCell mem a → a ∈ ys) :
    lowPot mem xs ≤ lowPot mem ys := by
  apply noDup_sublist_le 0 (noDup_filter _ (noDup_dedupNat _))
  intro a ha
  obtain ⟨hm, hl⟩ := mem_filter_imp _ ha
  exact mem_filter_of _ ((mem_dedupNat _).mpr (h a ((mem_dedupNat _).mp hm) (of_decide_eq_true hl))) hl

private theorem add_sub_weighted_step (mem mem' : Mem) (d s t : Nat) (u v w : Poly)
    (live : List Nat) (seen : List QuadForm)
    (hs : s ≥ 1) (ht : t ≥ 1)
    (hu : memGet mem s = some u) (hv : memGet mem t = some v) (hw : memGet mem' d = some w)
    (hother : ∀ a, a ≠ d → memGet mem' a = memGet mem a)
    (hq : qOfPoly w = qAdd (qOfPoly u) (qOfPoly v))
    (hseen : ∀ a x, memGet mem a = some x → isH3 (qOfPoly x) → qOfPoly x ∈ seen) :
    2 * lowPot mem (if decide (d ∈ live) then s :: t :: live.filter (fun a => decide (a ≠ d)) else live) +
      2 * (if decide (isH3 (qOfPoly w) ∧ qOfPoly w ∉ seen) then
        recHighCost ⟨qOfPoly w, qOfPoly u, qOfPoly v⟩ else 0) ≤
      2 * lowPot mem' live + readPredCount isQNonZero 0 mem [s,t] +
          2 * readPredCount isQNonZero 1 mem [s,t] := by
  let rem := live.filter (fun a => decide (a ≠ d))
  let src := [s,t]
  let f := fun a => decide (isLowCell mem a)
  let lc := (dedupNat live).filter (fun a => decide (isLowCell mem' a))
  have hpass (a : Nat) (ha : a ∈ live) (hne : a ≠ d) (hl : isLowCell mem a) : a ∈ lc := by
    have hl' : isLowCell mem' a := by unfold isLowCell at *; rw [hother a hne]; exact hl
    exact mem_filter_of _ ((mem_dedupNat _).mpr ha) (decide_eq_true hl')
  have hbound (xs : List Nat) (hxs : ∀ a ∈ src, isLowCell mem a → a ∈ xs) :
      lowPot mem (if decide (d ∈ live) then s :: t :: rem else live) ≤ xs.length + lowPot mem' live := by
    change _ ≤ xs.length + lc.length
    rw [← List.length_append]
    apply noDup_sublist_le 0 (noDup_filter _ (noDup_dedupNat _))
    intro a ha
    obtain ⟨ha, hl⟩ := mem_filter_imp _ ha
    rw [mem_dedupNat] at ha
    have hlow : isLowCell mem a := of_decide_eq_true hl
    by_cases h : d ∈ live
    · rw [if_pos (decide_eq_true h)] at ha
      change a ∈ src ++ rem at ha
      rcases List.mem_append.mp ha with ha | ha
      · exact List.mem_append_left _ (hxs a ha hlow)
      · obtain ⟨ha, hn⟩ := mem_filter_imp _ ha
        exact List.mem_append_right _ (hpass a ha (of_decide_eq_true hn) hlow)
    · rw [if_neg (fun hd => h (of_decide_eq_true hd))] at ha
      exact List.mem_append_right _ (hpass a ha (fun he => h (he ▸ ha)) hlow)
  have hlow (a : Nat) (x : Poly) (hm : memGet mem a = some x) :
      isLowCell mem a ↔ isLowQ x := by
    constructor
    · rintro ⟨y, hy, hl⟩
      rw [hm] at hy
      cases Option.some.inj hy
      exact hl
    · intro hl
      exact ⟨x, hm, hl⟩
  have hnew_u (hz : isQZero u) : ¬ (isH3 (qOfPoly w) ∧ qOfPoly w ∉ seen) := by
    have he : qOfPoly w = qOfPoly v := by rw [hq, hz, weighted_zero_qAdd]
    rw [he]
    exact fun h => h.2 (hseen t v hv h.1)
  have hnew_v (hz : isQZero v) : ¬ (isH3 (qOfPoly w) ∧ qOfPoly w ∉ seen) := by
    have he : qOfPoly w = qOfPoly u := by rw [hq, hz, weighted_qAdd_zero]
    rw [he]
    exact fun h => h.2 (hseen s u hu h.1)
  have hsingle (a : Nat) (x : Poly) (hm : memGet mem a = some x)
      (he : qOfPoly w = qOfPoly x) (hxs : ∀ b ∈ src, isLowCell mem b → b = a) :
      lowPot mem (if decide (d ∈ live) then s :: t :: rem else live) ≤ lowPot mem' live := by
    by_cases hd : d ∈ live
    · rw [if_pos (decide_eq_true hd)]
      apply Nat.le_trans (lowPot_subset mem (ys := a :: rem) ?_)
        (single_src_lowPot_le mem mem' d a x w live hd hm hw hother
          (by intro hl; simpa only [isLowQ, he] using hl))
      intro b hb hl
      change b ∈ src ++ rem at hb
      rcases List.mem_append.mp hb with hb | hb
      · rw [hxs b hb hl]; exact List.Mem.head _
      · exact List.Mem.tail _ hb
    · -- No source enters the live list when the destination is dead.
      rw [if_neg (fun h => hd (of_decide_eq_true h))]
      apply noDup_sublist_le 0 (noDup_filter _ (noDup_dedupNat _))
      intro b hb
      obtain ⟨hb, hl⟩ := mem_filter_imp _ hb
      have hb' := (mem_dedupNat _).mp hb
      exact hpass b hb' (fun he => hd (he ▸ hb')) (of_decide_eq_true hl)
  by_cases hzu : isQZero u
  · rw [if_neg (fun h => hnew_u hzu (of_decide_eq_true h))]
    have he : qOfPoly w = qOfPoly v := by rw [hq, hzu, weighted_zero_qAdd]
    have hle := hsingle t v hv he (by
      intro b hb hl
      simp [src] at hb
      rcases hb with he | he
      · rw [he] at hl
        exact False.elim (((hlow s u hu).mp hl).1 hzu)
      · exact he)
    dsimp only [rem] at hle
    omega
  by_cases hzv : isQZero v
  · rw [if_neg (fun h => hnew_v hzv (of_decide_eq_true h))]
    have he : qOfPoly w = qOfPoly u := by rw [hq, hzv, weighted_qAdd_zero]
    have hle := hsingle s u hu he (by
      intro b hb hl
      simp [src] at hb
      rcases hb with he | he
      · exact he
      · rw [he] at hl
        exact False.elim (((hlow t v hv).mp hl).1 hzv))
    dsimp only [rem] at hle
    omega
  have hqnz0 : readPredCount isQNonZero 0 mem [s,t] = 2 := by
    simp only [readPredCount, sumList_cons, sumList_nil, hu, hv]
    rw [b2n_decide_pos (show s > 0 ∧ isQNonZero u from ⟨by omega, hzu⟩),
        b2n_decide_pos (show t > 0 ∧ isQNonZero v from ⟨by omega, hzv⟩)]
  rw [hqnz0]
  by_cases hst : s = t
  · subst t
    rw [hu] at hv
    cases Option.some.inj hv
    have hzero : qOfPoly w = qZero := by rw [hq, weighted_qAdd_self]
    have hn : ¬ (isH3 (qOfPoly w) ∧ qOfPoly w ∉ seen) := by
      rw [hzero]
      exact fun h => h.1 (imDimLe_mono (by omega) imDimLe_zero)
    rw [if_neg (fun h => hn (of_decide_eq_true h))]
    have hle := hbound [s] (by intro b hb _; simpa [src] using hb)
    simp only [rem, List.length_cons, List.length_nil] at hle
    omega
  have hqnz1 : 1 ≤ readPredCount isQNonZero 1 mem [s,t] := by
    simp only [readPredCount, sumList_cons, sumList_nil, hu, hv]
    have hgt : s > 1 ∨ t > 1 := by omega
    rcases hgt with h | h
    · rw [b2n_decide_pos (show s > 1 ∧ isQNonZero u from ⟨h, hzu⟩)]
      omega
    · rw [b2n_decide_pos (show t > 1 ∧ isQNonZero v from ⟨h, hzv⟩)]
      omega
  have hle := hbound (src.filter f) (by intro a ha hl; exact mem_filter_of _ ha (decide_eq_true hl))
  have hcount : (src.filter f).length + recHighCost ⟨qOfPoly w, qOfPoly u, qOfPoly v⟩ ≤ 2 := by
    have hdisj (a : Nat) (x : Poly) (hm : memGet mem a = some x) :
        b2n (f a) + b2n (decide (isH3 (qOfPoly x))) ≤ 1 := by
      dsimp only [f]
      by_cases hl : isLowCell mem a
      · have hn : ¬ isH3 (qOfPoly x) := fun h => h ((hlow a x hm).mp hl).2
        rw [b2n_decide_pos hl, b2n_decide_neg hn]
        omega
      · rw [b2n_decide_neg hl]
        have := b2n_le_one (decide (isH3 (qOfPoly x)))
        omega
    have h1 := hdisj s u hu
    have h2 := hdisj t v hv
    have hlen : (src.filter f).length = b2n (f s) + b2n (f t) := by
      dsimp only [src]
      cases h1' : f s <;> cases h2' : f t <;> simp [h1', h2', b2n]
    rw [hlen]
    unfold recHighCost
    dsimp only []
    omega
  dsimp only [rem] at hle
  by_cases hn : isH3 (qOfPoly w) ∧ qOfPoly w ∉ seen
  · rw [if_pos (decide_eq_true hn)]
    omega
  · rw [if_neg (fun h => hn (of_decide_eq_true h))]
    omega

/-- The original backward scan can count quadratic sources of a cancelling sum.
    A repeated source adds at most one live cell, and both tier-zero reads pay for it.
    Two distinct quadratic sources include a tier-one read, so their weighted budget
    also covers first-creation charges. -/
theorem qLive_weighted_telescoping (ops : List Inst) :
    ∀ (mem finalMem : Mem) (cost finalCost : Nat) (outLive : List Nat) (seen : List QuadForm),
      runOps mem cost ops = some (finalMem, finalCost) →
      (∀ a v, memGet mem a = some v → ValidDeg v) →
      (∀ a v, memGet mem a = some v → isH3 (qOfPoly v) → qOfPoly v ∈ seen) →
      2 * lowPot mem (qLiveBefore ops outLive) +
        2 * (collectEssMulWedges mem ops outLive).length +
        2 * sumList recHighCost (buildCreations mem seen ops) ≤
        2 * lowPot finalMem outLive + traceCount isQNonZero 0 mem ops + 2 * traceCount isQNonZero 1 mem ops := by
  induction ops with
  | nil =>
    intro mem finalMem _ _ outLive seen hrun _ _
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, _⟩
    simp [qLiveBefore, collectEssMulWedges, buildCreations, traceCount]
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
      let liveAfter := qLiveBefore rest outLive
      simp only [qLiveBefore, collectEssMulWedges, buildCreations, traceCount, hs0]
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
        let L_before := (dedupNat (stepQLive (.mul d s1 s2) liveAfter)).filter (fun a => decide (isLowCell mem a))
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
          have hpot_b : lowPot mem (stepQLive (.mul d s1 s2) liveAfter) = L_before.length := rfl
          have hpot_a : lowPot mem' liveAfter = L_after.length := rfl
          dsimp only [liveAfter] at hpot_b hpot_a hle
          rw [hpot_b]; rw [hpot_a] at ihr
          omega
        · rw [if_neg hcond]
          have hle := noDup_sublist_le 0 hnd_before (ys := L_after) (fun x hx => (hsub_base x hx).1)
          have hpot_b : lowPot mem (stepQLive (.mul d s1 s2) liveAfter) = L_before.length := rfl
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
        have hstep_copy : lowPot mem (stepQLive (.copy d s) liveAfter) ≤ lowPot mem' liveAfter := by
          change lowPot mem (if decide (d ∈ liveAfter) then
            s :: liveAfter.filter (fun a => decide (a ≠ d)) else liveAfter) ≤ lowPot mem' liveAfter
          by_cases hd_in : d ∈ liveAfter
          · rw [if_pos (decide_eq_true hd_in)]
            exact single_src_lowPot_le mem mem' d s vs vs liveAfter hd_in hm hmd
              (fun a had => stepInst_other_eq hs had) id
          · rw [if_neg (fun h => hd_in (of_decide_eq_true h))]
            apply noDup_sublist_le 0 (noDup_filter _ (noDup_dedupNat _))
            intro a ha
            obtain ⟨hadup, hlow⟩ := mem_filter_imp _ ha
            have halive : a ∈ liveAfter := (mem_dedupNat liveAfter).mp hadup
            have had : a ≠ d := fun he => hd_in (he ▸ halive)
            have hlow_a : isLowCell mem a := of_decide_eq_true hlow
            have hlow_a' : isLowCell mem' a := by
              unfold isLowCell at *
              rw [stepInst_other_eq hs had]
              exact hlow_a
            exact mem_filter_of _ hadup (decide_eq_true hlow_a')
        dsimp only [liveAfter] at hstep_copy
        omega
      | add d s1 s2 =>
        obtain ⟨v1, v2, hm1, hm2, hmem_eq⟩ := stepInst_add_inv hs
        have hmd : memGet mem' d = some (polyAdd v1 v2) := by rw [hmem_eq]; exact memGet_memSet_eq _ _ _
        have hs1_pos : s1 ≥ 1 := (hsrcs s1 (by simp [instSrcs])).1
        have hs2_pos : s2 ≥ 1 := (hsrcs s2 (by simp [instSrcs])).1
        have hstep := add_sub_weighted_step mem mem' d s1 s2 v1 v2 (polyAdd v1 v2) liveAfter seen
          hs1_pos hs2_pos hm1 hm2 hmd (fun a had => stepInst_other_eq hs had) (qOfPoly_polyAdd v1 v2) hseen
        simp only [hm1, hm2, hmd]
        have hlb_eq : stepQLive (.add d s1 s2) liveAfter =
            (if decide (d ∈ liveAfter) then s1 :: s2 :: liveAfter.filter (fun a => decide (a ≠ d))
              else liveAfter) := rfl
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
        have hstep := add_sub_weighted_step mem mem' d s1 s2 v1 v2 (polySub v1 v2) liveAfter seen
          hs1_pos hs2_pos hm1 hm2 hmd (fun a had => stepInst_other_eq hs had) (qOfPoly_polySub v1 v2) hseen
        simp only [hm1, hm2, hmd]
        have hlb_eq : stepQLive (.sub d s1 s2) liveAfter =
            (if decide (d ∈ liveAfter) then s1 :: s2 :: liveAfter.filter (fun a => decide (a ≠ d))
              else liveAfter) := rfl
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

end Matmul4x4.Proofs.FourUse
