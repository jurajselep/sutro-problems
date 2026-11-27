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

end Matmul4x4.Proofs.FourUse
