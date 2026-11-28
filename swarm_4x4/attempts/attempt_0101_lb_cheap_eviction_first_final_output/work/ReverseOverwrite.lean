import Matmul4x4.Proofs.LoomisWhitney

namespace Matmul4x4.Proofs.ReverseOverwrite

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime
open Matmul4x4.Proofs.FourUse Matmul4x4.Proofs.LoomisWhitney

/-- A nonmultiplication use of a cut-resident value. The read at a
    read-modify-write instruction comes before the write. -/
def ReadBeforeKill (a : Nat) (ops : List Inst) : Prop :=
  ∃ pre i post, ops = pre ++ i :: post ∧ a ∉ pre.map instDst ∧
    a ∈ instSrcs i ∧ isMulInst i = false

private theorem read_cons {a : Nat} {i : Inst} {ops : List Inst}
    (h : ReadBeforeKill a ops) (hne : a ≠ instDst i) : ReadBeforeKill a (i :: ops) := by
  obtain ⟨pre, j, post, rfl, hn, hs, hj⟩ := h
  refine ⟨i :: pre, j, post, rfl, ?_, hs, hj⟩
  simp [hne, hn]

private theorem outside_span_src {gs : List LinVec} {m m' : Mem} {c c' : Nat} {i : Inst}
    (hs : stepInst m c i = some (m', c'))
    (hdeg : ∀ a v, memGet m a = some v → ValidDeg v)
    {v : Poly} (hv : memGet m' (instDst i) = some v)
    (hbad : ¬ InSpan linXorMod gs (lOfPoly v)) :
    isMulInst i = false ∧
      ∃ a w, a ∈ instSrcs i ∧ memGet m a = some w ∧ ¬ InSpan linXorMod gs (lOfPoly w) := by
  classical
  cases i with
  | copy d s =>
    obtain ⟨w, hw, rfl⟩ := stepInst_copy_inv hs
    simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
    subst v
    exact ⟨rfl, s, w, by simp [instSrcs], hw, hbad⟩
  | add d s t | sub d s t =>
    obtain ⟨u, w, hu, hw, rfl⟩ := by
      first | exact stepInst_add_inv hs | exact stepInst_sub_inv hs
    simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
    subst v
    first | rw [lOfPoly_polyAdd] at hbad | rw [lOfPoly_polySub] at hbad
    by_cases h : InSpan linXorMod gs (lOfPoly u)
    · exact ⟨rfl, t, w, by simp [instSrcs], hw, fun h' => hbad (inSpan_add linXorMod gs h h')⟩
    · exact ⟨rfl, s, u, by simp [instSrcs], hu, h⟩
  | mul d s t =>
    obtain ⟨u, w, z, hu, hw, hp, rfl⟩ := stepInst_mul_inv hs
    simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
    subst v
    rw [(polyMulChecked_props (hdeg s u hu) (hdeg t w hw) hp).2.1] at hbad
    exact False.elim (hbad (inSpan_zero linXorMod gs))

/-- Trace an out-of-span operand back to a version present at the cut.
    Either the target is unchanged or a nonmultiplication read transported
    an out-of-span value before any write to its address. -/
theorem operand_origin (gs : List LinVec) (ops : List Inst)
    {m f : Mem} {c cf : Nat} (hrun : runOps m c ops = some (f, cf))
    (hdeg : ∀ a v, memGet m a = some v → ValidDeg v)
    {target : Nat} {v : Poly} (hv : memGet f target = some v)
    (hbad : ¬ InSpan linXorMod gs (lOfPoly v)) :
    ∃ a w, memGet m a = some w ∧ ¬ InSpan linXorMod gs (lOfPoly w) ∧
      ((a = target ∧ a ∉ ops.map instDst) ∨ ReadBeforeKill a ops) := by
  induction ops generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hrun
    exact ⟨target, v, hrun.1 ▸ hv, hbad, Or.inl ⟨rfl, by simp⟩⟩
  | cons i ops ih =>
    simp only [runOps] at hrun
    cases hs : stepInst m c i with
    | none => simp [hs] at hrun
    | some next =>
      obtain ⟨m', c'⟩ := next
      rw [hs] at hrun
      obtain ⟨a, w, hw, hb, hread⟩ :=
        ih hrun (stepInst_preserves_validDeg hdeg hs)
      by_cases he : a = instDst i
      · subst a
        obtain ⟨hnm, b, u, hsrc, hu, hout⟩ := outside_span_src hs hdeg hw hb
        exact ⟨b, u, hu, hout, Or.inr ⟨[], i, ops, rfl, by simp, hsrc, hnm⟩⟩
      · rw [stepInst_other_eq hs he] at hw
        refine ⟨a, w, hw, hb, ?_⟩
        rcases hread with ⟨rfl, hn⟩ | hread
        · exact Or.inl ⟨rfl, by simp [he, hn]⟩
        · exact Or.inr (read_cons hread he)

/-- A future cheap operand outside the cut's cheap span forces an expensive
    nonmultiplication read of a cut-resident version. -/
theorem cheap_operand_requires_import (S : Nat) (gs : List LinVec) (ops : List Inst)
    {m f : Mem} {c cf : Nat}
    (hrun : runOps m c ops = some (f, cf))
    (hdeg : ∀ a v, memGet m a = some v → ValidDeg v)
    (hcheap : ∀ a ≤ S, ∀ w, memGet m a = some w → InSpan linXorMod gs (lOfPoly w))
    {target : Nat} (htarget : target ≤ S) {v : Poly} (hv : memGet f target = some v)
    (hbad : ¬ InSpan linXorMod gs (lOfPoly v)) :
    ∃ a w, S < a ∧ memGet m a = some w ∧ ¬ InSpan linXorMod gs (lOfPoly w) ∧
      ReadBeforeKill a ops := by
  obtain ⟨a, w, hw, hn, hread⟩ := operand_origin gs ops hrun hdeg hv hbad
  have hgt := Nat.lt_of_not_ge (fun ha => hn (hcheap a ha w hw))
  exact ⟨a, w, hgt, hw, hn, hread.resolve_left (fun he => (Nat.not_le_of_gt hgt) (he.1 ▸ htarget))⟩

private theorem sum_positive {f : Nat → Nat} {a : Nat} {xs : List Nat}
    (ha : a ∈ xs) (h : 0 < f a) : 0 < sumList f xs := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    rw [sumList_cons]
    rcases List.mem_cons.mp ha with rfl | hm
    · omega
    · have := ih hm
      omega

private theorem read_charged (S : Nat) (pre : List Inst) (i : Inst) (post : List Inst)
    {m f : Mem} {c cf : Nat} {written : List Nat}
    (hrun : runOps m c (pre ++ i :: post) = some (f, cf))
    {a : Nat} {v : Poly} (ha : S < a) (hw : a ∈ written) (hv : memGet m a = some v)
    (hkill : a ∉ pre.map instDst) (hsrc : a ∈ instSrcs i) (hinst : isMulInst i = false)
    (hq : traceCount isQNonZero S m (pre ++ i :: post) = 0) :
    0 < traceWrNonMulQZero S m written (pre ++ i :: post) := by
  classical
  induction pre generalizing m c written with
  | nil =>
    simp only [List.nil_append, runOps] at hrun
    cases hs : stepInst m c i with
    | none => simp [hs] at hrun
    | some next =>
      obtain ⟨m', c'⟩ := next
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      have hz : isQZero v := by
        apply Classical.byContradiction
        intro hn
        have one : (match memGet m a with
          | some w => b2n (decide (a > S ∧ isQNonZero w))
          | none => 0) > 0 := by
          rw [hv]
          simp only [b2n_decide_pos (P := a > S ∧ isQNonZero v) ⟨ha, hn⟩, Nat.zero_lt_one]
        have hc : 0 < readPredCount isQNonZero S m (instSrcs i) := sum_positive hsrc one
        simp only [List.nil_append, traceCount, hs0] at hq
        omega
      have one : (match memGet m a with
        | some w => b2n (decide (a > S ∧ a ∈ written ∧ isQZero w))
        | none => 0) > 0 := by
        rw [hv]
        simp only [b2n_decide_pos (P := a > S ∧ a ∈ written ∧ isQZero v) ⟨ha, hw, hz⟩, Nat.zero_lt_one]
      have hc : 0 < wrPredCount S written m (instSrcs i) := sum_positive hsrc one
      simp only [List.nil_append, traceWrNonMulQZero, hs0, hinst, Bool.false_eq_true, ite_false]
      omega
  | cons j pre ih =>
    simp only [List.cons_append, runOps] at hrun
    cases hs : stepInst m c j with
    | none => simp [hs] at hrun
    | some next =>
      obtain ⟨m', c'⟩ := next
      rw [hs] at hrun
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      have hne : a ≠ instDst j := fun he => hkill (he ▸ List.Mem.head _)
      have hv' : memGet m' a = some v := by rwa [stepInst_other_eq hs hne]
      simp only [List.cons_append, traceCount, hs0] at hq
      have hpos := ih hrun (List.Mem.tail _ hw) hv'
        (fun hn => hkill (List.Mem.tail _ hn)) (by omega)
      simp only [List.cons_append, traceWrNonMulQZero, hs0]
      omega

/-- In a suffix with no expensive quadratic reads, an out-of-span cheap
    operand forces a written linear read if every unwritten resident's
    linear form is already in the span. -/
theorem outside_span_charges_written_read (S : Nat) (gs : List LinVec) (ops : List Inst)
    {m f : Mem} {c cf : Nat} {written : List Nat}
    (hrun : runOps m c ops = some (f, cf))
    (hdeg : ∀ a v, memGet m a = some v → ValidDeg v)
    (hcheap : ∀ a ≤ S, ∀ w, memGet m a = some w → InSpan linXorMod gs (lOfPoly w))
    (hunw : ∀ a ∉ written, ∀ w, memGet m a = some w → InSpan linXorMod gs (lOfPoly w))
    (hq : traceCount isQNonZero S m ops = 0)
    {target : Nat} (htarget : target ≤ S) {v : Poly} (hv : memGet f target = some v)
    (hbad : ¬ InSpan linXorMod gs (lOfPoly v)) :
    0 < traceWrNonMulQZero S m written ops := by
  classical
  obtain ⟨a, w, ha, hw, hn, pre, i, post, rfl, hkill, hsrc, hinst⟩ :=
    cheap_operand_requires_import S gs ops hrun hdeg hcheap htarget hv hbad
  have had : a ∈ written := Classical.byContradiction (fun hn' => hn (hunw a hn' w hw))
  exact read_charged S pre i post hrun ha had hw hkill hsrc hinst hq

#print axioms cheap_operand_requires_import
#print axioms outside_span_charges_written_read

end Matmul4x4.Proofs.ReverseOverwrite
