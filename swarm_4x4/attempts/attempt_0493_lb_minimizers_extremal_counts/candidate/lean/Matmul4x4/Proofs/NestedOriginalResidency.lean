import Matmul4x4.Proofs.CutwidthM1
import Matmul4x4.Proofs.EvictionCharge

namespace Matmul4x4.Proofs.NestedOriginalResidency

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.CutwidthM1
open Matmul4x4.Proofs.FourUse Matmul4x4.Proofs.LoomisWhitney
open Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.Algebra

private theorem unw_zero {a : Nat} {written srcs : List Nat}
    (noPort : a ∉ srcs ∨ a ∈ written) : unwAddrHits a written srcs = 0 := by
  induction srcs with
  | nil => rfl
  | cons s rest ih =>
    have hh : ¬ (s = a ∧ a ∉ written) := by
      rintro ⟨rfl, hw⟩
      exact noPort.elim (fun h => h (List.Mem.head _)) hw
    have ht : a ∉ rest ∨ a ∈ written :=
      noPort.imp_left (fun h hr => h (List.Mem.tail _ hr))
    simp only [unwAddrHits, sumList_cons, b2n_decide_neg hh, Nat.zero_add]
    exact ih ht

private theorem no_original_ports (a : Nat) (ops : List Inst) (m : Mem)
    (w : List Nat) (h : a ∉ allSrcs ops ∨ a ∈ w) :
    traceUnwNonMulHits a m w ops = 0 ∧ traceUnwMulHits a m w ops = 0 := by
  induction ops generalizing m w with
  | nil => exact ⟨rfl, rfl⟩
  | cons i rest ih =>
    have hi : unwAddrHits a w (instSrcs i) = 0 := unw_zero
      (h.imp_left (fun hn hs => hn (List.mem_append_left (allSrcs rest) hs)))
    have ht : a ∉ allSrcs rest ∨ a ∈ instDst i :: w :=
      h.imp (fun hn hs => hn (List.mem_append_right (instSrcs i) hs)) (List.Mem.tail _)
    cases hs : stepInst m 0 i with
    | none => simp [traceUnwNonMulHits, traceUnwMulHits, hi, hs]
    | some r =>
      obtain ⟨hn, hm⟩ := ih r.1 (instDst i :: w) ht
      simp [traceUnwNonMulHits, traceUnwMulHits, hi, hs, hn, hm]

private theorem input_at_index (p : Program) (len : p.inputs.length = 32)
    {a : Nat} (input : a ∈ p.inputs) : ∃ u : Fin 32, nthDef 0 p.inputs u.val = a := by
  obtain ⟨j, hj, he⟩ := exists_nthDef_of_mem 0 p.inputs input
  exact ⟨⟨j, by omega⟩, he⟩

/-- An original input overwritten strictly before the cut paid its entire
first-version read budget in the prefix. -/
theorem overwritten_original_budget (p : Program) (valid : ValidMatmul4x4 p)
    {pre post : List Inst} (split : p.ops = pre ++ post)
    {a : Nat} (input : a ∈ p.inputs) (overwritten : a ∈ pre.map instDst) :
    let m := List.zip p.inputs (symbolicInputs 4)
    4 ≤ 4 * traceUnwNonMulHits a m [] pre + traceUnwMulHits a m [] pre := by
  obtain ⟨len, _, _, f, cf, run, col⟩ := unpack_valid p valid
  obtain ⟨u, hu⟩ := input_at_index p len input
  have budget := unw_input_4read p len run col u
  rw [split] at run
  obtain ⟨m, c, hp, ht⟩ := runOps_append pre post run
  obtain ⟨hn, hm⟩ := traceUnwHits_append pre post a [] hp ht
  have hit := (mem_writtenAfter_iff [] pre a).mpr (Or.inl overwritten)
  obtain ⟨zn, zm⟩ := no_original_ports a post m _ (Or.inr hit)
  dsimp only at budget ⊢
  rw [hu, split, hn, hm, zn, zm] at budget
  simpa using budget

/-- A multiplication cannot be the first read of an original input it overwrites.
Even with both source ports at its destination, it supplies fewer than four reads. -/
theorem mul_dst_not_virgin (p : Program) (valid : ValidMatmul4x4 p)
    {pre tail : List Inst} {i : Inst} (split : p.ops = pre ++ i :: tail)
    (mul : isMulInst i = true) (input : instDst i ∈ p.inputs) :
    instDst i ∈ allSrcs pre := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨len, _, _, f, cf, run, col⟩ := unpack_valid p valid
  obtain ⟨u, hu⟩ := input_at_index p len input
  have budget := unw_input_4read p len run col u
  rw [split] at run
  obtain ⟨m, c, hp, ht⟩ := runOps_append pre (i :: tail) run
  obtain ⟨np, mp⟩ := no_original_ports (instDst i) pre _ [] (Or.inl hn)
  obtain ⟨n, m'⟩ := traceUnwHits_append pre (i :: tail) (instDst i) [] hp ht
  dsimp only at budget
  rw [hu, split, n, m', np, mp, Nat.zero_add, Nat.zero_add] at budget
  simp only [runOps] at ht
  cases hs : stepInst m c i with
  | none => simp [hs] at ht
  | some r =>
    obtain ⟨next, cn⟩ := r
    obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
    obtain ⟨nt, mt⟩ := no_original_ports (instDst i) tail next (instDst i :: writtenAfter [] pre)
      (Or.inr (List.Mem.head _))
    simp only [traceUnwNonMulHits, traceUnwMulHits, mul, ite_true, hs0,
      Nat.zero_add] at budget
    rw [nt, mt, Nat.add_zero, Nat.mul_zero, Nat.zero_add] at budget
    cases i with
    | copy | add | sub => contradiction
    | mul d s t =>
      change 4 ≤ unwAddrHits d _ [s, t] at budget
      simp only [unwAddrHits, sumList_cons, sumList_nil] at budget
      generalize decide (s = d ∧ d ∉ writtenAfter [] pre) = x at budget
      generalize decide (t = d ∧ d ∉ writtenAfter [] pre) = y at budget
      cases x <;> cases y <;> simp [b2n] at budget

def Permanent (p : Program) (post : List Inst) (a : Nat) : Prop :=
  a ∈ p.outputs ∧ a ∉ post.map instDst

def Needed (p : Program) (post : List Inst) (a : Nat) : Prop :=
  a ∈ liveTau post p.outputs ∧ ¬ Permanent p post a

def Original (p : Program) (pre : List Inst) (a : Nat) : Prop :=
  a ∈ p.inputs ∧ a ∉ pre.map instDst

def Virgin (p : Program) (pre : List Inst) (a : Nat) : Prop :=
  a ∈ p.inputs ∧ a ∉ allSrcs pre

def NonzeroQuad (m : Mem) (a : Nat) : Prop :=
  qOfPoly ((memGet m a).getD []) ≠ qZero

noncomputable def indicator (p : Prop) : Nat := by
  classical exact if p then 1 else 0

noncomputable def bandCount (lo width : Nat) (p : Nat → Prop) : Nat :=
  sumList (fun a => indicator (p a)) (List.range' lo width)

private theorem band_count_le (lo width : Nat) (f : Nat → Nat)
    (h : ∀ a, f a ≤ 1) :
    sumList f (List.range' lo width) ≤ width := by
  have h' (xs : List Nat) : sumList f xs ≤ xs.length := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons a rest ih =>
      simp only [sumList_cons, List.length_cons]
      have ha := h a
      omega
  simpa only [List.length_range'] using h' (List.range' lo width)

private theorem permanent_quad (p : Program) {m f : Mem} {c cf : Nat} {post : List Inst}
    (run : runOps m c post = some (f, cf))
    (col : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost))
    {a : Nat} (permanent : Permanent p post a) : NonzeroQuad m a := by
  obtain ⟨j, hj, ha⟩ := exists_nthDef_of_mem 0 p.outputs permanent.1
  obtain ⟨len, _, hv⟩ := collectOutputs_props p.outputs col
  rw [expectedMatmulOutputs4_len] at len
  let row : Fin 4 := ⟨j / 4, by omega⟩
  let column : Fin 4 := ⟨j % 4, by omega⟩
  have hidx : 4 * row.val + column.val = j := by dsimp [row, column]; omega
  have value := hv j hj
  rw [ha, runOps_not_dst_eq post run permanent.2] at value
  have coeff := qOfPoly_expected row column
  rw [hidx] at coeff
  unfold NonzeroQuad
  rw [value]
  simp only [Option.getD_some, coeff]
  intro zero
  have hn := cOutIdx_not_imDimLe_7 ⟨j, by omega⟩
  change ¬ ImDimLe (cOut row column) 7 at hn
  apply hn
  rw [zero]
  exact imDimLe_mono (by decide) imDimLe_zero

private theorem original_pure (p : Program) (len : p.inputs.length = 32)
    {pre : List Inst} {m : Mem} {c : Nat}
    (run : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m, c))
    {a : Nat} (original : Original p pre a) : ¬ NonzeroQuad m a := by
  have equalLen : p.inputs.length = (symbolicInputs 4).length := by rw [len]; rfl
  obtain ⟨v, hv⟩ := memGet_zip_of_mem_keys equalLen original.1
  have hq := (initMem_validDeg_and_qZero p.inputs a v hv).2
  unfold NonzeroQuad
  rw [runOps_not_dst_eq pre run original.2, hv]
  exact fun hn => hn hq

/-- Every original that has never been read is still a nonpermanent
operand at the cut. -/
theorem virgin_needed (p : Program) (valid : ValidMatmul4x4 p)
    {pre post : List Inst} (split : p.ops = pre ++ post)
    {a : Nat} (virgin : Virgin p pre a) : Needed p post a := by
  obtain ⟨len, _, _, f, cf, run, col⟩ := unpack_valid p valid
  rw [split] at run
  obtain ⟨m, c, hp, ht⟩ := runOps_append pre post run
  obtain ⟨u, rfl⟩ := input_at_index p len virgin.1
  have hu : u ∈ unreadIdxs p.inputs pre :=
    List.mem_filter.mpr ⟨mem_finList u, decide_eq_true virgin.2⟩
  obtain ⟨unwritten, live, _⟩ := unread_isolation_at_tau p pre post len hp ht col hu
  have pure := original_pure p len hp ⟨virgin.1, unwritten⟩
  exact ⟨live, fun h => pure (permanent_quad p ht col h)⟩

/-- A common cut gives exact permanent and operand occupancy in any filled
band. Untouched originals take operand slots distinct from both the quadratic
operands and the old destination of a nonzero quadratic multiplication. -/
theorem common_cut (p : Program) (valid : ValidMatmul4x4 p)
    {pre tail : List Inst} {i : Inst} {m next : Mem} {c cn : Nat}
    (split : p.ops = pre ++ i :: tail)
    (hpre : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m, c))
    (hstep : stepInst m c i = some (next, cn))
    (mul : isMulInst i = true) (self : instDst i ∈ instSrcs i)
    (newQuad : NonzeroQuad next (instDst i)) :
    let post := i :: tail
    let perm := Permanent p post
    let need := Needed p post
    let quad := fun a => need a ∧ NonzeroQuad m a
    let dst := fun a => a = instDst i
    ∀ lo width,
      bandCount lo width perm + bandCount lo width need ≤ width ∧
      ((∀ a ∈ List.range' lo width, a ∈ liveTau post p.outputs) →
        bandCount lo width perm + bandCount lo width need = width) ∧
      bandCount lo width perm + bandCount lo width quad +
        bandCount lo width (Virgin p pre) + bandCount lo width dst ≤ width ∧
      bandCount lo width perm + bandCount lo width quad +
        bandCount lo width (Original p pre) +
        bandCount lo width (fun a => dst a ∧ ¬ Original p pre a) ≤ width := by
  classical
  obtain ⟨len, _, _, f, cf, run, col⟩ := unpack_valid p valid
  rw [split] at run
  obtain ⟨m', c', hp, ht⟩ := runOps_append pre (i :: tail) run
  rw [hpre] at hp
  cases hp
  have virginOriginal {a : Nat} (h : Virgin p pre a) : Original p pre a := by
    obtain ⟨u, rfl⟩ := input_at_index p len h.1
    have hu : u ∈ unreadIdxs p.inputs pre :=
      List.mem_filter.mpr ⟨mem_finList u, decide_eq_true h.2⟩
    exact ⟨h.1, (unread_isolation_at_tau p pre (i :: tail) len hpre ht col hu).1⟩
  have oldPure : ¬ NonzeroQuad m (instDst i) := by
    have deg := runOps_preserves_validDeg pre hpre
      (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1)
    cases i with
    | copy | add | sub => contradiction
    | mul d s t =>
      obtain ⟨v, w, r, hv, hw, prod, rfl⟩ := stepInst_mul_inv hstep
      have q : qOfPoly r ≠ qZero := by
        simpa only [NonzeroQuad, instDst, memGet_memSet_eq, Option.getD_some] using newQuad
      obtain ⟨qv, qw⟩ := (polyMulChecked_props (deg _ _ hv) (deg _ _ hw) prod).2.2.2 q
      change d ∈ [s, t] at self
      simp only [List.mem_cons, List.not_mem_nil, or_false] at self
      rcases self with rfl | rfl
      · simp [NonzeroQuad, instDst, hv, qv]
      · simp [NonzeroQuad, instDst, hw, qw]
  have dstNotVirgin : ¬ Virgin p pre (instDst i) :=
    fun h => h.2 (mul_dst_not_virgin p valid split mul h.1)
  dsimp only
  intro lo width
  let perm := Permanent p (i :: tail)
  let need := Needed p (i :: tail)
  let quad := fun a => need a ∧ NonzeroQuad m a
  let dst := fun a => a = instDst i
  have pq {a : Nat} (h : perm a) : NonzeroQuad m a := permanent_quad p ht col h
  have oq {a : Nat} (h : Original p pre a) : ¬ NonzeroQuad m a := original_pure p len hpre h
  have opening (a : Nat) : indicator (perm a) + indicator (need a) ≤ 1 := by
    by_cases hp' : perm a
    · have nn : ¬ need a := fun hn => hn.2 hp'
      simp [indicator, hp', nn]
    · by_cases hn : need a <;> simp [indicator, hp', hn]
  change bandCount lo width perm + bandCount lo width need ≤ width ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [bandCount, sumList_add] using band_count_le lo width _ opening
  · intro fill
    unfold bandCount
    rw [← sumList_add]
    have exactLength (xs : List Nat) (hfill : ∀ a ∈ xs, a ∈ liveTau (i :: tail) p.outputs) :
        sumList (fun a => indicator (perm a) + indicator (need a)) xs = xs.length := by
      induction xs with
      | nil => rfl
      | cons a rest ih =>
        rw [sumList_cons, ih (fun b hb => hfill b (List.Mem.tail _ hb)), List.length_cons]
        by_cases hp' : perm a
        · have nn : ¬ need a := fun hn => hn.2 hp'
          simp [indicator, hp', nn, Nat.add_comm]
        · have hn : need a := ⟨hfill a (List.Mem.head _), hp'⟩
          simp [indicator, hp', hn, Nat.add_comm]
    simpa only [List.length_range'] using exactLength _ fill
  · have point (a : Nat) :
        indicator (perm a) + indicator (quad a) +
          indicator (Virgin p pre a) + indicator (dst a) ≤ 1 := by
      by_cases hd : a = instDst i
      · subst a
        have hn : ¬ perm (instDst i) := fun h => oldPure (pq h)
        simp [indicator, dst, quad, oldPure, hn, dstNotVirgin]
      · by_cases hv' : Virgin p pre a
        · have nq := oq (virginOriginal hv')
          have np : ¬ perm a := fun h => nq (pq h)
          simp [indicator, dst, quad, hd, hv', nq, np]
        · by_cases hp' : perm a
          · have nn : ¬ quad a := fun hn => hn.1.2 hp'
            simp [indicator, dst, hd, hv', hp', nn]
          · by_cases hq : quad a <;> simp [indicator, dst, hd, hv', hp', hq]
    simpa only [bandCount, sumList_add] using band_count_le lo width _ point
  · have point (a : Nat) :
        indicator (perm a) + indicator (quad a) +
          indicator (Original p pre a) + indicator (dst a ∧ ¬ Original p pre a) ≤ 1 := by
      by_cases ho : Original p pre a
      · have nq := oq ho
        have np : ¬ perm a := fun h => nq (pq h)
        simp [indicator, quad, ho, nq, np]
      · by_cases hd : a = instDst i
        · subst a
          have hn : ¬ perm (instDst i) := fun h => oldPure (pq h)
          simp [indicator, dst, quad, oldPure, hn, ho]
        · by_cases hp' : perm a
          · have nn : ¬ quad a := fun hn => hn.1.2 hp'
            simp [indicator, dst, hd, ho, hp', nn]
          · by_cases hq : quad a <;> simp [indicator, dst, hd, ho, hp', hq]
    simpa only [bandCount, sumList_add] using band_count_le lo width _ point

/-- The two physical bands partition the first nine cells for every predicate. -/
theorem first_nine (p : Nat → Prop) : bandCount 1 9 p = bandCount 1 4 p + bandCount 5 5 p := by
  unfold bandCount
  rw [← sumList_append]
  change _ = sumList _ (List.range' 1 4 ++ List.range' (1 + 4) 5)
  rw [List.range'_append_1]

/-- The saturated rank-loss boundary witnesses both exact occupancies and both
original-version inequalities at once. The statement covers every sub-band of
the first 25 cells, including [1,4], [5,9] and their union. -/
theorem tight_original_nested_cut (p : Program) (valid : ValidMatmul4x4 p)
    (reads25 : opsReadsAbove 25 p + exitReadsAbove 25 p ≤ 10) :
    ∃ pre i tail m, p.ops = pre ++ i :: tail ∧
      let perm := Permanent p (i :: tail)
      let need := Needed p (i :: tail)
      let quad := fun a => need a ∧ NonzeroQuad m a
      let dst := fun a => a = instDst i
      (∀ lo width, 1 ≤ lo → lo + width ≤ 26 →
        bandCount lo width perm + bandCount lo width need = width ∧
        bandCount lo width perm + bandCount lo width quad +
          bandCount lo width (Virgin p pre) + bandCount lo width dst ≤ width ∧
        bandCount lo width perm + bandCount lo width quad +
          bandCount lo width (Original p pre) +
          bandCount lo width (fun a => dst a ∧ ¬ Original p pre a) ≤ width) ∧
      (∀ t, opsReadsAbove t p + exitReadsAbove t p + t ≤ 36 →
        t < instDst i → instDst i ∉ p.inputs) := by
  obtain ⟨pre, i, tail, m, c, next, cn, _, _, split, hp, hs, _, _, _, _, _, mul, self, _, _,
    fill, _, _, _, quad, reserve⟩ :=
    EvictionCharge.tight_boundary p valid 25 (by decide) (by omega)
  refine ⟨pre, i, tail, m, split, ?_, ?_⟩
  · intro lo width hlo hhi
    have nq : NonzeroQuad next (instDst i) := by
      simpa [EvictionCharge.quadResident, NonzeroQuad] using quad
    obtain ⟨_, exactFill, virgin, original⟩ := common_cut p valid split hp hs mul self nq lo width
    refine ⟨exactFill ?_, virgin, original⟩
    intro a ha
    obtain ⟨j, hj, haddr⟩ := List.mem_range'.mp ha
    exact (mem_dedupNat _).mpr (fill a (by omega) (by omega))
  · intro t limit high input
    have cap := reserve t
    simp only [high, ite_true] at cap
    have src := mul_dst_not_virgin p valid split mul input
    have positive (xs : List Nat) (mem : instDst i ∈ xs) : 0 < countGt t xs := by
      induction xs with
      | nil => cases mem
      | cons a rest ih =>
        rcases List.mem_cons.mp mem with rfl | h
        · simp [countGt, sumList_cons, b2n, high]; omega
        · have ih' := ih h
          exact Nat.lt_of_lt_of_le ih' (Nat.le_add_left _ _)
    have one := positive (allSrcs pre) src
    omega

end Matmul4x4.Proofs.NestedOriginalResidency
