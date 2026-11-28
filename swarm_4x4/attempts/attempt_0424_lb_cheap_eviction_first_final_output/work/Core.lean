import Matmul4x4.Proofs.LoomisWhitney

namespace Matmul4x4.Proofs.TypedFinalCuts

open Classical Matmul4x4.Spec
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.Pigeonhole
open Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.LoomisWhitney

/-- Addresses whose entry values supply operand ports or survive to a requested endpoint. -/
def entering (keep : List Nat) : List Inst → List Nat
  | [] => keep
  | i :: tail => instSrcs i ++ (entering keep tail).filter (· != instDst i)

private def Mixed (qs : List QuadForm) (gs : List LinVec) (q : QuadForm) :=
  ∃ r, InSpan quadXorMod qs r ∧ ImInSpan gs (qAdd q r)

private theorem mixedOfImage {qs : List QuadForm} {gs : List LinVec} {q : QuadForm}
    (h : ImInSpan gs q) : Mixed qs gs q := by
  refine ⟨qZero, inSpan_zero quadXorMod _, ?_⟩
  have hz : qAdd q qZero = q := by funext i j; exact bxor_false (q i j)
  exact hz.symm ▸ h

private theorem mixedOfEntry {qs : List QuadForm} {gs : List LinVec} {q : QuadForm}
    (h : q ∈ qs) : Mixed qs gs q := by
  refine ⟨q, inSpan_mem quadXorMod _ h, ?_⟩
  have hz : qAdd q q = qZero := by funext i j; exact bxor_self (q i j)
  rw [hz]
  intro i
  exact inSpan_zero linXorMod _

private theorem mixedAdd {qs : List QuadForm} {gs : List LinVec} {u v : QuadForm}
    (hu : Mixed qs gs u) (hv : Mixed qs gs v) : Mixed qs gs (qAdd u v) := by
  obtain ⟨r, hr, hur⟩ := hu
  obtain ⟨s, hs, hvs⟩ := hv
  refine ⟨qAdd r s, inSpan_add quadXorMod _ hr hs, ?_⟩
  have he : qAdd (qAdd u v) (qAdd r s) = qAdd (qAdd u r) (qAdd v s) := by
    funext i j
    simp only [qAdd]
    cases u i j <;> cases v i j <;> cases r i j <;> cases s i j <;> rfl
  rw [he]
  exact imInSpan_qAdd hur hvs

private theorem stepSpan {qs : List QuadForm} {gs : List LinVec} {m n : Mem}
    {c d : Nat} {i : Inst} (hs : stepInst m c i = some (n,d))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hsrc : ∀ a v, a ∈ instSrcs i → memGet m a = some v →
      InSpan linXorMod gs (lOfPoly v) ∧ Mixed qs gs (qOfPoly v))
    {v : Poly} (hv : memGet n (instDst i) = some v) :
    InSpan linXorMod gs (lOfPoly v) ∧ Mixed qs gs (qOfPoly v) := by
  cases i with
  | copy dst src =>
    obtain ⟨w, hw, rfl⟩ := stepInst_copy_inv hs
    simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
    subst v
    exact hsrc src w (by simp [instSrcs]) hw
  | add dst a b =>
    obtain ⟨u, w, hu, hw, rfl⟩ := stepInst_add_inv hs
    simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
    subst v
    obtain ⟨hla, hqa⟩ := hsrc a u (by simp [instSrcs]) hu
    obtain ⟨hlb, hqb⟩ := hsrc b w (by simp [instSrcs]) hw
    rw [lOfPoly_polyAdd, qOfPoly_polyAdd]
    exact ⟨inSpan_add linXorMod _ hla hlb, mixedAdd hqa hqb⟩
  | sub dst a b =>
    obtain ⟨u, w, hu, hw, rfl⟩ := stepInst_sub_inv hs
    simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
    subst v
    obtain ⟨hla, hqa⟩ := hsrc a u (by simp [instSrcs]) hu
    obtain ⟨hlb, hqb⟩ := hsrc b w (by simp [instSrcs]) hw
    rw [lOfPoly_polySub, qOfPoly_polySub]
    exact ⟨inSpan_add linXorMod _ hla hlb, mixedAdd hqa hqb⟩
  | mul dst a b =>
    obtain ⟨u, w, prod, hu, hw, hmul, rfl⟩ := stepInst_mul_inv hs
    obtain ⟨_, hlz, hqw, _⟩ := polyMulChecked_props (hd a u hu) (hd b w hw) hmul
    simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
    subst v
    rw [hlz, hqw]
    refine ⟨inSpan_zero linXorMod _, mixedOfImage (fun r => ?_)⟩
    rw [iota_wedge]
    exact inSpan_add linXorMod _
      (inSpan_vScale gs _ (hsrc b w (by simp [instSrcs]) hw).1)
      (inSpan_vScale gs _ (hsrc a u (by simp [instSrcs]) hu).1)

private theorem replay {qs : List QuadForm} {gs : List LinVec} (keep : List Nat)
    (ops : List Inst) {m f : Mem} {c cf : Nat}
    (hr : runOps m c ops = some (f,cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (he : ∀ a v, a ∈ entering keep ops → memGet m a = some v →
      InSpan linXorMod gs (lOfPoly v) ∧ Mixed qs gs (qOfPoly v)) :
    ∀ a v, a ∈ keep → memGet f a = some v → Mixed qs gs (qOfPoly v) := by
  induction ops generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, _⟩ := hr
    exact fun a v ha hv => (he a v ha hv).2
  | cons i tail ih =>
    simp only [runOps] at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some res =>
      obtain ⟨n,d⟩ := res
      rw [hs] at hr
      apply ih hr (stepInst_preserves_validDeg hd hs)
      intro a v ha hv
      by_cases hw : a = instDst i
      · subst a
        exact stepSpan hs hd
          (fun a v ha hv => he a v (List.mem_append_left _ ha) hv) hv
      · rw [stepInst_other_eq hs hw] at hv
        apply he a v _ hv
        rw [entering, List.mem_append, List.mem_filter]
        exact Or.inr ⟨ha, by simp [hw]⟩

private theorem expectedQuad (idx : Fin 16) :
    qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val) = cOutIdx idx := by
  have : idx.val = 4 * (idx.val / 4) + idx.val % 4 := by omega
  conv => lhs; rw [this]
  exact qOfPoly_expected ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩

/-- Only outputs whose last write is in the interval contribute to its demand. -/
noncomputable def targets (p : Program) (ops suffix : List Inst) : List (Fin 16) :=
  (unwrittenOutIdxs p.outputs suffix).filter
    (fun idx => decide (nthDef 0 p.outputs idx.val ∈ ops.map instDst))

/-- One address contributes at most one version, as all obligations refer to the entry memory. -/
noncomputable def entryValues (m : Mem) (ops : List Inst) : List Poly :=
  myFilterMap (memGet m) ((entering [] ops).eraseDups)

noncomputable def entryQuads (m : Mem) (ops : List Inst) : List QuadForm :=
  ((entryValues m ops).map qOfPoly).filter (fun q => decide (q ≠ qZero))

noncomputable def entryLinears (m : Mem) (ops : List Inst) : List LinVec :=
  ((entryValues m ops).map lOfPoly).filter (fun l => decide (l ≠ vZero))


end Matmul4x4.Proofs.TypedFinalCuts
