import Matmul4x4.Proofs.TwoFinalCuts

/- The interval algebra and port injection build on attempt 424. -/

namespace Matmul4x4.Proofs.SlicedFinalCuts

open Classical Matmul4x4.Spec
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.Pigeonhole
open Matmul4x4.Proofs.TierDecomp Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.LoomisWhitney Matmul4x4.Proofs.FourUse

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

private def isMul : Inst → Bool
  | .mul .. => true
  | _ => false

private def retain (i : Inst) (xs : List Nat) : List Nat :=
  xs.filter (· != instDst i)

/-- The two lists request the linear and quadratic components, respectively. -/
private def needs (linear quadratic : List Nat) : List Inst → List Nat × List Nat
  | [] => (linear, quadratic)
  | i :: tail =>
    let (ls, qs) := needs linear quadratic tail
    ( (if (instDst i ∈ ls ∧ isMul i = false) ∨ (instDst i ∈ qs ∧ isMul i = true)
        then instSrcs i else []) ++ retain i ls,
      (if instDst i ∈ qs ∧ isMul i = false then instSrcs i else []) ++ retain i qs )

private theorem replay {qs : List QuadForm} {gs : List LinVec} (ls rq : List Nat)
    (ops : List Inst) {m f : Mem} {c cf : Nat}
    (hr : runOps m c ops = some (f,cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hl : ∀ a v, a ∈ (needs ls rq ops).1 → memGet m a = some v →
      InSpan linXorMod gs (lOfPoly v))
    (hq : ∀ a v, a ∈ (needs ls rq ops).2 → memGet m a = some v →
      Mixed qs gs (qOfPoly v)) :
    (∀ a v, a ∈ ls → memGet f a = some v → InSpan linXorMod gs (lOfPoly v)) ∧
    (∀ a v, a ∈ rq → memGet f a = some v → Mixed qs gs (qOfPoly v)) := by
  induction ops generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, _⟩ := hr
    exact ⟨hl, hq⟩
  | cons i tail ih =>
    simp only [runOps] at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some res =>
      obtain ⟨n,d⟩ := res
      rw [hs] at hr
      have readL (h : (instDst i ∈ (needs ls rq tail).1 ∧ isMul i = false) ∨
                    (instDst i ∈ (needs ls rq tail).2 ∧ isMul i = true))
          (a v) (ha : a ∈ instSrcs i) (hv : memGet m a = some v) :=
        hl a v (by simp [needs, h, ha]) hv
      have readQ (h : instDst i ∈ (needs ls rq tail).2 ∧ isMul i = false)
          (a v) (ha : a ∈ instSrcs i) (hv : memGet m a = some v) :=
        hq a v (by simp [needs, h, ha]) hv
      apply ih hr (stepInst_preserves_validDeg hd hs)
      · intro a v ha hv
        by_cases hw : a = instDst i
        · subst a
          cases i with
          | copy dst src =>
            obtain ⟨w, hw, rfl⟩ := stepInst_copy_inv hs
            simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
            subst v
            exact readL (Or.inl ⟨ha,rfl⟩) src w (by simp [instSrcs]) hw
          | add dst x y =>
            obtain ⟨u,w,hu,hw,rfl⟩ := stepInst_add_inv hs
            simp only [instDst,memGet_memSet_eq,Option.some.injEq] at hv
            subst v
            rw [lOfPoly_polyAdd]
            exact inSpan_add linXorMod _
              (readL (Or.inl ⟨ha,rfl⟩) x u (by simp [instSrcs]) hu)
              (readL (Or.inl ⟨ha,rfl⟩) y w (by simp [instSrcs]) hw)
          | sub dst x y =>
            obtain ⟨u,w,hu,hw,rfl⟩ := stepInst_sub_inv hs
            simp only [instDst,memGet_memSet_eq,Option.some.injEq] at hv
            subst v
            rw [lOfPoly_polySub]
            exact inSpan_add linXorMod _
              (readL (Or.inl ⟨ha,rfl⟩) x u (by simp [instSrcs]) hu)
              (readL (Or.inl ⟨ha,rfl⟩) y w (by simp [instSrcs]) hw)
          | mul dst x y =>
            obtain ⟨u,w,prod,hu,hw,hmul,rfl⟩ := stepInst_mul_inv hs
            obtain ⟨_,hz,_,_⟩ := polyMulChecked_props (hd x u hu) (hd y w hw) hmul
            simp only [instDst,memGet_memSet_eq,Option.some.injEq] at hv
            subst v
            rw [hz]
            exact inSpan_zero linXorMod _
        · exact hl a v (by simp [needs, retain, ha, hw]) (stepInst_other_eq hs hw ▸ hv)
      · intro a v ha hv
        by_cases hw : a = instDst i
        · subst a
          cases i with
          | copy dst src =>
            obtain ⟨w, hw, rfl⟩ := stepInst_copy_inv hs
            simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
            subst v
            exact readQ ⟨ha,rfl⟩ src w (by simp [instSrcs]) hw
          | add dst x y =>
            obtain ⟨u,w,hu,hw,rfl⟩ := stepInst_add_inv hs
            simp only [instDst,memGet_memSet_eq,Option.some.injEq] at hv
            subst v
            rw [qOfPoly_polyAdd]
            exact mixedAdd (readQ ⟨ha,rfl⟩ x u (by simp [instSrcs]) hu)
              (readQ ⟨ha,rfl⟩ y w (by simp [instSrcs]) hw)
          | sub dst x y =>
            obtain ⟨u,w,hu,hw,rfl⟩ := stepInst_sub_inv hs
            simp only [instDst,memGet_memSet_eq,Option.some.injEq] at hv
            subst v
            rw [qOfPoly_polySub]
            exact mixedAdd (readQ ⟨ha,rfl⟩ x u (by simp [instSrcs]) hu)
              (readQ ⟨ha,rfl⟩ y w (by simp [instSrcs]) hw)
          | mul dst x y =>
            obtain ⟨u,w,prod,hu,hw,hmul,rfl⟩ := stepInst_mul_inv hs
            obtain ⟨_,_,hqw,_⟩ := polyMulChecked_props (hd x u hu) (hd y w hw) hmul
            simp only [instDst,memGet_memSet_eq,Option.some.injEq] at hv
            subst v
            rw [hqw]
            apply mixedOfImage
            intro r
            rw [iota_wedge]
            exact inSpan_add linXorMod _
              (inSpan_vScale gs _ (readL (Or.inr ⟨ha,rfl⟩) y w (by simp [instSrcs]) hw))
              (inSpan_vScale gs _ (readL (Or.inr ⟨ha,rfl⟩) x u (by simp [instSrcs]) hu))
        · exact hq a v (by simp [needs, retain, ha, hw]) (stepInst_other_eq hs hw ▸ hv)

private theorem expectedQuad (idx : Fin 16) :
    qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val) = cOutIdx idx := by
  have : idx.val = 4 * (idx.val / 4) + idx.val % 4 := by omega
  conv => lhs; rw [this]
  exact qOfPoly_expected ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩

/-- Only outputs whose last write is in the interval contribute to its demand. -/
noncomputable def targets (p : Program) (ops suffix : List Inst) : List (Fin 16) :=
  (unwrittenOutIdxs p.outputs suffix).filter
    (fun idx => decide (nthDef 0 p.outputs idx.val ∈ ops.map instDst))

private def distinct : List Nat → List Nat
  | [] => []
  | a :: tail => if a ∈ tail then distinct tail else a :: distinct tail

private theorem mem_distinct {a : Nat} (xs : List Nat) : a ∈ distinct xs ↔ a ∈ xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    by_cases hb : b ∈ xs
    · simp [distinct, hb, ih]
      exact fun he => he.symm ▸ hb
    · simp [distinct, hb, ih]

private theorem distinct_nodup (xs : List Nat) : NoDup (distinct xs) := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    by_cases ha : a ∈ xs
    · simpa [distinct, ha] using ih
    · simp only [distinct, ite_eq_right ha, NoDup, mem_distinct]
      exact ⟨ha, ih⟩


end Matmul4x4.Proofs.SlicedFinalCuts
