from pathlib import Path
src = Path("work/TypedFinalCuts.reference").read_text()
src = src.replace("TypedFinalCuts", "SlicedFinalCuts").replace(
    "import Matmul4x4.Proofs.TwoFinalCuts",
    "import Matmul4x4.Proofs.TwoFinalCuts\n\n/- The interval algebra and port injection build on attempt 424. -/")
def replace(start,end,body):
    global src
    a,b = src.index(start),src.index(end)
    src = src[:a]+body+"\n\n"+src[b:]
replace("private theorem replay", "private theorem expectedQuad", """private def isMul : Inst → Bool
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
        · exact hq a v (by simp [needs, retain, ha, hw]) (stepInst_other_eq hs hw ▸ hv)""")
src = src[:src.index("/-- One address")]
a,b = src.index("private theorem stepSpan"),src.index("private def isMul")
src = src[:a]+src[b:]
Path("work/Core.lean").write_text(src+"\nend Matmul4x4.Proofs.SlicedFinalCuts\n")
