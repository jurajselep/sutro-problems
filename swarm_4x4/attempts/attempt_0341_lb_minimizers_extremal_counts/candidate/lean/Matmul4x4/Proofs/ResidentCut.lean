import Matmul4x4.Proofs.LoomisWhitney

namespace Matmul4x4.Proofs.ResidentCut

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Matmul4x4.Proofs.LoomisWhitney Classical
set_option maxHeartbeats 2000000

private theorem qadd_zero (q : QuadForm) : qAdd q qZero = q := by
  funext i j
  exact bxor_false (q i j)

private def Mixed (qs : List QuadForm) (gs : List LinVec) (q : QuadForm) :=
  ∃ r, InSpan quadXorMod qs r ∧ ImInSpan gs (qAdd q r)

private theorem mixed_zero (qs : List QuadForm) (gs : List LinVec) : Mixed qs gs qZero := by
  refine ⟨qZero, inSpan_zero quadXorMod _, ?_⟩
  rw [qadd_zero]
  intro i
  exact inSpan_zero linXorMod _

private theorem mixed_add {qs : List QuadForm} {gs : List LinVec} {u v : QuadForm}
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

private theorem q_of_read {S : Nat} {m : Mem} {ss : List Nat} {a : Nat} {v : Poly}
    (ha : a ∈ ss) (hv : memGet m a = some v)
    (h : readPredCount isQNonZero S m ss = 0) : a ≤ S ∨ qOfPoly v = qZero := by
  induction ss with
  | nil => simp at ha
  | cons s ss ih =>
    simp only [readPredCount, sumList_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · by_cases ha : S < a
      · right
        apply Classical.byContradiction
        intro hn
        simp [hv, ha, show isQNonZero v from hn, b2n] at h
      · exact Or.inl (by omega)
    · exact ih ha (by unfold readPredCount; omega)

private theorem mixed_of_step {qs : List QuadForm} {gs : List LinVec} {m m' : Mem}
    {c c' : Nat} {i : Inst}
    (hr : stepInst m c i = some (m',c'))
    (hread : ∀ a v, a ∈ instSrcs i → memGet m a = some v → Mixed qs gs (qOfPoly v))
    (hn : isMulInst i = false) {v : Poly} (hv : memGet m' (instDst i) = some v) :
    Mixed qs gs (qOfPoly v) := by
  cases i with
  | mul => contradiction
  | copy d s =>
    obtain ⟨w, hw, rfl⟩ := stepInst_copy_inv hr
    simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
    subst v
    exact hread s _ (by simp [instSrcs]) hw
  | add d s t =>
    obtain ⟨u, w, hu, hw, rfl⟩ := stepInst_add_inv hr
    simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
    subst v
    rw [qOfPoly_polyAdd]
    exact mixed_add (hread s _ (by simp [instSrcs]) hu) (hread t _ (by simp [instSrcs]) hw)
  | sub d s t =>
    obtain ⟨u, w, hu, hw, rfl⟩ := stepInst_sub_inv hr
    simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
    subst v
    rw [qOfPoly_polySub]
    exact mixed_add (hread s _ (by simp [instSrcs]) hu) (hread t _ (by simp [instSrcs]) hw)

private def OtherQuads (d : Nat) (m : Mem) : List QuadForm :=
  ([1,2,3,4].filter (· != d)).map (fun a => qOfPoly ((memGet m a).getD []))

private theorem other_len {d : Nat} (h : 1 ≤ d ∧ d ≤ 4) (m : Mem) :
    (OtherQuads d m).length = 3 := by
  have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> rfl

/-- Only an expensive quadratic read writing into the four cheap cells can
    introduce a quadratic direction into their local calculation. -/
private noncomputable def cheapWriteReads (m : Mem) : List Inst → Nat
  | [] => 0
  | i :: tail =>
    (if instDst i ≤ 4 then readPredCount isQNonZero 4 m (instSrcs i) else 0) +
      match stepInst m 0 i with
      | some (m', _) => cheapWriteReads m' tail
      | none => 0

private theorem cheapWriteReads_le (m : Mem) (ops : List Inst) :
    cheapWriteReads m ops ≤ traceCount isQNonZero 4 m ops := by
  induction ops generalizing m with
  | nil => exact Nat.le_refl 0
  | cons i tail ih =>
    simp only [cheapWriteReads, traceCount]
    split
    · split <;> simp_all
    · split <;> simp_all [Nat.le_add_left_of_le]

private theorem cheapWriteReads_append {m mid f : Mem} {c c' cf : Nat}
    (pre tail : List Inst)
    (hpre : runOps m c pre = some (mid, c'))
    (htail : runOps mid c' tail = some (f, cf)) :
    cheapWriteReads m (pre ++ tail) = cheapWriteReads m pre + cheapWriteReads mid tail := by
  induction pre generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hpre
    obtain ⟨rfl, rfl⟩ := hpre
    simp [cheapWriteReads]
  | cons i pre ih =>
    simp only [runOps] at hpre
    cases hs : stepInst m c i with
    | none => simp [hs] at hpre
    | some res =>
      obtain ⟨m', c''⟩ := res
      rw [hs] at hpre
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      simp only [List.cons_append, cheapWriteReads, hs0, ih hpre, Nat.add_assoc]

private theorem cheap_mixed (ops : List Inst) {m f : Mem} {c cf : Nat}
    (hr : runOps m c ops = some (f,cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hcost : cheapWriteReads m ops = 0)
    {qs : List QuadForm} {gs : List LinVec} {dim : Nat} (hmin : 2 ≤ dim)
    (hq : qs.length ≤ 3) (hg : gs.length ≤ dim)
    (hm : ∀ a v, 1 ≤ a → a ≤ 4 → memGet m a = some v → Mixed qs gs (qOfPoly v)) :
    ∃ qs' gs', qs'.length ≤ 3 ∧ gs'.length ≤ dim ∧
      ∀ a v, 1 ≤ a → a ≤ 4 → memGet f a = some v → Mixed qs' gs' (qOfPoly v) := by
  induction ops generalizing m c qs gs with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    exact ⟨qs, gs, hq, hg, hr.1 ▸ hm⟩
  | cons i ops ih =>
    unfold runOps at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some z =>
      obtain ⟨m', c'⟩ := z
      rw [hs] at hr
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      have hd' := stepInst_preserves_validDeg hd hs
      simp only [cheapWriteReads, hs0] at hcost
      have htail : cheapWriteReads m' ops = 0 := by omega
      by_cases hchange : isMulInst i = true ∧ instDst i ≤ 4
      · cases i with
        | copy | add | sub => simp [isMulInst] at hchange
        | mul d s t =>
          obtain ⟨u,v,w,hu,hv,hw,rfl⟩ := stepInst_mul_inv hs
          have hp := (stepInst_srcs_pos hs).1
          have hd1 : 1 ≤ d := hp
          have hd4 : d ≤ 4 := hchange.2
          obtain ⟨_,_,hquad,_⟩ := polyMulChecked_props (hd _ _ hu) (hd _ _ hv) hw
          apply ih hr hd' htail (qs := OtherQuads d m) (gs := [lOfPoly u,lOfPoly v])
            (by rw [other_len ⟨hd1,hd4⟩]; omega) (by simpa using hmin)
          intro a x ha1 ha4 hx
          by_cases he : a = d
          · subst a
            rw [memGet_memSet_eq] at hx
            cases Option.some.inj hx
            refine ⟨qZero, inSpan_zero quadXorMod _, ?_⟩
            rw [qadd_zero, hquad]
            intro j
            rw [iota_wedge]
            exact inSpan_add linXorMod _ (inSpan_vScale _ _ (inSpan_mem linXorMod _ (by simp)))
              (inSpan_vScale _ _ (inSpan_mem linXorMod _ (by simp)))
          · rw [memGet_memSet_ne _ _ he] at hx
            refine ⟨qOfPoly x, inSpan_mem quadXorMod _ ?_, ?_⟩
            · apply List.mem_map.mpr
              refine ⟨a, List.mem_filter.mpr ⟨?_, by simp [he]⟩, by simp [hx]⟩
              have : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
              rcases this with rfl | rfl | rfl | rfl <;> simp
            · have hz : qAdd (qOfPoly x) (qOfPoly x) = qZero := by
                funext u v
                exact bxor_self (qOfPoly x u v)
              rw [hz]
              intro j
              exact inSpan_zero linXorMod _
      · apply ih hr hd' htail hq hg
        intro a v ha1 ha4 hv
        by_cases he : a = instDst i
        · subst a
          have hn : isMulInst i = false := by
            cases hh : isMulInst i
            · rfl
            · exact False.elim (hchange ⟨hh,ha4⟩)
          apply mixed_of_step hs _ hn hv
          have hhead : readPredCount isQNonZero 4 m (instSrcs i) = 0 := by
            rw [ite_eq_left ha4] at hcost
            omega
          intro s w hmem hw
          rcases q_of_read hmem hw hhead with h4 | hz
          · exact hm s w ((stepInst_srcs_pos hs).2 s hmem).1 h4 hw
          · rw [hz]
            exact mixed_zero _ _
        · rw [stepInst_other_eq hs he] at hv
          exact hm a v ha1 ha4 hv

private theorem mixed_mono {qs : List QuadForm} {gs gs' : List LinVec} {q : QuadForm}
    (h : Mixed qs gs q) (hsub : gs ⊆ gs') : Mixed qs gs' q := by
  obtain ⟨r, hr, hspan⟩ := h
  exact ⟨r, hr, imInSpan_mono hsub hspan⟩

private theorem small_read_span (m : Mem) (srcs : List Nat)
    (h : readPredCount isHighQ 4 m srcs = 0) :
    ∃ gs : List LinVec, gs.length ≤ 2 * readPredCount isQNonZero 4 m srcs ∧
      ∀ a v, a ∈ srcs → 4 < a → memGet m a = some v → ImInSpan gs (qOfPoly v) := by
  induction srcs with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons a srcs ih =>
    simp only [readPredCount, sumList_cons] at h
    have ht : readPredCount isHighQ 4 m srcs = 0 := by unfold readPredCount; omega
    obtain ⟨gs, hgs, hspan⟩ := ih ht
    by_cases ha : 4 < a
    · cases hv : memGet m a with
      | none =>
        refine ⟨gs, ?_, ?_⟩
        · simpa [readPredCount, hv] using hgs
        · intro b v hb h4 hw
          rcases List.mem_cons.mp hb with rfl | hb
          · simp [hv] at hw
          · exact hspan b v hb h4 hw
      | some v =>
        by_cases hq : qOfPoly v = qZero
        · refine ⟨gs, ?_, ?_⟩
          · simpa [readPredCount, hv, isQNonZero, hq, b2n] using hgs
          · intro b w hb h4 hw
            rcases List.mem_cons.mp hb with rfl | hb
            · rw [hv] at hw
              obtain rfl := Option.some.inj hw
              rw [hq]
              intro j
              exact inSpan_zero linXorMod _
            · exact hspan b w hb h4 hw
        · have hsmall : ImDimLe (qOfPoly v) 2 := by
            apply Classical.byContradiction
            intro hn
            simp [hv, ha, show isHighQ v from hn, b2n] at h
          obtain ⟨extra, hextra, hnew⟩ := hsmall
          refine ⟨extra ++ gs, ?_, ?_⟩
          · simp only [List.length_append, readPredCount, sumList_cons, hv,
              b2n_decide_pos (show 4 < a ∧ isQNonZero v from ⟨ha,hq⟩)]
            unfold readPredCount at hgs
            omega
          · intro b w hb h4 hw
            rcases List.mem_cons.mp hb with rfl | hb
            · rw [hv] at hw
              obtain rfl := Option.some.inj hw
              exact imInSpan_mono (fun _ h => List.mem_append_left _ h) hnew
            · exact imInSpan_mono (fun _ h => List.mem_append_right _ h) (hspan b w hb h4 hw)
    · refine ⟨gs, ?_, ?_⟩
      · unfold readPredCount at hgs ⊢
        simp only [sumList_cons]
        omega
      · intro b v hb h4 hw
        rcases List.mem_cons.mp hb with rfl | hb
        · exact False.elim (ha h4)
        · exact hspan b v hb h4 hw

private theorem cheap_mixed_low_imports (ops : List Inst) {m f : Mem} {c cf : Nat}
    (hr : runOps m c ops = some (f,cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hhigh : traceCount isHighQ 4 m ops = 0)
    {qs : List QuadForm} {gs : List LinVec} {dim : Nat} (hmin : 2 + 2 * traceCount isQNonZero 4 m ops ≤ dim)
    (hq : qs.length ≤ 3) (hg : gs.length + 2 * traceCount isQNonZero 4 m ops ≤ dim)
    (hm : ∀ a v, 1 ≤ a → a ≤ 4 → memGet m a = some v → Mixed qs gs (qOfPoly v)) :
    ∃ qs' gs', qs'.length ≤ 3 ∧ gs'.length ≤ dim ∧
      ∀ a v, 1 ≤ a → a ≤ 4 → memGet f a = some v → Mixed qs' gs' (qOfPoly v) := by
  induction ops generalizing m c qs gs with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    exact ⟨qs, gs, hq, by simpa [traceCount] using hg, hr.1 ▸ hm⟩
  | cons i ops ih =>
    unfold runOps at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some z =>
      obtain ⟨m', c'⟩ := z
      rw [hs] at hr
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      have hd' := stepInst_preserves_validDeg hd hs
      simp only [traceCount, hs0] at hhigh hg hmin
      have htail : traceCount isHighQ 4 m' ops = 0 := by omega
      have hhead : readPredCount isHighQ 4 m (instSrcs i) = 0 := by omega
      by_cases hchange : isMulInst i = true ∧ instDst i ≤ 4
      · cases i with
        | copy | add | sub => simp [isMulInst] at hchange
        | mul d s t =>
          obtain ⟨u,v,w,hu,hv,hw,rfl⟩ := stepInst_mul_inv hs
          have hp := (stepInst_srcs_pos hs).1
          have hd1 : 1 ≤ d := hp
          have hd4 : d ≤ 4 := hchange.2
          obtain ⟨_,_,hquad,_⟩ := polyMulChecked_props (hd _ _ hu) (hd _ _ hv) hw
          apply ih hr hd' htail (by omega) (qs := OtherQuads d m) (gs := [lOfPoly u,lOfPoly v])
            (by rw [other_len ⟨hd1,hd4⟩]; omega)
            (by simp only [List.length_cons, List.length_nil]; omega)
          intro a x ha1 ha4 hx
          by_cases he : a = d
          · subst a
            rw [memGet_memSet_eq] at hx
            cases Option.some.inj hx
            refine ⟨qZero, inSpan_zero quadXorMod _, ?_⟩
            rw [qadd_zero, hquad]
            intro j
            rw [iota_wedge]
            exact inSpan_add linXorMod _ (inSpan_vScale _ _ (inSpan_mem linXorMod _ (by simp)))
              (inSpan_vScale _ _ (inSpan_mem linXorMod _ (by simp)))
          · rw [memGet_memSet_ne _ _ he] at hx
            refine ⟨qOfPoly x, inSpan_mem quadXorMod _ ?_, ?_⟩
            · apply List.mem_map.mpr
              refine ⟨a, List.mem_filter.mpr ⟨?_, by simp [he]⟩, by simp [hx]⟩
              have : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
              rcases this with rfl | rfl | rfl | rfl <;> simp
            · have hz : qAdd (qOfPoly x) (qOfPoly x) = qZero := by
                funext u v
                exact bxor_self (qOfPoly x u v)
              rw [hz]
              intro j
              exact inSpan_zero linXorMod _
      · obtain ⟨extra, hextra, hspan⟩ := small_read_span m (instSrcs i) hhead
        apply ih hr hd' htail (by omega) (gs := gs ++ extra) hq
          (by rw [List.length_append]; omega)
        intro a v ha1 ha4 hv
        by_cases he : a = instDst i
        · subst a
          have hn : isMulInst i = false := by
            cases hh : isMulInst i
            · rfl
            · exact False.elim (hchange ⟨hh,ha4⟩)
          apply mixed_of_step hs _ hn hv
          intro s w hmem hw
          by_cases h4 : s ≤ 4
          · exact mixed_mono (hm s w ((stepInst_srcs_pos hs).2 s hmem).1 h4 hw)
              (fun _ h => List.mem_append_left _ h)
          · refine ⟨qZero, inSpan_zero quadXorMod _, ?_⟩
            rw [qadd_zero]
            exact imInSpan_mono (fun _ h => List.mem_append_right _ h)
              (hspan s w hmem (by omega) hw)
        · rw [stepInst_other_eq hs he] at hv
          exact mixed_mono (hm a v ha1 ha4 hv) (fun _ h => List.mem_append_left _ h)

private theorem cheap_mixed_at (S : Nat) (ops : List Inst) {m f : Mem} {c cf : Nat}
    (hr : runOps m c ops = some (f,cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hcost : traceCount isQNonZero S m ops = 0)
    {qs : List QuadForm} {gs : List LinVec} {dim : Nat} (hmin : 2 ≤ dim)
    (hq : qs.length ≤ S - 1) (hg : gs.length ≤ dim)
    (hm : ∀ a v, 1 ≤ a → a ≤ S → memGet m a = some v → Mixed qs gs (qOfPoly v)) :
    ∃ qs' gs', qs'.length ≤ S - 1 ∧ gs'.length ≤ dim ∧
      ∀ a v, 1 ≤ a → a ≤ S → memGet f a = some v → Mixed qs' gs' (qOfPoly v) := by
  induction ops generalizing m c qs gs with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    exact ⟨qs, gs, hq, hg, hr.1 ▸ hm⟩
  | cons i ops ih =>
    unfold runOps at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some z =>
      obtain ⟨m', c'⟩ := z
      rw [hs] at hr
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      have hd' := stepInst_preserves_validDeg hd hs
      simp only [traceCount, hs0] at hcost
      have htail : traceCount isQNonZero S m' ops = 0 := by omega
      by_cases hchange : isMulInst i = true ∧ instDst i ≤ S
      · cases i with
        | copy | add | sub => simp [isMulInst] at hchange
        | mul d s t =>
          obtain ⟨u,v,w,hu,hv,hw,rfl⟩ := stepInst_mul_inv hs
          have hp := (stepInst_srcs_pos hs).1
          have hd1 : 1 ≤ d := hp
          have hd4 : d ≤ S := hchange.2
          obtain ⟨_,_,hquad,_⟩ := polyMulChecked_props (hd _ _ hu) (hd _ _ hv) hw
          let slots := (List.range S).map (· + 1)
          have hmem (a : Nat) (ha : 1 ≤ a) (haS : a ≤ S) : a ∈ slots :=
            List.mem_map.mpr ⟨a-1,List.mem_range.mpr (by omega),by omega⟩
          let qs' := (slots.erase d).map (fun a => qOfPoly ((memGet m a).getD []))
          have hlen : qs'.length ≤ S - 1 := by
            simp [qs', slots, List.length_erase_of_mem (hmem d hd1 hd4)]
          apply ih hr hd' htail (qs := qs') (gs := [lOfPoly u,lOfPoly v])
            hlen (by simpa using hmin)
          intro a x ha1 ha4 hx
          by_cases he : a = d
          · subst a
            rw [memGet_memSet_eq] at hx
            cases Option.some.inj hx
            refine ⟨qZero, inSpan_zero quadXorMod _, ?_⟩
            rw [qadd_zero, hquad]
            intro j
            rw [iota_wedge]
            exact inSpan_add linXorMod _ (inSpan_vScale _ _ (inSpan_mem linXorMod _ (by simp)))
              (inSpan_vScale _ _ (inSpan_mem linXorMod _ (by simp)))
          · rw [memGet_memSet_ne _ _ he] at hx
            refine ⟨qOfPoly x, inSpan_mem quadXorMod _ ?_, ?_⟩
            · apply List.mem_map.mpr
              exact ⟨a, (List.mem_erase_of_ne he).mpr (hmem a ha1 ha4), by simp [hx]⟩
            · have hz : qAdd (qOfPoly x) (qOfPoly x) = qZero := by
                funext u v
                exact bxor_self (qOfPoly x u v)
              rw [hz]
              intro j
              exact inSpan_zero linXorMod _
      · apply ih hr hd' htail hq hg
        intro a v ha1 ha4 hv
        by_cases he : a = instDst i
        · subst a
          have hn : isMulInst i = false := by
            cases hh : isMulInst i
            · rfl
            · exact False.elim (hchange ⟨hh,ha4⟩)
          apply mixed_of_step hs _ hn hv
          have hhead : readPredCount isQNonZero S m (instSrcs i) = 0 := by
            omega
          intro s w hmem hw
          rcases q_of_read hmem hw hhead with h4 | hz
          · exact hm s w ((stepInst_srcs_pos hs).2 s hmem).1 h4 hw
          · rw [hz]
            exact mixed_zero _ _
        · rw [stepInst_other_eq hs he] at hv
          exact hm a v ha1 ha4 hv

private theorem expected_quad (idx : Fin 16) :
    qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val) = cOutIdx idx := by
  have : idx.val = 4 * (idx.val / 4) + idx.val % 4 := by omega
  conv => lhs; rw [this]
  exact qOfPoly_expected ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩

private theorem cheap_output_indices_length_at (S : Nat) (hS : S ≤ 16) (p : Program) (hlen : p.outputs.length = 16)
  (he : exitReadsAbove S p = 16 - S) :
  ((finList 16).filter (fun idx => decide (nthDef 0 p.outputs idx.val ≤ S))).length = S := by
  let outs := (finList 16).filter (fun idx => decide (nthDef 0 p.outputs idx.val ≤ S))
  change outs.length = S
  have hsum := filter_partition_length
    (fun idx : Fin 16 => decide (nthDef 0 p.outputs idx.val ≤ S))
    (fun idx : Fin 16 => decide (nthDef 0 p.outputs idx.val > S))
    (finList 16) (by intro idx _; by_cases hh : nthDef 0 p.outputs idx.val ≤ S <;> simp [hh, show (S < nthDef 0 p.outputs idx.val) ↔ ¬ nthDef 0 p.outputs idx.val ≤ S by omega])
  have hf : ((finList 16).filter (fun idx : Fin 16 => decide (nthDef 0 p.outputs idx.val > S))).length = exitReadsAbove S p := by
    have hmap : (finList 16).map (fun idx => nthDef 0 p.outputs idx.val) = p.outputs := by
      have ext : ∀ (xs ys : List Nat), xs.length = ys.length →
          (∀ i < xs.length, nthDef 0 xs i = nthDef 0 ys i) → xs = ys := by
        intro xs
        induction xs with
        | nil => intro ys h _; cases ys <;> simp_all
        | cons x xs ih =>
          intro ys h hget
          cases ys with
          | nil => simp at h
          | cons y ys =>
            have hxy : x = y := hget 0 (by simp)
            have ht := ih ys (by simpa using h) (fun i hi => hget (i+1) (by simpa using Nat.succ_lt_succ hi))
            simp [hxy, ht]
      apply ext
      · simp [length_finList, hlen]
      · intro i hi
        have hi' : i < 16 := by simpa [length_finList] using hi
        exact nthDef_finList_map 0 _ ⟨i,hi'⟩
    calc
      _ = (((finList 16).map (fun idx => nthDef 0 p.outputs idx.val)).filter
            (fun a => decide (a > S))).length := by rw [List.filter_map, List.length_map]; rfl
      _ = exitReadsAbove S p := by rw [hmap]; exact filter_gt_len_eq_countGt S p.outputs
  rw [length_finList, hf, he] at hsum
  dsimp only [outs]
  omega

private theorem cheap_output_indices_length (p : Program) (hlen : p.outputs.length = 16)
    (he : exitReadsAbove 4 p = 12) :
    ((finList 16).filter (fun idx => decide (nthDef 0 p.outputs idx.val ≤ 4))).length = 4 :=
  cheap_output_indices_length_at 4 (by decide) p hlen he

private theorem four_cheap_requires_import (p : Program) {m f : Mem} {c cf : Nat}
    {ops : List Inst}
    (hr : runOps m c ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (he : exitReadsAbove 4 p = 12)
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hzero : cheapWriteReads m ops = 0)
    {qs : List QuadForm} {gs : List LinVec} (hq : qs.length ≤ 3) (hg : gs.length ≤ 7)
    (hm : ∀ a v, 1 ≤ a → a ≤ 4 → memGet m a = some v → Mixed qs gs (qOfPoly v)) :
    False := by
  obtain ⟨hlen,hpos,_⟩ := noDup_outputs_of_valid hc
  let outs := (finList 16).filter (fun idx => decide (nthDef 0 p.outputs idx.val ≤ 4))
  have hlenOut : outs.length = 4 := cheap_output_indices_length p hlen he
  obtain ⟨qs,gs,hq,hg,hm⟩ := cheap_mixed ops hr hd hzero (by decide) hq hg hm
  obtain ⟨_,_,hout⟩ := collectOutputs_props p.outputs hc
  have hspan : ∀ idx ∈ outs, Mixed qs gs (cOutIdx idx) := by
    intro idx hi
    have hidx : idx.val < p.outputs.length := by rw [hlen]; exact idx.isLt
    rw [← expected_quad idx]
    exact hm _ _ (hpos _ (nthDef_mem 0 p.outputs idx.val hidx))
      (of_decide_eq_true (List.mem_filter.mp hi).2) (hout _ hidx)
  have hLW := loomis_whitney_minDim outs qs gs (noDup_filter _ (noDup_finList 16)) hspan
  rw [hlenOut] at hLW
  have hcases : 4 - qs.length = 1 ∨ 4 - qs.length = 2 ∨ 4 - qs.length = 3 ∨ 4 - qs.length = 4 := by omega
  have hD : 8 ≤ minDimLW (4 - qs.length) := by rcases hcases with h | h | h | h <;> rw [h] <;> decide
  omega

/-- Two rank-at-most-two expensive imports cannot supply all four cheap outputs.
After the last cheap multiplication, at most three arbitrary forms remain and
the exceptional support has dimension at most two plus two per import. -/
theorem two_imports_require_high (p : Program) (hv : ValidMatmul4x4 p)
    (he : exitReadsAbove 4 p = 12)
    (hq : traceCount isQNonZero 4 (List.zip p.inputs (symbolicInputs 4)) p.ops ≤ 2) :
    1 ≤ traceCount isHighQ 4 (List.zip p.inputs (symbolicInputs 4)) p.ops := by
  obtain ⟨_,_,_,f,cf,hr,hc⟩ := unpack_valid p hv
  apply Classical.byContradiction
  intro hn
  have hz : traceCount isHighQ 4 (List.zip p.inputs (symbolicInputs 4)) p.ops = 0 := by omega
  obtain ⟨qs,gs,hqs,hgs,hm⟩ := cheap_mixed_low_imports p.ops hr
    (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1) hz
    (qs := []) (gs := []) (dim := 6) (by omega) (by simp)
    (by simp only [List.length_nil]; omega)
    (fun a v _ _ h => by
      rw [(initMem_validDeg_and_qZero p.inputs a v h).2]
      exact mixed_zero _ _)
  exact four_cheap_requires_import p (ops := []) (by rfl) hc he
    (runOps_preserves_validDeg p.ops hr
      (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1))
    (by rfl) hqs (by omega) hm

private theorem other_quads_mixed (m : Mem) (d : Nat) (gs : List LinVec)
    (hspan : ImInSpan gs (qOfPoly ((memGet m d).getD []))) :
    ∀ a v, 1 ≤ a → a ≤ 4 → memGet m a = some v →
      Mixed (OtherQuads d m) gs (qOfPoly v) := by
  intro a v ha1 ha4 hv
  by_cases h : a = d
  · subst a
    refine ⟨qZero, inSpan_zero quadXorMod _, ?_⟩
    simpa only [hv, Option.getD_some, qadd_zero, ImInSpan] using hspan
  · refine ⟨qOfPoly v, inSpan_mem quadXorMod _ ?_, ?_⟩
    · apply List.mem_map.mpr
      refine ⟨a, List.mem_filter.mpr ⟨?_, by simp [h]⟩, by simp [hv]⟩
      have : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp
    · have hself : qAdd (qOfPoly v) (qOfPoly v) = qZero := by
        funext i j
        exact bxor_self _
      rw [hself]
      intro j
      exact inSpan_zero linXorMod _

/-- In the absence of a further import, all four cheap cells must
    already have quadratic image dimension at least eight. -/
private theorem cheap_full_after_import (p : Program) {m f : Mem} {c cf : Nat}
    {ops : List Inst} (hr : runOps m c ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (he : exitReadsAbove 4 p = 12)
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hzero : cheapWriteReads m ops = 0) {d : Nat} (hd1 : 1 ≤ d) (hd4 : d ≤ 4)
    (hsmall : ImDimLe (qOfPoly ((memGet m d).getD [])) 7) : False := by
  obtain ⟨gs, hgs, hspan⟩ := hsmall
  apply four_cheap_requires_import p hr hc he hd hzero (qs := OtherQuads d m)
    (gs := gs) (by simp [other_len ⟨hd1,hd4⟩]) hgs
  exact other_quads_mixed m d gs hspan

/-- A cut with a weak cheap cell must still have a high-rank import ahead
if the remaining slow reads cannot supply its missing image dimension.
In particular, the destination of a cheap multiplication has dimension
at most two, so two slow reads after such a cut cannot both be spills. -/
theorem suffix_requires_high_import (p : Program) {m f : Mem} {c cf : Nat}
    {ops : List Inst} (hr : runOps m c ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (he : exitReadsAbove 4 p = 12)
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    {d k : Nat} (hd1 : 1 ≤ d) (hd4 : d ≤ 4)
    (hsmall : ImDimLe (qOfPoly ((memGet m d).getD [])) k)
    (hbudget : max 2 k + 2 * traceCount isQNonZero 4 m ops ≤ 7) :
    1 ≤ traceCount isHighQ 4 m ops := by
  apply Classical.byContradiction
  intro hn
  have hz : traceCount isHighQ 4 m ops = 0 := by omega
  obtain ⟨gs,hgs,hspan⟩ := hsmall
  have hdim : gs.length + 2 * traceCount isQNonZero 4 m ops ≤ 7 :=
    Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hgs (Nat.le_max_right 2 k)) _) hbudget
  have hbase : 2 + 2 * traceCount isQNonZero 4 m ops ≤ 7 :=
    Nat.le_trans (Nat.add_le_add_right (Nat.le_max_left 2 k) _) hbudget
  obtain ⟨qs,gs',hqs,hgs',hm⟩ := cheap_mixed_low_imports ops hr hd hz hbase
    (by simp [other_len ⟨hd1,hd4⟩]) hdim (other_quads_mixed m d gs hspan)
  exact four_cheap_requires_import p (ops := []) (by rfl) hc he
    (runOps_preserves_validDeg ops hr hd) (by rfl) hqs hgs' hm

/-- With all four cheap cells committed to final outputs, one quadratic
    operand must have arrived from above the cheap tier. -/
theorem exit_or_spill (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    13 ≤ exitReadsAbove 4 p +
      traceCount isQNonZero 4 (List.zip p.inputs (symbolicInputs 4)) p.ops := by
  let m := List.zip p.inputs (symbolicInputs 4)
  obtain ⟨hlen,hpos,hnd⟩ := noDup_outputs_of_valid hc
  have hmin : 12 ≤ exitReadsAbove 4 p := by
    have h := countGt_ge_sub 4 p.outputs hpos hnd
    unfold exitReadsAbove
    omega
  apply Classical.byContradiction
  intro h
  have hzero : traceCount isQNonZero 4 m p.ops = 0 := by dsimp only [m]; omega
  have he : exitReadsAbove 4 p = 12 := by omega
  exact four_cheap_requires_import p hr hc he
    (fun a v hv => (initMem_validDeg_and_qZero p.inputs a v hv).1)
    (Nat.eq_zero_of_le_zero (hzero ▸ cheapWriteReads_le m p.ops))
    (qs := []) (gs := []) (by decide) (by decide)
    (fun a v _ _ hv => by rw [(initMem_validDeg_and_qZero p.inputs a v hv).2]; exact mixed_zero _ _)

private theorem next_permanent_write {outputs : List Nat} (hlen : outputs.length = 16)
    (hnd : NoDup outputs) (k : Nat) (ops suffix : List Inst)
    (hstart : (unwrittenOutIdxs outputs (ops ++ suffix)).length = k)
    (hend : k < (unwrittenOutIdxs outputs suffix).length) :
    ∃ pre i tail, ops = pre ++ i :: tail ∧
      (unwrittenOutIdxs outputs (i :: (tail ++ suffix))).length = k ∧
      (unwrittenOutIdxs outputs (tail ++ suffix)).length = k + 1 := by
  induction ops with
  | nil => simp only [List.nil_append] at hstart; omega
  | cons i tail ih =>
    change (unwrittenOutIdxs outputs (i :: (tail ++ suffix))).length = k at hstart
    have hstep := unwrittenOutIdxs_step_le hlen hnd i (tail ++ suffix)
    have hmono : (unwrittenOutIdxs outputs (i :: (tail ++ suffix))).length ≤
        (unwrittenOutIdxs outputs (tail ++ suffix)).length := by
      apply noDup_sublist_le ⟨0,by decide⟩ (noDup_filter _ (noDup_finList 16))
      intro idx hi
      obtain ⟨hx, hy⟩ := List.mem_filter.mp hi
      have hn : nthDef 0 outputs idx.val ∉ (i :: (tail ++ suffix)).map instDst :=
        of_decide_eq_true hy
      exact List.mem_filter.mpr ⟨hx, decide_eq_true (fun ht => hn (List.mem_cons_of_mem _ ht))⟩
    by_cases hnew : (unwrittenOutIdxs outputs (tail ++ suffix)).length = k + 1
    · exact ⟨[],i,tail,rfl,hstart,hnew⟩
    · obtain ⟨pre,j,rest,he,hk,hs⟩ := ih (by omega)
      exact ⟨i :: pre,j,rest,by rw [he]; rfl,hk,hs⟩

private theorem before_seventh (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    ∃ seg1 i tail, p.ops = seg1 ++ i :: tail ∧
      (unwrittenOutIdxs p.outputs (i :: tail)).length = 6 ∧
      (unwrittenOutIdxs p.outputs tail).length = 7 := by
  obtain ⟨pre, rest, he, h6, _⟩ := exists_output_split p hr hc 6 (by decide)
  obtain ⟨hlen,_,hnd⟩ := noDup_outputs_of_valid hc
  have hend : 6 < (unwrittenOutIdxs p.outputs []).length := by
    have he : unwrittenOutIdxs p.outputs [] = finList 16 := by simp [unwrittenOutIdxs]
    rw [he, length_finList]
    decide
  obtain ⟨mid,i,tail,hs,ha,hb⟩ := next_permanent_write hlen hnd 6 rest []
    (by simpa using h6) hend
  exact ⟨pre ++ mid,i,tail,by rw [he,hs,List.append_assoc],by simpa using ha,by simpa using hb⟩

private theorem mixed_nil {gs : List LinVec} {q : QuadForm} (h : Mixed [] gs q) :
    ImInSpan gs q := by
  obtain ⟨r, ⟨b,hb,rfl⟩, hq⟩ := h
  simpa only [comb, quadXorMod, qadd_zero] using hq

private theorem mix_of_im {gs : List LinVec} {q : QuadForm} (h : ImInSpan gs q) :
    Mixed [] gs q :=
  ⟨qZero, inSpan_zero quadXorMod _, by rwa [qadd_zero]⟩

/-- Output indices already permanent in the cheap cells at the start of a suffix. -/
noncomputable def residentCheapIdxs (S : Nat) (outputs : List Nat) (suffix : List Inst) :
    List (Fin 16) :=
  (unwrittenOutIdxs outputs suffix).filter (fun idx => decide (nthDef 0 outputs idx.val ≤ S))

private theorem minDim_mono {a b : Nat} (hab : a ≤ b) : minDimLW a ≤ minDimLW b := by
  simp only [minDimLW, beq_iff_eq]
  repeat' first | omega | split

private theorem overlap (S : Nat) (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hlen_in : p.inputs.length = 32)
    (hpos_in : ∀ a ∈ p.inputs, a ≥ 1)
    (hnd_in : NoDup p.inputs)
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    let initMem := List.zip p.inputs (symbolicInputs 4)
    ∃ pre i tail mid cost W1 W2 Q2 q_eff,
      p.ops = pre ++ i :: tail ∧
      (unwrittenOutIdxs p.outputs (i :: tail)).length = 6 ∧
      (unwrittenOutIdxs p.outputs tail).length = 7 ∧
      runOps initMem 0 pre = some (mid, cost) ∧
      Q2 = (collectSeg2Hyb S mid [] (i :: tail)).length ∧
      minDimLW 7 ≤ S + W1 ∧
      q_eff ≤ S + Q2 ∧
      minDimLW (10 + (residentCheapIdxs S p.outputs (i :: tail)).length - q_eff) + q_eff ≤
        S + Q2 + W2 ∧
      Q2 ≤ traceCount isQNonZero S mid (i :: tail) ∧
      (∀ idx : Fin 16, S < nthDef 0 p.outputs idx.val →
        nthDef 0 p.outputs idx.val ∉ (i :: tail).map instDst →
        (qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val),
          lOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val)) ∈
          collectSeg2Hyb S mid [] (i :: tail) →
        minDimLW (11 - q_eff) + q_eff ≤ S + Q2 + W2) ∧
      W1 + W2 + 2 * (32 - S) ≤ 3 * traceNonMulQZero S initMem p.ops + traceMulQZero S initMem p.ops := by
  let initMem := List.zip p.inputs (symbolicInputs 4)
  obtain ⟨seg1, i, tail, hops_eq, hlen_unw1, hlen_unwTail⟩ := before_seventh p hrun hcol
  let seg2 := i :: tail
  have hlen_wr2 : (writtenOutIdxs p.outputs seg2).length = 10 := by
    have hp := outIdxs_partition_len p.outputs seg2
    change (unwrittenOutIdxs p.outputs seg2).length = 6 at hlen_unw1
    omega
  have hrun_sp : runOps initMem 0 (seg1 ++ seg2) = some (finalMem, opsCost) := by rw [← hops_eq]; exact hrun
  obtain ⟨mem_mid, cost_mid, hrun1, hrun2⟩ := runOps_append seg1 seg2 hrun_sp
  obtain ⟨hlen_out, _, hnth_out⟩ := collectOutputs_props p.outputs hcol
  rw [expectedMatmulOutputs4_len] at hlen_out
  let inGtS := p.inputs.filter (fun a => decide (a > S))
  let written1 := writtenAfter [] seg1
  let g1 (a : Nat) : Nat :=
    b2n (decide (traceUnwNonMulHits a initMem [] seg1 + traceUnwMulHits a initMem [] seg1 > 0))
  let g2 (a : Nat) : Nat :=
    b2n (decide (traceUnwNonMulHits a mem_mid written1 seg2 + traceUnwMulHits a mem_mid written1 seg2 > 0))
  -- Segment 1 bound:
  obtain ⟨gs1, hgs1_len, hgs1_im⟩ := seg1_dedup_span S p.inputs seg1 hrun1
  have hspan_prefix : ∀ idx ∈ unwrittenOutIdxs p.outputs tail,
      ∃ q_ext, InSpan quadXorMod [] q_ext ∧ ImInSpan gs1 (qAdd (cOutIdx idx) q_ext) := by
    intro idx hidx
    let a := nthDef 0 p.outputs idx.val
    have hnin : a ∉ tail.map instDst := of_decide_eq_true (mem_filter_imp _ hidx).2
    have hv := hnth_out idx.val (by rw [hlen_out]; exact idx.isLt)
    change memGet finalMem a = _ at hv
    refine ⟨qZero, inSpan_zero quadXorMod [], ?_⟩
    rw [qadd_zero, ← expected_quad idx]
    by_cases he : a = instDst i
    · change runOps mem_mid cost_mid (i :: tail) = _ at hrun2
      unfold runOps at hrun2
      cases hs : stepInst mem_mid cost_mid i with
      | none => simp [hs] at hrun2
      | some z =>
        obtain ⟨next, cost⟩ := z
        rw [hs] at hrun2
        rw [runOps_not_dst_eq tail hrun2 hnin, he] at hv
        have hn : isMulInst i = false := by
          cases i with
          | copy | add | sub => rfl
          | mul d s t =>
            obtain ⟨u,v,w,hu,hv',hw,rfl⟩ := stepInst_mul_inv hs
            simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
            have hd := runOps_preserves_validDeg seg1 hrun1
              (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1)
            have hq := (polyMulChecked_props (hd _ _ hu) (hd _ _ hv') hw).2.2.1
            rw [hv, expected_quad idx] at hq
            exact False.elim (cOutIdx_not_imDimLe_7 idx (hq ▸ imDimLe_mono (by decide) (imDimLe_wedge _ _)))
        exact mixed_nil (mixed_of_step hs (fun a v _ hm => mix_of_im (hgs1_im a v hm)) hn hv)
    · have hn : a ∉ seg2.map instDst := by
        change a ∉ instDst i :: tail.map instDst
        simp [he, hnin]
      rw [runOps_not_dst_eq seg2 hrun2 hn] at hv
      exact hgs1_im _ _ hv
  have hlw1 := loomis_whitney_minDim (unwrittenOutIdxs p.outputs tail) [] gs1
    (noDup_filter _ (noDup_finList 16)) hspan_prefix
  simp only [hlen_unwTail, List.length_nil, Nat.sub_zero] at hlw1
  -- Segment 2 bound:
  obtain ⟨q_eff, gs2, qs2, hqeff_le, hqs2_len, hgs2_len, hgs2_im, himport⟩ :=
    seg2_hybrid_span_with_scratch S p.inputs seg1 seg2 hrun1 hrun2
  let cheap (idx : Fin 16) : Prop := nthDef 0 p.outputs idx.val ≤ S
  let written (idx : Fin 16) : Prop := nthDef 0 p.outputs idx.val ∈ seg2.map instDst
  let outs := (finList 16).filter (fun idx => decide (cheap idx) || decide (written idx))
  have hlen : outs.length = 10 + (residentCheapIdxs S p.outputs seg2).length := by
    have hpartition := filter_partition_length
      (fun idx => decide (written idx))
      (fun idx => decide (¬ written idx) && decide (cheap idx)) outs (by
        intro idx hidx
        have hm : decide (cheap idx) || decide (written idx) = true :=
          (List.mem_filter.mp hidx).2
        by_cases hw : written idx
        · simp [hw]
        · simp [hw] at hm
          simp [hw, hm])
    have hw : outs.filter (fun idx => decide (written idx)) = writtenOutIdxs p.outputs seg2 := by
      simp only [outs, List.filter_filter, writtenOutIdxs]
      congr 1
      funext idx
      change (decide (written idx) && (decide (cheap idx) || decide (written idx))) =
        decide (written idx)
      by_cases h : written idx <;> simp [h]
    have hc : outs.filter (fun idx => decide (¬ written idx) && decide (cheap idx)) =
        residentCheapIdxs S p.outputs seg2 := by
      simp only [outs, residentCheapIdxs, unwrittenOutIdxs, List.filter_filter]
      congr 1
      funext idx
      change ((decide (¬ written idx) && decide (cheap idx)) &&
        (decide (cheap idx) || decide (written idx))) =
        (decide (cheap idx) && decide (¬ written idx))
      by_cases h : written idx <;> by_cases hh : cheap idx <;> simp [h, hh]
    rw [hw, hc, hlen_wr2] at hpartition
    omega
  have hout2_im : ∀ idx ∈ outs, Mixed qs2 gs2 (cOutIdx idx) := by
    intro idx hidx
    have hlim : idx.val < p.outputs.length := by rw [hlen_out]; exact idx.isLt
    have hfin := hnth_out idx.val hlim
    rw [← expected_quad idx]
    have hm : decide (cheap idx) || decide (written idx) = true := (List.mem_filter.mp hidx).2
    by_cases hl : cheap idx
    · have hp := (noDup_outputs_of_valid hcol).2.1 _ (nthDef_mem 0 p.outputs idx.val hlim)
      exact hgs2_im _ _ hfin (Or.inl ⟨hp, hl⟩)
    · have hw : written idx := by simpa [hl] using hm
      exact hgs2_im _ _ hfin (Or.inr hw)
  have hlw2 := loomis_whitney_minDim outs qs2 gs2 (noDup_filter _ (noDup_finList 16)) hout2_im
  rw [hlen, hqs2_len] at hlw2
  have hextra (idx : Fin 16) (hcost : S < nthDef 0 p.outputs idx.val)
      (hnw : nthDef 0 p.outputs idx.val ∉ seg2.map instDst)
      (hi : (qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val),
        lOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val)) ∈
        collectSeg2Hyb S mem_mid [] seg2) :
      minDimLW (11 - q_eff) ≤ gs2.length := by
    have hnot : idx ∉ outs := by
      intro h
      have hh := (List.mem_filter.mp h).2
      change decide (cheap idx) || decide (written idx) = true at hh
      have hnc : ¬ cheap idx := by dsimp [cheap]; omega
      have hnwr : ¬ written idx := hnw
      simp [hnc, hnwr] at hh
    have hcount := loomis_whitney_minDim (idx :: outs) qs2 gs2
      (show NoDup (idx :: outs) from ⟨hnot, noDup_filter _ (noDup_finList 16)⟩) (by
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hm
        · rw [← expected_quad]
          exact himport _ _ hi
        · exact hout2_im j hm)
    have hlen' : 11 ≤ (idx :: outs).length := by simp only [List.length_cons, hlen]; omega
    rw [hqs2_len] at hcount
    exact Nat.le_trans (minDim_mono (by omega)) hcount
  -- Couple `W1 + W2` with `3 * N_S + M_S`:
  let W1 := sumList g1 inGtS
  let Q2 := (collectSeg2Hyb S mem_mid [] seg2).length
  let W2 := sumList g2 inGtS + traceWrNonMulQZero S mem_mid written1 seg2 + traceWrMulQZero S mem_mid written1 seg2
  have hQ2_le : Q2 ≤ traceCount isQNonZero S mem_mid seg2 :=
    collectSeg2Hyb_len_le S seg2 mem_mid []
  have hwr_nm_le : traceWrNonMulQZero S mem_mid written1 seg2 ≤ traceWrNonMulQZero S initMem [] (seg1 ++ seg2) := by
    clear hlw1 hlw2 hgs2_len hgs1_len
    suffices ∀ (s1 : List Inst) (m : Mem) (c : Nat) (w : List Nat),
        runOps m c s1 = some (mem_mid, cost_mid) →
        traceWrNonMulQZero S mem_mid (writtenAfter w s1) seg2 ≤ traceWrNonMulQZero S m w (s1 ++ seg2) from
      this seg1 initMem 0 [] hrun1
    intro s1; induction s1 with
    | nil =>
      intro m _ w h1; simp only [runOps, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, _⟩; simp [writtenAfter]
    | cons i r ih =>
      intro m c w h1; unfold runOps at h1
      cases hs : stepInst m c i with
      | none => rw [hs] at h1; cases h1
      | some mc =>
        rcases mc with ⟨m', c'⟩; rw [hs] at h1
        obtain ⟨c0, hs0⟩ := stepInst_zero_of_some hs
        have ihr := ih m' c' (instDst i :: w) h1
        simp only [List.cons_append, traceWrNonMulQZero, writtenAfter, hs0] at ihr ⊢
        omega
  have hwr_m_le : traceWrMulQZero S mem_mid written1 seg2 ≤ traceWrMulQZero S initMem [] (seg1 ++ seg2) := by
    clear hlw1 hlw2 hgs2_len hgs1_len
    suffices ∀ (s1 : List Inst) (m : Mem) (c : Nat) (w : List Nat),
        runOps m c s1 = some (mem_mid, cost_mid) →
        traceWrMulQZero S mem_mid (writtenAfter w s1) seg2 ≤ traceWrMulQZero S m w (s1 ++ seg2) from
      this seg1 initMem 0 [] hrun1
    intro s1; induction s1 with
    | nil =>
      intro m _ w h1; simp only [runOps, Option.some.injEq, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, _⟩; simp [writtenAfter]
    | cons i r ih =>
      intro m c w h1; unfold runOps at h1
      cases hs : stepInst m c i with
      | none => rw [hs] at h1; cases h1
      | some mc =>
        rcases mc with ⟨m', c'⟩; rw [hs] at h1
        obtain ⟨c0, hs0⟩ := stepInst_zero_of_some hs
        have ihr := ih m' c' (instDst i :: w) h1
        simp only [List.cons_append, traceWrMulQZero, writtenAfter, hs0] at ihr ⊢
        omega
  have hndS : NoDup inGtS := noDup_filter _ hnd_in
  have hgtS : ∀ a ∈ inGtS, a > S := fun a ha => of_decide_eq_true (mem_filter_imp _ ha).2
  have hlenS_ge : inGtS.length ≥ 32 - S := by
    have heq := filter_gt_len_eq_countGt S p.inputs
    have hge := countGt_ge_sub S p.inputs hpos_in hnd_in
    dsimp [inGtS]; omega
  have hunw_init : ∀ a ∈ inGtS, a ∉ ([] : List Nat) → ∃ v, memGet initMem a = some v ∧ isQZero v := by
    intro a ha _
    have hain : a ∈ p.inputs := (mem_filter_imp _ ha).1
    have hsym : (symbolicInputs 4).length = 32 := rfl
    obtain ⟨v, hv⟩ := memGet_zip_of_mem_keys (by rw [hlen_in, hsym]) hain
    exact ⟨v, hv, (initMem_validDeg_and_qZero p.inputs a v hv).2⟩
  obtain ⟨hub_nm, hub_m⟩ := wr_add_unw_le_traceQZero S p.ops hndS hgtS initMem [] hunw_init
  have hper_in : ∀ a ∈ inGtS,
      g1 a + g2 a + 2 ≤ 3 * traceUnwNonMulHits a initMem [] p.ops + traceUnwMulHits a initMem [] p.ops := by
    intro a ha
    have hain : a ∈ p.inputs := (mem_filter_imp _ ha).1
    obtain ⟨idx, hidx, rfl⟩ := exists_nthDef_of_mem 0 p.inputs hain
    rw [hlen_in] at hidx
    have h4 := unw_input_4read p hlen_in hrun hcol ⟨idx, hidx⟩
    obtain ⟨hsp_nm, hsp_m⟩ := traceUnwHits_append seg1 seg2 (nthDef 0 p.inputs idx) [] hrun1 hrun2
    rw [← hops_eq] at hsp_nm hsp_m
    let u_nm1 := traceUnwNonMulHits (nthDef 0 p.inputs idx) initMem [] seg1
    let u_m1 := traceUnwMulHits (nthDef 0 p.inputs idx) initMem [] seg1
    let u_nm2 := traceUnwNonMulHits (nthDef 0 p.inputs idx) mem_mid written1 seg2
    let u_m2 := traceUnwMulHits (nthDef 0 p.inputs idx) mem_mid written1 seg2
    have hg1_ub1 : g1 (nthDef 0 p.inputs idx) ≤ 1 := b2n_le_one _
    have hg2_ub1 : g2 (nthDef 0 p.inputs idx) ≤ 1 := b2n_le_one _
    have hg1_ub : g1 (nthDef 0 p.inputs idx) ≤ u_nm1 + u_m1 := by
      dsimp [g1, u_nm1, u_m1]
      by_cases hp : u_nm1 + u_m1 > 0
      · rw [b2n_decide_pos hp]; omega
      · rw [b2n_decide_neg hp]; omega
    have hg2_ub : g2 (nthDef 0 p.inputs idx) ≤ u_nm2 + u_m2 := by
      dsimp [g2, u_nm2, u_m2]
      by_cases hp : u_nm2 + u_m2 > 0
      · rw [b2n_decide_pos hp]; omega
      · rw [b2n_decide_neg hp]; omega
    dsimp only [g1, g2, u_nm1, u_m1, u_nm2, u_m2, initMem, written1] at *
    omega
  have hsum_in := sumList_le _ _ inGtS hper_in
  rw [sumList_add, sumList_add, sumList_const 2 inGtS, sumList_add] at hsum_in
  have h3mul : ∀ xs : List Nat,
      sumList (fun a => 3 * traceUnwNonMulHits a initMem [] p.ops) xs =
      3 * sumList (fun a => traceUnwNonMulHits a initMem [] p.ops) xs := by
    intro xs; induction xs with | nil => rfl | cons _ tl ih => simp only [sumList_cons, ih]; omega
  rw [h3mul] at hsum_in
  rw [← hops_eq] at hwr_nm_le hwr_m_le
  dsimp only [W1, W2, Q2, g1, g2, inGtS, initMem, written1] at *
  refine ⟨seg1, i, tail, mem_mid, cost_mid, W1, W2, Q2, q_eff,
    hops_eq, hlen_unw1, hlen_unwTail, hrun1, rfl, ?_, hqeff_le, ?_, hQ2_le, ?_, ?_⟩
  · dsimp only [W1, g1, inGtS, initMem]; omega
  · change minDimLW (10 + (residentCheapIdxs S p.outputs seg2).length - q_eff) +
        q_eff ≤ S + Q2 + W2
    dsimp only [W2, Q2, g2, inGtS, initMem, written1]
    omega
  · intro idx ha hn hi
    have hd := hextra idx ha hn hi
    dsimp only [W2, Q2, g2, inGtS, initMem, written1]
    omega
  · dsimp only [W1, W2, g1, g2, inGtS, initMem, written1]; omega

private theorem overlap_counts (W1 W2 Q2 e : Nat)
    (h1 : minDimLW 7 ≤ 4 + W1) (he : e ≤ 4 + Q2)
    (h2 : minDimLW (10 - e) + e ≤ 4 + Q2 + W2) (hq : Q2 ≤ 2) :
    96 ≤ W1 + W2 + 56 + Q2 + 2 * (Q2 - 1) := by
  change 24 ≤ 4 + W1 at h1
  have hcases : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 := by omega
  rcases hcases with h | h | h | h | h | h | h <;>
    rw [h] at h2 he <;> simp [minDimLW] at h2 <;> omega

/-- Charge only quadratic reads in the suffix that begins just before the
    seventh permanent output write. -/
theorem overlap_suffix (p : Program) {f : Mem} {cf : Nat}
    (hlen : p.inputs.length = 32) (hpos : ∀ a ∈ p.inputs, a ≥ 1)
    (hnd : NoDup p.inputs)
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (hq : traceCount isQNonZero 4 (List.zip p.inputs (symbolicInputs 4)) p.ops ≤ 2) :
    let m := List.zip p.inputs (symbolicInputs 4)
    ∃ pre i tail mid cost,
      p.ops = pre ++ i :: tail ∧
      (unwrittenOutIdxs p.outputs (i :: tail)).length = 6 ∧
      (unwrittenOutIdxs p.outputs tail).length = 7 ∧
      runOps m 0 pre = some (mid, cost) ∧
      let q := traceCount isQNonZero 4 mid (i :: tail)
      q ≤ traceCount isQNonZero 4 m p.ops ∧
      let r := (residentCheapIdxs 4 p.outputs (i :: tail)).length
      let arrivals := 3 * traceNonMulQZero 4 m p.ops + traceMulQZero 4 m p.ops
      (96 ≤ arrivals + q + 2 * (q - 1)) ∧
      (q = 0 → 1 ≤ r → 98 ≤ arrivals) ∧
      (q = 0 → 2 ≤ r → 99 ≤ arrivals) ∧
      (q = 0 → 3 ≤ r → 100 ≤ arrivals) ∧
      (q = 1 → 2 ≤ r → 98 ≤ arrivals) ∧
      (1 ≤ r → 96 ≤ arrivals + (q - 1)) ∧
      ((collectSeg2Hyb 4 mid [] (i :: tail)).length = 0 → 96 ≤ arrivals) ∧
      (q ≤ 1 → ∀ idx : Fin 16, 4 < nthDef 0 p.outputs idx.val →
        nthDef 0 p.outputs idx.val ∉ (i :: tail).map instDst →
        (qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val),
          lOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val)) ∈
          collectSeg2Hyb 4 mid [] (i :: tail) →
        96 ≤ arrivals) := by
  obtain ⟨pre,i,tail,mid,cost,W1,W2,Q2,e,hops,h6,h7,hpre,rfl,h1,he,h2,hQ,hextra,ht⟩ :=
    overlap 4 p hlen hpos hnd hr hc
  have hr_run : runOps (List.zip p.inputs (symbolicInputs 4)) 0 (pre ++ i :: tail) =
      some (f,cf) := hops ▸ hr
  obtain ⟨m,c,hm,hs⟩ := runOps_append pre (i :: tail) hr_run
  rw [hpre] at hm
  obtain ⟨rfl,rfl⟩ := (Prod.mk.inj (Option.some.inj hm))
  have htotal := traceCount_append isQNonZero 4 pre (i :: tail) hpre hs
  rw [← hops] at htotal
  have hqle : traceCount isQNonZero 4 mid (i :: tail) ≤
      traceCount isQNonZero 4 (List.zip p.inputs (symbolicInputs 4)) p.ops := by omega
  refine ⟨pre,i,tail,mid,cost,hops,h6,h7,hpre,hqle,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have hmono := minDim_mono (show 10 - e ≤ 10 +
        (residentCheapIdxs 4 p.outputs (i :: tail)).length - e by omega)
    have h := overlap_counts W1 W2 _ e h1 he (by omega) (by omega)
    omega
  case refine_7 =>
    intro hn
    have hmono := minDim_mono (show 10 - e ≤ 10 +
        (residentCheapIdxs 4 p.outputs (i :: tail)).length - e by omega)
    have h := overlap_counts W1 W2 _ e h1 he (by omega) (by omega)
    omega
  case refine_6 =>
    intro hr
    change 24 ≤ 4 + W1 at h1
    have hd := minDim_mono (show 11 - e ≤ 10 +
      (residentCheapIdxs 4 p.outputs (i :: tail)).length - e by omega)
    have hcases : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 := by omega
    rcases hcases with h | h | h | h | h | h | h <;>
      rw [h] at hd h2 he <;> (conv at hd => lhs; cbv) <;> omega
  case refine_8 =>
    intro hq idx ha hn hi
    have hd := hextra idx ha hn hi
    have hQsmall : (collectSeg2Hyb 4 mid [] (i :: tail)).length ≤ 1 := by omega
    change 24 ≤ 4 + W1 at h1
    have hcases : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 := by omega
    rcases hcases with h | h | h | h | h | h <;>
      rw [h] at he hd <;> (conv at hd => lhs; cbv) <;> omega
  all_goals
    intro hq hr
    have hQsmall : (collectSeg2Hyb 4 mid [] (i :: tail)).length ≤ 1 := by omega
    change 24 ≤ 4 + W1 at h1
    have hcases : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 := by omega
    have ho := Nat.sub_le_sub_right (Nat.add_le_add_left hr 10) e
    have hdim := minDim_mono ho
    rcases hcases with h | h | h | h | h | h <;>
      rw [h] at he hdim h2 <;> (conv at hdim => lhs; cbv) <;> omega

/-- A suffix with exactly one expensive quadratic read has a unique
    instruction contributing one to the count. Its preceding segment contributes zero. -/
theorem locate_quadratic_read {ops : List Inst} {m f : Mem} {c cf : Nat}
    (hr : runOps m c ops = some (f,cf)) (hq : traceCount isQNonZero 4 m ops = 1) :
    ∃ pre reader tail beforeRead readCost,
      ops = pre ++ reader :: tail ∧
      runOps m c pre = some (beforeRead,readCost) ∧
      traceCount isQNonZero 4 m pre = 0 ∧
      readPredCount isQNonZero 4 beforeRead (instSrcs reader) = 1 := by
  induction ops generalizing m c with
  | nil => simp [traceCount] at hq
  | cons inst rest ih =>
    unfold runOps at hr
    cases hs : stepInst m c inst with
    | none => simp [hs] at hr
    | some state =>
      obtain ⟨mid, nextCost⟩ := state
      rw [hs] at hr
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      simp only [traceCount, hs0] at hq
      by_cases hread : readPredCount isQNonZero 4 m (instSrcs inst) = 1
      · exact ⟨[], inst, rest, m, c, rfl, rfl, rfl, hread⟩
      · obtain ⟨pre, reader, tail, beforeRead, readCost, hops, hpre, hzero, hsite⟩ :=
          ih hr (by omega)
        refine ⟨inst :: pre, reader, tail, beforeRead, readCost, ?_, ?_, ?_, hsite⟩
        · rw [hops]; rfl
        · simpa only [runOps, hs] using hpre
        · simp only [traceCount, hs0, hzero]
          omega

private theorem runOps_join {m n f : Mem} {c d cf : Nat} {pre tail : List Inst}
    (hpre : runOps m c pre = some (n,d))
    (htail : runOps n d tail = some (f,cf)) :
    runOps m c (pre ++ tail) = some (f,cf) := by
  induction pre generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hpre
    obtain ⟨rfl,rfl⟩ := hpre
    exact htail
  | cons i pre ih =>
    simp only [List.cons_append, runOps] at hpre ⊢
    cases hs : stepInst m c i with
    | none => simp [hs] at hpre
    | some next =>
      obtain ⟨n',c'⟩ := next
      rw [hs] at hpre
      exact ih hpre

private theorem unique_read_source {m : Mem} {srcs : List Nat}
    (h : readPredCount isQNonZero 4 m srcs = 1) :
    ∃ a v, a ∈ srcs ∧ 4 < a ∧ memGet m a = some v ∧ isQNonZero v ∧
      ∀ b w, b ∈ srcs → 4 < b → memGet m b = some w → isQNonZero w → w = v := by
  induction srcs with
  | nil => simp [readPredCount, sumList] at h
  | cons a srcs ih =>
    simp only [readPredCount, sumList_cons] at h
    change _ + readPredCount isQNonZero 4 m srcs = 1 at h
    cases ha : memGet m a with
    | none =>
      simp only [ha, Nat.zero_add] at h
      obtain ⟨b,w,hb,hb4,hw,hwq,hu⟩ := ih h
      refine ⟨b,w,List.mem_cons_of_mem _ hb,hb4,hw,hwq,?_⟩
      intro j v hj hj4 hv hvq
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [ha] at hv
        contradiction
      · exact hu j v hj hj4 hv hvq
    | some v =>
      by_cases ht : 4 < a ∧ isQNonZero v
      · simp only [ha, b2n_decide_pos ht] at h
        have hz : readPredCount isQNonZero 4 m srcs = 0 := by omega
        refine ⟨a,v,by simp,ht.1,ha,ht.2,?_⟩
        intro b w hb hb4 hw hwq
        rcases List.mem_cons.mp hb with rfl | hb
        · exact Option.some.inj (hw.symm.trans ha)
        · rcases q_of_read hb hw hz with hb4' | hwz
          · omega
          · contradiction
      · simp only [ha, b2n_decide_neg ht, Nat.zero_add] at h
        obtain ⟨b,w,hb,hb4,hw,hwq,hu⟩ := ih h
        refine ⟨b,w,List.mem_cons_of_mem _ hb,hb4,hw,hwq,?_⟩
        intro j u hj hj4 hget huq
        rcases List.mem_cons.mp hj with rfl | hj
        · have heq := Option.some.inj (ha.symm.trans hget)
          exact False.elim (ht ⟨hj4, heq ▸ huq⟩)
        · exact hu j u hj hj4 hget huq

/-- With four cheap exits, the unique imported quadratic operand must
    write into the cheap tier. After this write every cheap cell has quadratic
    image dimension at least eight. -/
theorem unique_quadratic_reader_fills_cheap (p : Program) {f before : Mem} {cf bc : Nat}
    {pre tail : List Inst} {reader : Inst}
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (he : exitReadsAbove 4 p = 12)
    (hpre : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (before,bc))
    (hrest : runOps before bc (reader :: tail) = some (f,cf))
    (hpre0 : traceCount isQNonZero 4 (List.zip p.inputs (symbolicInputs 4)) pre = 0)
    (hrest1 : traceCount isQNonZero 4 before (reader :: tail) = 1)
    (hread : readPredCount isQNonZero 4 before (instSrcs reader) = 1) :
    ∃ after ac, stepInst before bc reader = some (after,ac) ∧ instDst reader ≤ 4 ∧
      (∀ d, 1 ≤ d → d ≤ 4 → ¬ ImDimLe (qOfPoly ((memGet after d).getD [])) 7) ∧
      ∃ a v, a ∈ instSrcs reader ∧ 4 < a ∧ memGet before a = some v ∧
        ¬ ImDimLe (qOfPoly v) 5 := by
  have hrun := hrest
  simp only [runOps] at hrest
  cases hs : stepInst before bc reader with
  | none => simp [hs] at hrest
  | some state =>
    obtain ⟨after,ac⟩ := state
    rw [hs] at hrest
    obtain ⟨_,hs0⟩ := stepInst_zero_of_some hs
    simp only [traceCount, hs0, hread] at hrest1
    have htail : cheapWriteReads after tail = 0 := by
      have h := cheapWriteReads_le after tail
      omega
    let init := List.zip p.inputs (symbolicInputs 4)
    have hinit : ∀ a v, memGet init a = some v → ValidDeg v :=
      fun a v hv => (initMem_validDeg_and_qZero p.inputs a v hv).1
    have hbefore : cheapWriteReads init pre = 0 := by
      have h := cheapWriteReads_le init pre
      change traceCount isQNonZero 4 init pre = 0 at hpre0
      omega
    have hdst : instDst reader ≤ 4 := by
      apply Classical.byContradiction
      intro hn
      have hzero : cheapWriteReads init (pre ++ reader :: tail) = 0 := by
        rw [cheapWriteReads_append pre (reader :: tail) hpre hrun, hbefore]
        simp [cheapWriteReads, hn, hs0, htail]
      exact four_cheap_requires_import p (runOps_join hpre hrun)
        hc he hinit hzero (qs := []) (gs := []) (by decide) (by decide)
        (fun a v _ _ hv => by
          rw [(initMem_validDeg_and_qZero p.inputs a v hv).2]
          exact mixed_zero _ _)
    have hdBefore := runOps_preserves_validDeg pre hpre hinit
    have hdAfter := stepInst_preserves_validDeg hdBefore hs
    have hfull : ∀ d, 1 ≤ d → d ≤ 4 →
        ¬ ImDimLe (qOfPoly ((memGet after d).getD [])) 7 :=
      fun _ hd1 hd4 hsml => cheap_full_after_import p hrest hc he hdAfter htail hd1 hd4 hsml
    refine ⟨after,ac,rfl,hdst,hfull,?_⟩
    obtain ⟨a,v,ha,ha4,hv,_,huniq⟩ := unique_read_source hread
    refine ⟨a,v,ha,ha4,hv,?_⟩
    intro hsmall
    obtain ⟨vs,hlen,hspan⟩ := hsmall
    have hinitMixed : ∀ a v, 1 ≤ a → a ≤ 4 → memGet init a = some v →
        Mixed [] [] (qOfPoly v) := by
      intro b w _ _ hw
      rw [(initMem_validDeg_and_qZero p.inputs b w hw).2]
      exact mixed_zero _ _
    obtain ⟨qs, gs, hq, hgs, hcheap⟩ := cheap_mixed pre hpre hinit hbefore
      (dim := 2) (Nat.le_refl 2) (by simp) (by simp) hinitMixed
    have liftLeft : ∀ q, Mixed qs gs q → Mixed qs (gs ++ vs) q := by
      intro q ⟨r,hr,hqr⟩
      exact ⟨r,hr,imInSpan_mono (fun _ h => List.mem_append_left _ h) hqr⟩
    have hvMixed : Mixed qs (gs ++ vs) (qOfPoly v) := by
      refine ⟨qZero, inSpan_zero quadXorMod _, ?_⟩
      rw [qadd_zero]
      exact imInSpan_mono (fun _ h => List.mem_append_right _ h) hspan
    have hn : isMulInst reader = false := by
      cases reader with
      | copy | add | sub => rfl
      | mul d s t =>
        obtain ⟨u,w,x,hu,hw,hp,rfl⟩ := stepInst_mul_inv hs
        have hd := (stepInst_srcs_pos hs).1
        apply False.elim (hfull d hd hdst _)
        simp only [memGet_memSet_eq, Option.getD_some]
        rw [(polyMulChecked_props (hdBefore _ _ hu) (hdBefore _ _ hw) hp).2.2.1]
        exact imDimLe_mono (by decide) (imDimLe_wedge _ _)
    apply four_cheap_requires_import p hrest hc he hdAfter htail hq
      (show (gs ++ vs).length ≤ 7 by simp only [List.length_append]; omega)
    intro b w hb1 hb4 hw
    by_cases hb : b = instDst reader
    · subst b
      apply mixed_of_step hs _ hn hw
      intro j u hj hu
      by_cases hj4 : j ≤ 4
      · exact liftLeft _ (hcheap j u ((stepInst_srcs_pos hs).2 j hj).1 hj4 hu)
      · by_cases hqu : isQNonZero u
        · rw [huniq j u hj (by omega) hu hqu]
          exact hvMixed
        · have hqu' : qOfPoly u = qZero := Classical.byContradiction hqu
          rw [hqu']
          exact mixed_zero _ _
    · rw [stepInst_other_eq hs hb] at hw
      exact liftLeft _ (hcheap b w hb1 hb4 hw)

private theorem full_tier_suffix_span (p : Program) {m f : Mem} {c cf : Nat}
    (ops : List Inst) (hr : runOps m c ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (he : exitReadsAbove 4 p = 12)
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hz : traceCount isQNonZero 4 m ops = 0) (qs : List QuadForm)
    (hm : ∀ a v, 1 ≤ a → a ≤ 4 → memGet m a = some v → Mixed qs [] (qOfPoly v)) :
    ∀ a v, memGet f a = some v →
      ((1 ≤ a ∧ a ≤ 4) ∨ a ∈ ops.map instDst) →
      Mixed qs [] (qOfPoly v) ∨ ImDimLe (qOfPoly v) 2 := by
  induction ops generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, _⟩ := hr
    intro a v hv ha
    simp only [List.map_nil, List.not_mem_nil, or_false] at ha
    exact Or.inl (hm a v ha.1 ha.2 hv)
  | cons i tail ih =>
    simp only [runOps] at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some next =>
      obtain ⟨m',c'⟩ := next
      rw [hs] at hr
      obtain ⟨_,hs0⟩ := stepInst_zero_of_some hs
      simp only [traceCount, hs0] at hz
      have hh : readPredCount isQNonZero 4 m (instSrcs i) = 0 := by omega
      have ht : traceCount isQNonZero 4 m' tail = 0 := by omega
      have hdeg := stepInst_preserves_validDeg hd hs
      obtain ⟨hdst,hsrcs⟩ := stepInst_srcs_pos hs
      have hnew : ∀ v, memGet m' (instDst i) = some v →
          Mixed qs [] (qOfPoly v) ∨ ImDimLe (qOfPoly v) 2 := by
        intro v hv
        by_cases hn : isMulInst i = false
        · apply Or.inl
          apply mixed_of_step hs _ hn hv
          intro a w ha hw
          rcases q_of_read ha hw hh with h4 | hzero
          · exact hm a w (hsrcs a ha).1 h4 hw
          · rw [hzero]
            exact mixed_zero _ _
        · apply Or.inr
          cases i with
          | copy | add | sub => exact False.elim (hn rfl)
          | mul d s t =>
            obtain ⟨u,w,x,hu,hw,hx,hmem⟩ := stepInst_mul_inv hs
            rw [hmem] at hv
            simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
            subst v
            rw [(polyMulChecked_props (hd _ _ hu) (hd _ _ hw) hx).2.2.1]
            exact imDimLe_wedge _ _
      have hcheap : ∀ a v, 1 ≤ a → a ≤ 4 → memGet m' a = some v →
          Mixed qs [] (qOfPoly v) := by
        intro a v ha1 ha4 hv
        by_cases ha : a = instDst i
        · subst a
          rcases hnew v hv with hq | hl
          · exact hq
          · exact False.elim (cheap_full_after_import p hr hc he hdeg
              (Nat.eq_zero_of_le_zero (ht ▸ cheapWriteReads_le m' tail)) ha1 ha4
              (by rw [hv]; exact imDimLe_mono (by decide) hl))
        · rw [stepInst_other_eq hs ha] at hv
          exact hm a v ha1 ha4 hv
      intro a v hv ha
      by_cases htail : a ∈ tail.map instDst
      · exact ih hr hdeg ht hcheap a v hv (Or.inr htail)
      · rcases ha with hcheapAddr | hw
        · exact ih hr hdeg ht hcheap a v hv (Or.inl hcheapAddr)
        · have ha : a = instDst i := by
            simpa only [List.map_cons, List.mem_cons, htail, or_false] using hw
          rw [runOps_not_dst_eq tail hr htail, ha] at hv
          exact hnew v hv

/-- After the only expensive quadratic read, every expensive output has
    already received its permanent write. -/
theorem expensive_outputs_resident_after_reader (p : Program)
    {f before : Mem} {cf bc : Nat} {pre tail : List Inst} {reader : Inst}
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (he : exitReadsAbove 4 p = 12)
    (hp : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (before,bc))
    (hr : runOps before bc (reader :: tail) = some (f,cf))
    (hpre : traceCount isQNonZero 4 (List.zip p.inputs (symbolicInputs 4)) pre = 0)
    (hsuffix : traceCount isQNonZero 4 before (reader :: tail) = 1)
    (hread : readPredCount isQNonZero 4 before (instSrcs reader) = 1) :
    ∀ a ∈ p.outputs, 4 < a → a ∉ (reader :: tail).map instDst := by
  obtain ⟨after,ac,hs,hdst,_,_⟩ :=
    unique_quadratic_reader_fills_cheap p hc he hp hr hpre hsuffix hread
  simp only [runOps, hs] at hr
  obtain ⟨_,hs0⟩ := stepInst_zero_of_some hs
  simp only [traceCount, hs0, hread] at hsuffix
  have hz : traceCount isQNonZero 4 after tail = 0 := by omega
  have hvd := stepInst_preserves_validDeg
    (runOps_preserves_validDeg pre hp (fun a v hv => (initMem_validDeg_and_qZero p.inputs a v hv).1)) hs
  let qs := ([1,2,3,4] : List Nat).map (fun a => qOfPoly ((memGet after a).getD []))
  have hin := full_tier_suffix_span p tail hr hc he hvd hz qs (by
    intro a v ha1 ha4 hv
    refine ⟨qOfPoly v, inSpan_mem quadXorMod _ ?_, ?_⟩
    · apply List.mem_map.mpr
      refine ⟨a, ?_, by simp [hv]⟩
      have : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    · have hself : qAdd (qOfPoly v) (qOfPoly v) = qZero := by
        funext j k
        exact bxor_self _
      rw [hself]
      intro j
      exact inSpan_zero linXorMod _)
  obtain ⟨hlen,hpos,_⟩ := noDup_outputs_of_valid hc
  obtain ⟨_,_,hout⟩ := collectOutputs_props p.outputs hc
  intro a ha ha4 hw
  have hw' : a ∈ tail.map instDst := by
    simp only [List.map_cons, List.mem_cons] at hw
    exact hw.resolve_left (by omega)
  obtain ⟨n,hn,hnth⟩ := exists_nthDef_of_mem 0 p.outputs ha
  let idx : Fin 16 := ⟨n, by omega⟩
  let cheap := (finList 16).filter (fun j => decide (nthDef 0 p.outputs j.val ≤ 4))
  let outs := idx :: cheap
  have hidx : idx ∉ cheap := by
    intro hi
    have hsmall := of_decide_eq_true (List.mem_filter.mp hi).2
    change nthDef 0 p.outputs n ≤ 4 at hsmall
    omega
  have hnd : NoDup outs := ⟨hidx, noDup_filter _ (noDup_finList 16)⟩
  have hspan : ∀ j ∈ outs, Mixed qs [] (cOutIdx j) := by
    intro j hj
    have hjlt : j.val < p.outputs.length := by rw [hlen]; exact j.isLt
    have hq := hin _ _ (hout _ hjlt) (by
      rcases List.mem_cons.mp hj with rfl | hm
      · exact Or.inr (by simpa only [idx, hnth] using hw')
      · exact Or.inl ⟨hpos _ (nthDef_mem 0 p.outputs j.val hjlt),
          of_decide_eq_true (List.mem_filter.mp hm).2⟩)
    rw [expected_quad j] at hq
    exact hq.resolve_right (fun h => cOutIdx_not_imDimLe_7 j (imDimLe_mono (by decide) h))
  have hd := loomis_whitney_minDim outs qs [] hnd hspan
  have hsizes : 4 < outs.length := by
    -- The output addresses in the cheap tier are precisely the four non-expensive exits.
    have hlenCheap := cheap_output_indices_length p hlen he
    change 4 < cheap.length + 1
    change cheap.length = 4 at hlenCheap
    omega
  have hqsize : qs.length = 4 := rfl
  have hbound := minDim_mono (show 1 ≤ outs.length - qs.length by omega)
  rw [List.length_nil] at hd
  change 8 ≤ _ at hbound
  omega

private theorem internal_read_no_external_forms {m before f : Mem} {c bc cf : Nat}
    (pre : List Inst) {reader : Inst} {tail : List Inst} (written : List Nat)
    (hp : runOps m c pre = some (before,bc))
    (hr : runOps before bc (reader :: tail) = some (f,cf))
    (hpre : traceCount isQNonZero 4 m pre = 0)
    (hrest : traceCount isQNonZero 4 before (reader :: tail) = 1)
    (hread : readPredCount isQNonZero 4 before (instSrcs reader) = 1)
    (hw : ∀ a v, a ∈ instSrcs reader → 4 < a → memGet before a = some v →
      isQNonZero v → a ∈ written ++ pre.map instDst) :
    (collectSeg2Hyb 4 m written (pre ++ reader :: tail)).length = 0 := by
  induction pre generalizing m c written with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl,rfl⟩ := hp
    simp only [List.map_nil, List.append_nil] at hw
    simp only [runOps] at hr
    cases hs : stepInst m c reader with
    | none => simp [hs] at hr
    | some state =>
      obtain ⟨after,ac⟩ := state
      obtain ⟨_,hs0⟩ := stepInst_zero_of_some hs
      simp only [traceCount, hs0, hread] at hrest
      have htail := collectSeg2Hyb_len_le 4 tail after (instDst reader :: written)
      have hstep : stepHybReads 4 written m (instSrcs reader) = [] := by
        unfold stepHybReads
        generalize instSrcs reader = srcs at hw ⊢
        induction srcs with
        | nil => rfl
        | cons a srcs ih =>
          have hl := ih (fun a v ha => hw a v (List.mem_cons_of_mem _ ha))
          simp only [myFilterMap]
          cases hv : memGet m a with
          | none => exact hl
          | some v =>
            have hn : ¬ (4 < a ∧ a ∉ written ∧ isQNonZero v) :=
              fun h => h.2.1 (hw a v (by simp) h.1 hv h.2.2)
            simpa [hv, hn] using hl
      simp only [List.nil_append, collectSeg2Hyb, hstep, hs0]
      omega
  | cons i pre ih =>
    simp only [runOps] at hp
    cases hs : stepInst m c i with
    | none => simp [hs] at hp
    | some state =>
      obtain ⟨mid,mc⟩ := state
      rw [hs] at hp
      obtain ⟨_,hs0⟩ := stepInst_zero_of_some hs
      have he := collectSeg2Hyb_len_le 4 [i] m written
      simp only [traceCount, hs0, Nat.add_zero, collectSeg2Hyb,
        List.length_append, List.length_nil] at he
      simp only [traceCount, hs0] at hpre
      have hh : (stepHybReads 4 written m (instSrcs i)).length = 0 := by omega
      have ht := ih (instDst i :: written) hp (by omega) (by
        intro a v ha ha4 hv hq
        simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hw a v ha ha4 hv hq)
      simp only [List.cons_append, collectSeg2Hyb, hs0, List.length_append, hh, ht, Nat.add_zero]

private theorem external_source_mem {m before : Mem} {c bc : Nat}
    (pre : List Inst) (reader : Inst) (tail : List Inst) (written : List Nat)
    (hp : runOps m c pre = some (before,bc))
    {a : Nat} {v : Poly} (ha : a ∈ instSrcs reader) (ha4 : 4 < a)
    (hv : memGet before a = some v) (hq : isQNonZero v)
    (hn : a ∉ written ++ pre.map instDst) :
    (qOfPoly v, lOfPoly v) ∈ collectSeg2Hyb 4 m written (pre ++ reader :: tail) := by
  induction pre generalizing m c written with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl,rfl⟩ := hp
    simp only [List.nil_append, collectSeg2Hyb]
    apply List.mem_append_left
    unfold stepHybReads
    exact mem_myFilterMap_of _ ha (by
      rw [hv]
      have hn' : a ∉ written := by simpa using hn
      simp [ha4, hn', hq])
  | cons i pre ih =>
    simp only [runOps] at hp
    cases hs : stepInst m c i with
    | none => simp [hs] at hp
    | some next =>
      obtain ⟨mid,mc⟩ := next
      obtain ⟨_,hs0⟩ := stepInst_zero_of_some hs
      simp only [List.cons_append, collectSeg2Hyb, hs0]
      apply List.mem_append_right
      apply ih (instDst i :: written) (by simpa [hs] using hp)
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hn

/-- The tight one-read arrival budget places the first permanent output above four.
    The unique reader uses a value that survives from the pre-seventh cut,
    and every expensive output is permanent before the reader. -/
theorem first_permanent_before_quadratic_read (p : Program) {f : Mem} {cf : Nat}
    (hlen : p.inputs.length = 32) (hpos : ∀ a ∈ p.inputs, a ≥ 1)
    (hnd : NoDup p.inputs)
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (he4 : exitReadsAbove 4 p = 12)
    (hq : traceCount isQNonZero 4 (List.zip p.inputs (symbolicInputs 4)) p.ops = 1)
    (ha : 3 * traceNonMulQZero 4 (List.zip p.inputs (symbolicInputs 4)) p.ops +
      traceMulQZero 4 (List.zip p.inputs (symbolicInputs 4)) p.ops ≤ 95) :
    let m := List.zip p.inputs (symbolicInputs 4)
    ∃ pre first between seventh tail mid cost,
      p.ops = (pre ++ first :: between) ++ seventh :: tail ∧
      4 < instDst first ∧
      (unwrittenOutIdxs p.outputs (first :: (between ++ seventh :: tail))).length = 0 ∧
      (unwrittenOutIdxs p.outputs (between ++ seventh :: tail)).length = 1 ∧
      (unwrittenOutIdxs p.outputs (seventh :: tail)).length = 6 ∧
      (unwrittenOutIdxs p.outputs tail).length = 7 ∧
      (residentCheapIdxs 4 p.outputs (seventh :: tail)).length = 0 ∧
      runOps m 0 (pre ++ first :: between) = some (mid,cost) ∧
      traceCount isQNonZero 4 m (pre ++ first :: between) = 0 ∧
      traceCount isQNonZero 4 mid (seventh :: tail) = 1 ∧
      ∃ beforeReader reader afterReader readerMem readerCost,
        seventh :: tail = beforeReader ++ reader :: afterReader ∧
        runOps mid cost beforeReader = some (readerMem,readerCost) ∧
        traceCount isQNonZero 4 mid beforeReader = 0 ∧
        readPredCount isQNonZero 4 readerMem (instSrcs reader) = 1 ∧
        (∀ a ∈ p.outputs, 4 < a → a ∉ (reader :: afterReader).map instDst) ∧
        (∃ a v, a ∈ instSrcs reader ∧ 4 < a ∧ memGet readerMem a = some v ∧
          isQNonZero v ∧ a ∉ beforeReader.map instDst ∧ a ∉ p.outputs) ∧
        ∃ after ac, stepInst readerMem readerCost reader = some (after,ac) ∧
          instDst reader ≤ 4 ∧
          (∀ d, 1 ≤ d → d ≤ 4 → ¬ ImDimLe (qOfPoly ((memGet after d).getD [])) 7) ∧
          ∃ a v, a ∈ instSrcs reader ∧ 4 < a ∧ memGet readerMem a = some v ∧
            ¬ ImDimLe (qOfPoly v) 5 := by
  obtain ⟨firstSix,seventh,tail,mid,cost,hops,h6,h7,hpre,hqle,hcut,_,_,_,_,hresident,hexternal,hextra⟩ :=
    overlap_suffix p hlen hpos hnd hr hc (by omega)
  have hread : traceCount isQNonZero 4 mid (seventh :: tail) = 1 := by omega
  have hcheap : (residentCheapIdxs 4 p.outputs (seventh :: tail)).length = 0 := by
    apply Classical.byContradiction
    intro h
    have hh := hresident (by omega)
    omega
  obtain ⟨hout,_,hndout⟩ := noDup_outputs_of_valid hc
  obtain ⟨emptyPrefix,rest,he,hzero,_⟩ := exists_output_split p hr hc 0 (by decide)
  have hstart : (unwrittenOutIdxs p.outputs p.ops).length = 0 := by
    rw [he]
    apply Nat.eq_zero_of_le_zero
    rw [← hzero]
    apply noDup_sublist_le ⟨0,by decide⟩ (noDup_filter _ (noDup_finList 16))
    intro idx hi
    obtain ⟨hx,hy⟩ := List.mem_filter.mp hi
    have hn : nthDef 0 p.outputs idx.val ∉ (emptyPrefix ++ rest).map instDst :=
      of_decide_eq_true hy
    exact List.mem_filter.mpr ⟨hx, decide_eq_true (fun hm => hn (by simp [hm]))⟩
  obtain ⟨pre,first,between,hfirst,h0,h1⟩ :=
    next_permanent_write hout hndout 0 firstSix (seventh :: tail) (hops ▸ hstart) (by omega)
  have hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0
      (firstSix ++ seventh :: tail) = some (f,cf) := hops ▸ hr
  obtain ⟨m',c',hp,hs⟩ := runOps_append firstSix (seventh :: tail) hrun
  rw [hpre] at hp
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hp)
  have htotal := traceCount_append isQNonZero 4 firstSix (seventh :: tail) hpre hs
  rw [← hops, hq, hread] at htotal
  have hfirstExp : 4 < instDst first := by
    cases hx : unwrittenOutIdxs p.outputs (between ++ seventh :: tail) with
    | nil => simp [hx] at h1
    | cons idx rest =>
      have hi : idx ∈ unwrittenOutIdxs p.outputs (between ++ seventh :: tail) := by simp [hx]
      have hnone := List.length_eq_zero_iff.mp h0
      have hnoneCheap := List.length_eq_zero_iff.mp hcheap
      obtain ⟨hidx,hno⟩ := List.mem_filter.mp hi
      have hn : nthDef 0 p.outputs idx.val ∉ (between ++ seventh :: tail).map instDst :=
        of_decide_eq_true hno
      apply Classical.byContradiction
      intro hnExp
      have hdst : nthDef 0 p.outputs idx.val = instDst first := by
        apply Classical.byContradiction
        intro hd
        have him : idx ∈ unwrittenOutIdxs p.outputs (first :: (between ++ seventh :: tail)) := by
          exact List.mem_filter.mpr ⟨hidx, decide_eq_true (by simpa [hd] using hn)⟩
        rw [hnone] at him
        simp at him
      have hn' : nthDef 0 p.outputs idx.val ∉ (seventh :: tail).map instDst := by
        intro hm
        apply hn
        rw [List.map_append]
        exact List.mem_append_right _ hm
      have him : idx ∈ residentCheapIdxs 4 p.outputs (seventh :: tail) :=
        List.mem_filter.mpr
          ⟨List.mem_filter.mpr ⟨hidx,decide_eq_true hn'⟩,
            decide_eq_true (by rw [hdst]; omega)⟩
      rw [hnoneCheap] at him
      simp at him
  refine ⟨pre,first,between,seventh,tail,mid,cost,?_,hfirstExp,h0,h1,h6,h7,hcheap,?_,?_,hread,?_⟩
  · rw [← hfirst, hops]
  · rwa [← hfirst]
  · rw [← hfirst]
    omega

  · obtain ⟨b,reader,t,m,c,hsite,hb,hb0,hcount⟩ := locate_quadratic_read hs hread
    have hrunSuffix : runOps mid cost (b ++ reader :: t) = some (f,cf) := hsite ▸ hs
    obtain ⟨m',c',hb',ht⟩ := runOps_append b (reader :: t) hrunSuffix
    rw [hb] at hb'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    have hreads := traceCount_append isQNonZero 4 b (reader :: t) hb ht
    rw [← hsite,hread,hb0,Nat.zero_add] at hreads
    have hzero := traceCount_append isQNonZero 4 firstSix b hpre hb
    have hpre0 : traceCount isQNonZero 4 (List.zip p.inputs (symbolicInputs 4)) (firstSix ++ b) = 0 := by
      omega
    have hbefore : ∃ a v, a ∈ instSrcs reader ∧ 4 < a ∧ memGet m a = some v ∧
        isQNonZero v ∧ a ∉ b.map instDst := by
      apply Classical.byContradiction
      intro hn
      have hall : ∀ a v, a ∈ instSrcs reader → 4 < a → memGet m a = some v →
          isQNonZero v → a ∈ [] ++ b.map instDst := by
        intro a v hm ha4 hv hq
        simp only [List.nil_append]
        exact Classical.byContradiction (fun hnot => hn ⟨a,v,hm,ha4,hv,hq,hnot⟩)
      have hnil := internal_read_no_external_forms b [] hb ht hb0 hreads.symm hcount hall
      rw [← hsite] at hnil
      have h96 := hexternal hnil
      omega
    have hpermanent := expensive_outputs_resident_after_reader p hc he4
      (runOps_join hpre hb) ht hpre0 hreads.symm hcount
    obtain ⟨a,v,hasrc,ha4,hav,haq,han⟩ := hbefore
    have hanout : a ∉ p.outputs := by
      intro ham
      have hnotDst := hpermanent a ham ha4
      have hnSeg : a ∉ (seventh :: tail).map instDst := by
        rw [hsite, List.map_append]
        exact fun h => (List.mem_append.mp h).elim han hnotDst
      obtain ⟨j,hj,haddr⟩ := exists_nthDef_of_mem 0 p.outputs ham
      let idx : Fin 16 := ⟨j,by omega⟩
      have hvalue := (collectOutputs_props p.outputs hc).2.2 j hj
      rw [haddr, runOps_not_dst_eq (reader :: t) ht hnotDst, hav] at hvalue
      have hv : v = nthDef [] (expectedMatmulOutputs 4) idx.val :=
        Option.some.inj hvalue
      have hmem := external_source_mem b reader t [] hb hasrc ha4 hav haq
        (by simpa using han)
      rw [← hsite, hv] at hmem
      have hh := hextra (by omega) idx (by simpa [idx,haddr] using ha4)
        (by simpa [idx,haddr] using hnSeg) hmem
      omega
    exact ⟨b,reader,t,m,c,hsite,hb,hb0,hcount,hpermanent,
      ⟨a,v,hasrc,ha4,hav,haq,han,hanout⟩,
      unique_quadratic_reader_fills_cheap p hc he4 (runOps_join hpre hb) ht hpre0
        hreads.symm hcount⟩

/-- A single expensive quadratic read can reduce the arrival bound by one.
    At equality that read occurs after six output addresses are permanent. -/
theorem overlap_small (p : Program) {f : Mem} {cf : Nat}
    (hlen : p.inputs.length = 32) (hpos : ∀ a ∈ p.inputs, a ≥ 1)
    (hnd : NoDup p.inputs)
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (hq : traceCount isQNonZero 4 (List.zip p.inputs (symbolicInputs 4)) p.ops ≤ 2) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let q := traceCount isQNonZero 4 m p.ops
    96 ≤ 3 * traceNonMulQZero 4 m p.ops + traceMulQZero 4 m p.ops + q + 2 * (q - 1) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hQ,ht,_,_,_,_,_,_⟩ := overlap_suffix p hlen hpos hnd hr hc hq
  dsimp only at *
  omega

/-- The last product into a full output tier leaves one wedge and at
    most S-1 arbitrary generators. An import is needed to fill the tier. -/
theorem exit_or_spill_at (S : Nat) (hS : 1 ≤ S ∧ S ≤ 16) (p : Program)
    {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    17 - S ≤ exitReadsAbove S p +
      traceCount isQNonZero S (List.zip p.inputs (symbolicInputs 4)) p.ops := by
  obtain ⟨hlen,hpos,hnd⟩ := noDup_outputs_of_valid hc
  have hcap := countGt_ge_sub S p.outputs hpos hnd
  change _ ≤ exitReadsAbove S p at hcap
  apply Classical.byContradiction
  intro hn
  have he : exitReadsAbove S p = 16 - S := by omega
  have hzero : traceCount isQNonZero S (List.zip p.inputs (symbolicInputs 4)) p.ops = 0 := by omega
  let outs := (finList 16).filter (fun idx => decide (nthDef 0 p.outputs idx.val ≤ S))
  have hlenOut : outs.length = S := cheap_output_indices_length_at S hS.2 p hlen he
  obtain ⟨qs,gs,hq,hg,hm⟩ := cheap_mixed_at S p.ops hr
    (fun a v hv => (initMem_validDeg_and_qZero p.inputs a v hv).1) hzero
    (qs := []) (gs := []) (dim := 2) (by decide) (by simp) (by simp)
    (fun a v _ _ hv => by
      rw [(initMem_validDeg_and_qZero p.inputs a v hv).2]
      exact mixed_zero _ _)
  obtain ⟨_,_,hout⟩ := collectOutputs_props p.outputs hc
  have hspan : ∀ idx ∈ outs, Mixed qs gs (cOutIdx idx) := by
    intro idx hi
    have hidx : idx.val < p.outputs.length := by rw [hlen]; exact idx.isLt
    rw [← expected_quad idx]
    exact hm _ _ (hpos _ (nthDef_mem 0 p.outputs idx.val hidx))
      (of_decide_eq_true (List.mem_filter.mp hi).2) (hout _ hidx)
  have hLW := loomis_whitney_minDim outs qs gs (noDup_filter _ (noDup_finList 16)) hspan
  rw [hlenOut] at hLW
  have hd := minDim_mono (show 1 ≤ S - qs.length by omega)
  change 8 ≤ _ at hd
  omega

/-- The imported value occupies a separate address. At any threshold below
    sixteen it consumes one exit slot or contributes a quadratic read. -/
theorem tight_reader_reserves_slot (p : Program) {f : Mem} {cf S : Nat}
    (hS : S ≤ 16)
    (hlen : p.inputs.length = 32) (hpos : ∀ a ∈ p.inputs, a ≥ 1)
    (hnd : NoDup p.inputs)
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (he4 : exitReadsAbove 4 p = 12)
    (hq : traceCount isQNonZero 4 (List.zip p.inputs (symbolicInputs 4)) p.ops = 1)
    (ha : 3 * traceNonMulQZero 4 (List.zip p.inputs (symbolicInputs 4)) p.ops +
      traceMulQZero 4 (List.zip p.inputs (symbolicInputs 4)) p.ops ≤ 95) :
    17 - S ≤ exitReadsAbove S p +
      traceCount isQNonZero S (List.zip p.inputs (symbolicInputs 4)) p.ops := by
  obtain ⟨pre,first,between,seventh,tail,mid,cost,hops,_,_,_,_,_,_,hp,_,_,
      b,reader,t,m,c,hsite,hb,_,_,_,⟨a,v,hasrc,ha4,hav,haq,_,han⟩,_⟩ :=
    first_permanent_before_quadratic_read p hlen hpos hnd hr hc he4 hq ha
  obtain ⟨hout,houtpos,houtnd⟩ := noDup_outputs_of_valid hc
  unfold exitReadsAbove
  by_cases le : a ≤ S
  · have hcap := countGt_ge_sub S (a :: p.outputs) (by
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hm
      · omega
      · exact houtpos d hm) ⟨han,houtnd⟩
    simp only [countGt, sumList_cons, b2n_decide_neg (show ¬ S < a by omega),
      Nat.zero_add, List.length_cons, hout] at hcap
    change 17 - S ≤ countGt S p.outputs at hcap
    omega
  · have hcap := countGt_ge_sub S p.outputs houtpos houtnd
    have hread : 1 ≤ readPredCount isQNonZero S m (instSrcs reader) := by
      generalize instSrcs reader = srcs at hasrc ⊢
      induction srcs with
      | nil => simp at hasrc
      | cons d ds ih =>
        rcases List.mem_cons.mp hasrc with rfl | hm
        · have hex : S < a ∧ isQNonZero v := ⟨by omega, haq⟩
          simp only [readPredCount, sumList_cons, hav, b2n_decide_pos hex]
          omega
        · have hh := ih hm
          simp only [readPredCount, sumList_cons] at hh ⊢
          omega
    rw [hops,hsite] at hr ⊢
    obtain ⟨mid',cost',hp',hs⟩ := runOps_append (pre ++ first :: between) (b ++ reader :: t) hr
    rw [hp] at hp'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hp')
    obtain ⟨m',c',hb',ht⟩ := runOps_append b (reader :: t) hs
    rw [hb] at hb'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    rw [traceCount_append isQNonZero S _ _ hp hs,
      traceCount_append isQNonZero S _ _ hb ht, traceCount]
    omega

end Matmul4x4.Proofs.ResidentCut
