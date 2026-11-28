import Matmul4x4.Proofs.CleanBasis

namespace Matmul4x4.Proofs.OperandHall

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Classical

private def Known (pick : Nat → Prop) (ks : List LinVec) (mem : Mem) :=
  ∀ a v, pick a → memGet mem a = some v → isQZero v → lOfPoly v ≠ vZero → lOfPoly v ∈ ks

private theorem write {pick : Nat → Prop} {ks ks' : List LinVec} {mem : Mem} {d : Nat} {v : Poly}
    (hk : Known pick ks mem) (hsub : ks ⊆ ks')
    (hw : isQZero v → lOfPoly v ≠ vZero → lOfPoly v ∈ ks') : Known pick ks' (memSet mem d v) := by
  intro a w ha hm hz hl
  by_cases he : a = d
  · subst he
    rw [memGet_memSet_eq] at hm
    cases Option.some.inj hm
    exact hw hz hl
  · rw [memGet_memSet_ne _ _ he] at hm
    exact hsub (hk _ _ ha hm hz hl)

private def recordCheap (S d : Nat) (v : Poly) (cheap : List LinVec) :=
  if 0 < d ∧ d ≤ S then lOfPoly v :: cheap else cheap

private theorem recordCheap_subset (S d : Nat) (v : Poly) (cheap : List LinVec) :
    cheap ⊆ recordCheap S d v cheap := by
  intro x hx
  unfold recordCheap
  split
  · exact List.Mem.tail _ hx
  · exact hx

private theorem recordCheap_length (S d : Nat) (v : Poly) (cheap : List LinVec) :
    (recordCheap S d v cheap).length ≤ cheap.length + 1 := by
  unfold recordCheap
  split <;> simp

private theorem write_cheap {S d : Nat} {m : Mem} {v : Poly} {cheap : List LinVec}
    (hk : Known (fun a => 0 < a ∧ a ≤ S) cheap m) :
    Known (fun a => 0 < a ∧ a ≤ S) (recordCheap S d v cheap) (memSet m d v) := by
  intro a w ha hm hz hl
  by_cases he : a = d
  · subst a
    rw [memGet_memSet_eq] at hm
    cases Option.some.inj hm
    simp [recordCheap, ha]
  · rw [memGet_memSet_ne _ _ he] at hm
    exact recordCheap_subset S d v cheap (hk a w ha hm hz hl)

private theorem sub_cons {α} (x : α) (xs : List α) : xs ⊆ x :: xs :=
  fun _ h => List.Mem.tail _ h

private theorem pair_reads (s t : Nat) (hp : s ≥ 1) (hq : t ≥ 1) : countGt 0 [s,t] = 2 := by
  simp [countGt, sumList, show s > 0 by omega, show t > 0 by omega]

private theorem zero_wedge (v : LinVec) : wedge vZero v = qZero ∧ wedge v vZero = qZero := by
  constructor <;> funext a b <;> simp [wedge, qZero, vZero, bxor]

private def outside (S a : Nat) (v : Poly) : List LinVec :=
  if S < a then [lOfPoly v] else []

private theorem operand_mem {S a : Nat} {v : Poly} {ks : List LinVec} {m : Mem}
    (hk : Known (fun a => 0 < a ∧ a ≤ S) ks m) (hpos : 0 < a) (hm : memGet m a = some v)
    (hz : isQZero v) (hl : lOfPoly v ≠ vZero) : lOfPoly v ∈ outside S a v ∨ lOfPoly v ∈ ks := by
  by_cases h : S < a
  · exact Or.inl (by simp [outside, h])
  · exact Or.inr (hk _ _ ⟨hpos, by omega⟩ hm hz hl)

private theorem outside_cost {S s t : Nat} {v w : Poly} {m : Mem}
    (hs : memGet m s = some v) (ht : memGet m t = some w) (hz : isQZero v) (hw : isQZero w) :
    (outside S s v).length + (outside S t w).length = readPredCount isQZero S m [s,t] := by
  by_cases h₁ : S < s <;> by_cases h₂ : S < t <;>
    simp [outside, readPredCount, sumList, hs, ht, hz, hw, h₁, h₂, b2n]


open Matmul4x4.Proofs.CopyCharge

private abbrev Seed := Nat × LinVec

private noncomputable def seed (s : Nat) (v : Poly) : List Seed :=
  if isQZero v then [(s,lOfPoly v)] else []

private noncomputable def localSeeds (m m' : Mem) (i : Inst) : List Seed :=
  if isAddSub i then
    match memGet m' (instDst i) with
    | some z => if isQZero z then [] else
        (instSrcs i).flatMap (fun s => (memGet m s).toList.flatMap (seed s))
    | none => []
  else []

noncomputable def mixedSeeds : Mem → List Inst → List Seed
  | _, [] => []
  | m, i :: rest =>
    match stepInst m 0 i with
    | some (m', _) => localSeeds m m' i ++ mixedSeeds m' rest
    | none => []

private def bonus : List LinVec → List LinVec
  | [u,v] => [vAdd u v]
  | _ => []

private noncomputable def available (gs cheap : List LinVec) : List LinVec :=
  gs.filter (fun u => decide (u ∈ cheap))

private def SpanKnown (small : Bool) (gs cheap : List LinVec) (m : Mem) : Prop :=
  small = true → ∀ a v, memGet m a = some v → ¬ isQZero v →
    InSpan linXorMod (available gs cheap) (lOfPoly v)

private theorem available_mono {gs xs ys : List LinVec} (h : xs ⊆ ys) :
    available gs xs ⊆ available gs ys := by
  intro x hx
  simp only [available, List.mem_filter, decide_eq_true_eq] at hx ⊢
  exact ⟨hx.1, h hx.2⟩

private theorem span_write {small : Bool} {gs cheap next : List LinVec} {m : Mem} {d : Nat} {z : Poly}
    (hk : SpanKnown small gs cheap m) (hs : cheap ⊆ next)
    (hz : small = true → ¬ isQZero z → InSpan linXorMod (available gs next) (lOfPoly z)) :
    SpanKnown small gs next (memSet m d z) := by
  intro h a v hm hq
  by_cases ha : a = d
  · subst a
    rw [memGet_memSet_eq] at hm
    cases Option.some.inj hm
    exact hz h hq
  · rw [memGet_memSet_ne _ _ ha] at hm
    exact inSpan_mono linXorMod _ (fun _ h => inSpan_mem linXorMod _ (available_mono hs h)) (hk h a v hm hq)

private theorem span_in_small (gs cheap : List LinVec) (hlen : gs.length ≤ 2)
    (hb : bonus gs ⊆ cheap) {x : LinVec}
    (hx : InSpan linXorMod (available gs cheap) x) (hne : x ≠ vZero) : x ∈ cheap := by
  rcases gs with _ | ⟨u, _ | ⟨v, _ | ⟨w,rest⟩⟩⟩
  · obtain ⟨mask,_,hm⟩ := hx
    exact False.elim (hne hm.symm)
  · by_cases hu : u ∈ cheap
    · obtain ⟨mask,hm,hx⟩ := hx
      simp [available, hu, pow2] at hm hx
      have he : mask = 0 ∨ mask = 1 := by omega
      rcases he with rfl | rfl
      · exact False.elim (hne hx.symm)
      · have ex : comb linXorMod [u] 1 = u := linXorMod.add_zero u
        rw [ex] at hx
        exact hx ▸ hu
    · obtain ⟨mask,_,hm⟩ := hx
      have h : vZero = x := by simpa [available, hu, comb, linXorMod] using hm
      exact False.elim (hne h.symm)
  · have hu0 : x ∈ cheap ∨ x = vZero := by
      by_cases hu : u ∈ cheap <;> by_cases hv : v ∈ cheap
      all_goals
        obtain ⟨mask,hm,hx⟩ := hx
        simp [available, hu, hv, pow2] at hm hx
        have he : mask = 0 ∨ mask = 1 ∨ mask = 2 ∨ mask = 3 := by omega
        rcases he with rfl | rfl | rfl | rfl
        all_goals
          simp [comb, linXorMod, (show ∀ u, vAdd u vZero = u from linXorMod.add_zero)] at hx
          first | omega | exact Or.inr hx.symm | exact Or.inl (hx ▸ hu) |
            exact Or.inl (hx ▸ hv) |
            exact Or.inl (hx ▸ (show vAdd u v ∈ cheap from hb (by simp [bonus])))
    exact hu0.resolve_right hne
  · simp at hlen

private theorem arithArrival
    {S d s t : Nat} {m : Mem} {u v z : Poly} {small : Bool} {gs cheap : List LinVec}
    (hS : 1 ≤ S) (hp : 0 < s) (ht : 0 < t)
    (hu : memGet m s = some u) (hv : memGet m t = some v)
    (hq : qOfPoly z = qAdd (qOfPoly u) (qOfPoly v))
    (hl : lOfPoly z = vAdd (lOfPoly u) (lOfPoly v))
    (hc : Known (fun a => 0 < a ∧ a ≤ S) cheap m) (hm : SpanKnown small gs cheap m)
    (hg : gs.length ≤ 2) (hb : bonus gs ⊆ cheap)
    (seedOk : small = true → ¬ isQZero z → ∀ e ∈ seed s u ++ seed t v, e.1 ≤ 1 ∧ e.2 ∈ gs) :
    ∃ next : List LinVec, cheap ⊆ next ∧
      Known (fun a => 0 < a ∧ a ≤ S) next (memSet m d z) ∧ SpanKnown small gs next (memSet m d z) ∧
      2 * next.length + readPredCount isQZero 0 m [s,t] +
        (if isQZero z then 0 else (seed s u ++ seed t v).length) ≤
      2 * (cheap.length + readPredCount isQZero 0 m [s,t] +
        (if small = false ∧ isQZero z then readPredCount isQNonZero 1 m [s,t] else 0)) ∧
      next.length + (if isQZero z then 0 else
        ((seed s u ++ seed t v).filter (fun e => decide (1 < e.1))).length) ≤
      cheap.length + readPredCount isQZero 1 m [s,t] +
        (if small = false ∧ isQZero z then readPredCount isQNonZero 1 m [s,t] else 0) := by
  have hseed0 : (seed s u ++ seed t v).length = readPredCount isQZero 0 m [s,t] := by
    by_cases a : isQZero u <;> by_cases b : isQZero v <;>
      simp [seed, readPredCount, sumList, hu, hv, hp, ht, a, b, b2n]
  have hseed1 : ((seed s u ++ seed t v).filter (fun e => decide (1 < e.1))).length =
      readPredCount isQZero 1 m [s,t] := by
    by_cases a : isQZero u <;> by_cases b : isQZero v <;> by_cases c : 1 < s <;> by_cases e : 1 < t <;>
      simp [seed, readPredCount, sumList, hu, hv, a, b, c, e, b2n]
  by_cases hz : isQZero z
  · have hmix : isQZero u ↔ isQZero v := by
      have he : qAdd (qOfPoly u) (qOfPoly v) = qZero := hq.symm.trans hz
      constructor
      · intro h
        simpa [isQZero, show qOfPoly u = qZero from h, show ∀ x, qAdd qZero x = x from quadXorMod.zero_add] using he
      · intro h
        simpa [isQZero, show qOfPoly v = qZero from h, show ∀ x, qAdd x qZero = x from quadXorMod.add_zero] using he
    by_cases hlz : lOfPoly z = vZero
    · refine ⟨cheap, (fun _ h => h), write hc (fun _ h => h) (fun _ h => False.elim (h hlz)),
        span_write hm (fun _ h => h) (fun _ h => False.elim (h hz)), ?_, ?_⟩ <;> simp [hz] <;> omega
    · have hne : s ≠ t := by
        intro he
        subst t
        rw [hu] at hv
        cases Option.some.inj hv
        exact hlz (hl.trans (linXorMod.add_self _))
      have ha : 1 < s ∨ 1 < t := by omega
      by_cases hqu : isQZero u
      · have hqv := hmix.mp hqu
        have h0 : readPredCount isQZero 0 m [s,t] = 2 := by
          simp [readPredCount, sumList, hu, hv, hp, ht, hqu, hqv, b2n]
        have h1 : 1 ≤ readPredCount isQZero 1 m [s,t] := by
          rcases ha with hh | hh <;>
            simp [readPredCount, sumList, hu,hv,hqu,hqv,b2n,hh] <;> omega
        have hlen := recordCheap_length S d z cheap
        refine ⟨recordCheap S d z cheap,recordCheap_subset S d z cheap,write_cheap hc,
          span_write hm (recordCheap_subset S d z cheap) (fun _ h => False.elim (h hz)), ?_, ?_⟩ <;>
          simp only [hz, ite_true, Nat.add_zero, ite_false] <;> omega
      · have hqv : ¬ isQZero v := fun h => hqu (hmix.mpr h)
        cases small
        · have h1 : 1 ≤ readPredCount isQNonZero 1 m [s,t] := by
            rcases ha with hh | hh <;>
              simp [readPredCount, sumList, hu,hv,isQNonZero,show qOfPoly u ≠ qZero from hqu,show qOfPoly v ≠ qZero from hqv,b2n,hh] <;> omega
          have hlen := recordCheap_length S d z cheap
          refine ⟨recordCheap S d z cheap, recordCheap_subset S d z cheap, write_cheap hc,
            span_write hm (recordCheap_subset S d z cheap) (fun _ h => False.elim (h hz)), ?_, ?_⟩ <;>
            simp [hz] <;> omega
        · have hspan : InSpan linXorMod (available gs cheap) (lOfPoly z) := by
            rw [hl]
            exact inSpan_add linXorMod _ (hm rfl _ _ hu hqu) (hm rfl _ _ hv hqv)
          have hmem := span_in_small gs cheap hg hb hspan hlz
          refine ⟨cheap, (fun _ h => h), write hc (fun _ h => h) (fun _ _ => hmem),
            span_write hm (fun _ h => h) (fun _ h => False.elim (h hz)), ?_, ?_⟩ <;> simp [hz] <;> omega
  · refine ⟨cheap, (fun _ h => h), write hc (fun _ h => h) (fun h _ => False.elim (hz h)), ?_, ?_, ?_⟩
    · apply span_write hm (fun _ h => h)
      intro hs _
      rw [hl]
      have src : ∀ a w, 0 < a → memGet m a = some w → seed a w ⊆ seed s u ++ seed t v →
          InSpan linXorMod (available gs cheap) (lOfPoly w) := by
        intro a w ha hw hsub
        by_cases h : isQZero w
        · obtain ⟨ha',hg'⟩ := seedOk hs hz (a,lOfPoly w) (hsub (by simp [seed,h]))
          by_cases hn : lOfPoly w = vZero
          · rw [hn]; exact inSpan_zero linXorMod _
          · exact inSpan_mem linXorMod _ (by
              simp only [available, List.mem_filter, decide_eq_true_eq]
              exact ⟨hg', hc _ _ ⟨ha, Nat.le_trans ha' hS⟩ hw h hn⟩)
        · exact hm hs a w hw h
      exact inSpan_add linXorMod _
        (src s u hp hu (fun _ h => List.mem_append_left _ h))
        (src t v ht hv (fun _ h => List.mem_append_right _ h))
    · simp [hz, hseed0]; omega
    · simp only [if_neg hz, and_false, Nat.add_zero, hseed1]; omega

set_option maxHeartbeats 4000000 in
private theorem scan (S : Nat) (hS : 1 ≤ S) (small : Bool) (gs : List LinVec)
    (hg : gs.length ≤ 2) (ops : List Inst) :
    ∀ {m f : Mem} {c cf : Nat} (out : List Nat) (cheap : List LinVec),
      runOps m c ops = some (f,cf) →
      (∀ a v, memGet m a = some v → ValidDeg v) →
      Known (fun a => 0 < a ∧ a ≤ S) cheap m → SpanKnown small gs cheap m →
      bonus gs ⊆ cheap →
      (small = true → ∀ e ∈ mixedSeeds m ops, e.1 ≤ 1 ∧ e.2 ∈ gs) →
      ∃ cc : List LinVec, cheap ⊆ cc ∧
        (∀ w ∈ collectEssMulWedgesExact m ops out, w.1 ∈ cc ∧ w.2 ∈ cc) ∧
        2 * cc.length + traceAddSubQZero m ops + (mixedSeeds m ops).length ≤
          2 * (cheap.length + traceMulQZero S m ops + traceNonMulQZero 0 m ops +
            (if small = false then cancellationReads m ops else 0)) ∧
        cc.length + ((mixedSeeds m ops).filter (fun e => decide (1 < e.1))).length ≤
          cheap.length + traceMulQZero S m ops + traceNonMulQZero 1 m ops +
            (if small = false then cancellationReads m ops else 0) := by
  induction ops with
  | nil =>
    intro m f c cf out cheap _ _ _ _ _ _
    exact ⟨cheap, fun _ h => h, by simp [collectEssMulWedgesExact],
      by simp [traceMulQZero, traceNonMulQZero, cancellationReads, traceAddSubQZero, mixedSeeds],
      by simp [traceMulQZero, traceNonMulQZero, cancellationReads, mixedSeeds]⟩
  | cons inst rest ih =>
    intro m f c cf out cheap hr hvd hc hm hb he
    unfold runOps at hr
    cases hs : stepInst m c inst with
    | none => rw [hs] at hr; cases hr
    | some mc =>
      rcases mc with ⟨m', c'⟩
      rw [hs] at hr
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      have hvd' := stepInst_preserves_validDeg hvd hs
      have hsrc := (stepInst_srcs_pos hs).2
      have he' : small = true → ∀ e ∈ mixedSeeds m' rest, e.1 ≤ 1 ∧ e.2 ∈ gs := by
        intro h e hx
        exact he h e (by simp [mixedSeeds, hs0, hx])
      cases inst with
      | copy d s =>
        have hp : 0 < s := (hsrc s (by simp [instSrcs])).1
        obtain ⟨v, hv, rfl⟩ := stepInst_copy_inv hs
        simp only [collectEssMulWedgesExact, traceMulQZero, traceNonMulQZero, cancellationReads,
          traceAddSubQZero, mixedSeeds, localSeeds, isAddSub, isMulInst, hs0, Bool.false_eq_true,
          ite_false, Nat.zero_add, List.nil_append]
        by_cases hz : S < s ∧ isQZero v ∧ lOfPoly v ≠ vZero
        · have hsub := recordCheap_subset S d v cheap
          obtain ⟨cc, hcsub, hmem, h0, h1⟩ := ih out _ hr hvd' (write_cheap hc)
            (span_write hm hsub (fun a h =>
              inSpan_mono linXorMod _ (fun _ e => inSpan_mem linXorMod _ (available_mono hsub e)) (hm a _ _ hv h)))
            (hb.trans hsub) he'
          have hlen := recordCheap_length S d v cheap
          have hx0 : readPredCount isQZero 0 m (instSrcs (.copy d s)) = 1 := by
            simp [instSrcs, readPredCount, sumList, hv, hp, hz.2.1, b2n]
          have hx1 : readPredCount isQZero 1 m (instSrcs (.copy d s)) = 1 := by
            simp [instSrcs, readPredCount, sumList, hv, show 1 < s by omega, hz.2.1, b2n]
          refine ⟨cc,hsub.trans hcsub,hmem,?_,?_⟩ <;> split at * <;> omega
        · have hc' := write hc (fun _ h => h) (d := d) (v := v) (by
            intro hq hl
            exact hc s v ⟨hp, by apply Classical.byContradiction; intro h; exact hz ⟨by omega,hq,hl⟩⟩ hv hq hl)
          obtain ⟨cc,hcsub,hmem,h0,h1⟩ := ih out _ hr hvd' hc'
            (span_write hm (fun _ h => h) (fun a h => hm a _ _ hv h)) hb he'
          refine ⟨cc,hcsub,hmem,?_,?_⟩ <;> split at * <;> omega
      | mul d s t =>
        have hp := (hsrc s (by simp [instSrcs])).1
        have ht := (hsrc t (by simp [instSrcs])).1
        obtain ⟨v,w,z,hv,hw,hprod,rfl⟩ := stepInst_mul_inv hs
        obtain ⟨_,hl,hq,hq0⟩ := polyMulChecked_props (hvd s v hv) (hvd t w hw) hprod
        have hc' := write hc (d := d) (v := z) (fun _ h => h) (fun _ h => False.elim (h hl))
        obtain ⟨cc,hsub,hmem,h0,h1⟩ := ih out _ hr hvd' hc'
          (span_write hm (fun _ h => h) (fun _ _ => hl ▸ inSpan_zero linXorMod _)) hb he'
        simp only [collectEssMulWedgesExact, traceMulQZero, traceNonMulQZero, cancellationReads,
          traceAddSubQZero, mixedSeeds, localSeeds, isAddSub, isMulInst, hs0, hv, hw,
          memGet_memSet_eq, Bool.false_eq_true, ite_false, ite_true, Nat.zero_add, List.nil_append]
        split
        · rename_i hh
          have hn := (of_decide_eq_true hh).2
          have hwedge : wedge (lOfPoly v) (lOfPoly w) ≠ qZero := hq ▸ hn
          obtain ⟨hqv,hqw⟩ := hq0 hn
          have hnv : lOfPoly v ≠ vZero := fun e => hwedge (e ▸ (zero_wedge _).1)
          have hnw : lOfPoly w ≠ vZero := fun e => hwedge (e ▸ (zero_wedge _).2)
          let extra := outside S s v ++ outside S t w
          have hx : extra.length = readPredCount isQZero S m (instSrcs (.mul d s t)) := by
            rw [show extra.length = _ from List.length_append]; exact outside_cost hv hw hqv hqw
          have old : cc ⊆ extra ++ cc := fun _ h => List.mem_append_right _ h
          have hleft : lOfPoly v ∈ extra ++ cc := by
            rcases operand_mem hc hp hv hqv hnv with h | h
            · exact List.mem_append_left _ (List.mem_append_left _ h)
            · exact old (hsub h)
          have hright : lOfPoly w ∈ extra ++ cc := by
            rcases operand_mem hc ht hw hqw hnw with h | h
            · exact List.mem_append_left _ (List.mem_append_right _ h)
            · exact old (hsub h)
          refine ⟨extra ++ cc,hsub.trans old,?_,?_,?_⟩
          · intro w hw
            rcases List.mem_cons.mp hw with rfl | h
            · exact ⟨hleft,hright⟩
            · exact ⟨old (hmem _ h).1,old (hmem _ h).2⟩
          all_goals rw [List.length_append,hx]; omega
        · exact ⟨cc,hsub,hmem,by omega,by omega⟩
      | add d s t | sub d s t =>
        have hp := (hsrc s (by simp [instSrcs])).1
        have ht := (hsrc t (by simp [instSrcs])).1
        obtain ⟨u,v,hu,hv,rfl⟩ := by first | exact stepInst_add_inv hs | exact stepInst_sub_inv hs
        first
        | let z := polyAdd u v
          change runOps (memSet m d z) c' rest = some (f,cf) at hr
        | let z := polySub u v
          change runOps (memSet m d z) c' rest = some (f,cf) at hr
        have hq : qOfPoly z = qAdd (qOfPoly u) (qOfPoly v) := by
          first | exact qOfPoly_polyAdd u v | exact qOfPoly_polySub u v
        have hl : lOfPoly z = vAdd (lOfPoly u) (lOfPoly v) := by
          first | exact lOfPoly_polyAdd u v | exact lOfPoly_polySub u v
        have seedOk : small = true → ¬ isQZero z → ∀ e ∈ seed s u ++ seed t v, e.1 ≤ 1 ∧ e.2 ∈ gs := by
          intro h hz e hx
          apply he h e
          simp only [mixedSeeds, hs0, localSeeds, isAddSub, instDst, instSrcs, memGet_memSet_eq,
            hu,hv,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
            if_neg hz,ite_true, List.mem_append]
          exact Or.inl hx
        obtain ⟨next,hsu,hc',hm',ha0,ha1⟩ := arithArrival (d := d) hS hp ht hu hv hq hl hc hm hg hb seedOk
        obtain ⟨cc,hne,hmem,h0,h1⟩ := ih out next hr hvd' hc' hm' (hb.trans hsu) he'
        refine ⟨cc,hsu.trans hne,hmem,?_,?_⟩
        all_goals
          dsimp only [z] at ha0 ha1 h0 h1
          simp only [collectEssMulWedgesExact, traceMulQZero, traceNonMulQZero, cancellationReads,
            traceAddSubQZero, mixedSeeds, localSeeds, isAddSub, isMulInst, hs0, instDst, instSrcs,
            memGet_memSet_eq, hu, hv, Option.toList_some, Option.map_some, Option.getD_some,
            List.flatMap_cons,List.flatMap_nil,List.append_nil,List.filter_append,List.length_append,
            Bool.false_eq_true, ite_false, ite_true, Nat.zero_add, decide_eq_true_eq]
          by_cases hz : isQZero z <;> cases small <;>
            simp only [z, hz, if_pos, if_neg, and_true, false_and, true_and, ite_true,
              ite_false, List.filter_nil, List.length_nil, List.length_append, List.filter_append,
              List.nil_append, Nat.zero_add, Nat.add_zero] at ha0 ha1 h0 h1 ⊢ <;> omega
