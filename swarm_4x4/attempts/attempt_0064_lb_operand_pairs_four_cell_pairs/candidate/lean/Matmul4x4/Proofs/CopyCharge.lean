import Matmul4x4.Proofs.CopyChargeCounts
import Matmul4x4.Proofs.ExactProducts
import Matmul4x4.Proofs.FreshForms

namespace Matmul4x4.Proofs.CopyCharge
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

private def Seen (seen : List QuadForm) (m : Mem) :=
  ∀ a v, memGet m a = some v → isH3 (qOfPoly v) → qOfPoly v ∈ seen

private theorem write_prop {P : Poly → Prop} {m : Mem} {d : Nat} {v : Poly}
    (h : ∀ a w, memGet m a = some w → P w) (hv : P v) :
    ∀ a w, memGet (memSet m d v) a = some w → P w := by
  intro a w hw
  by_cases e : a = d
  · subst a
    rw [memGet_memSet_eq] at hw
    cases Option.some.inj hw
    exact hv
  · rw [memGet_memSet_ne _ _ e] at hw
    exact h _ _ hw

private theorem isH3_ne_zero {v : Poly} (h : isH3 (qOfPoly v)) : ¬ isQZero v := by
  intro hz
  exact h (by rw [show qOfPoly v = qZero from hz]; exact imDimLe_mono (by decide) imDimLe_zero)


private theorem scan (S : Nat) (ops : List Inst) :
    ∀ {m f : Mem} {c cf : Nat} (out : List Nat) (seen : List QuadForm) (cheap : List LinVec),
      runOps m c ops = some (f,cf) →
      (∀ a v, memGet m a = some v → ValidDeg v) →
      Known (fun a => 0 < a ∧ a ≤ S) cheap m → Seen seen m →
      ∃ cc : List LinVec, cheap ⊆ cc ∧
      (∀ w ∈ collectEssMulWedgesExact m ops out, w.1 ∈ cc ∧ w.2 ∈ cc) ∧
      2 * ((collectEssMulWedgesExact m ops out).length + (buildCreations m seen ops).length) +
          2 * cc.length + traceAddSubQZero m ops ≤
        sumList (fun i => countGt 0 (instSrcs i)) ops + traceNonMulQZero 0 m ops +
          2 * traceMulQZero S m ops + 2 * cheap.length := by
  induction ops with
  | nil =>
    intro m f c cf out seen cheap _ _ _ _
    exact ⟨cheap, fun _ h => h, by simp [collectEssMulWedgesExact],
      by simp [collectEssMulWedgesExact, buildCreations, sumList, traceMulQZero, traceNonMulQZero,
        traceAddSubQZero]⟩
  | cons inst rest ih =>
    intro m f c cf out seen cheap hr hvd hc hseen
    unfold runOps at hr
    cases hs : stepInst m c inst with
    | none => rw [hs] at hr; cases hr
    | some mc =>
      rcases mc with ⟨m', c'⟩
      rw [hs] at hr
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      have hvd' := stepInst_preserves_validDeg hvd hs
      have hsrc := (stepInst_srcs_pos hs).2
      cases inst with
      | copy d s =>
        have hpos : 0 < s := (hsrc s (by simp [instSrcs])).1
        have hreads : countGt 0 (instSrcs (.copy d s)) = 1 := by simp [instSrcs, countGt, sumList, hpos]
        obtain ⟨v, hm, rfl⟩ := stepInst_copy_inv hs

        have hseen' : Seen seen (memSet m d v) := write_prop hseen (hseen _ _ hm)
        simp only [collectEssMulWedgesExact, buildCreations, traceMulQZero, traceNonMulQZero,
          traceAddSubQZero, isAddSub, isMulInst, hs0, sumList_cons, hreads,
          Bool.false_eq_true, ite_false, Nat.zero_add]
        by_cases hz : isQZero v ∧ lOfPoly v ≠ vZero
        · have hc' := write_cheap (d := d) (v := v) hc
          have hlen := recordCheap_length S d v cheap
          obtain ⟨cc, hcsub, hmem, hcost⟩ := ih out seen _ hr hvd' hc' hseen'
          have hread : readPredCount isQZero 0 m (instSrcs (.copy d s)) = 1 := by
            simp [instSrcs, readPredCount, sumList, hm, hz.1, show s ≠ 0 by omega, b2n]
          exact ⟨cc, (recordCheap_subset S d v cheap).trans hcsub, hmem, by omega⟩
        · have hc' := write hc (ks' := cheap) (d := d) (v := v) (fun _ h => h)
            (fun a b => False.elim (hz ⟨a,b⟩))
          obtain ⟨cc, hcsub, hmem, hcost⟩ := ih out seen _ hr hvd' hc' hseen'
          exact ⟨cc, hcsub, hmem, by omega⟩
      | mul d s t =>
        have hspos := (hsrc s (by simp [instSrcs])).1
        have htpos := (hsrc t (by simp [instSrcs])).1
        have hreads := pair_reads s t hspos htpos
        obtain ⟨v1, v2, p, hm1, hm2, hp, rfl⟩ := stepInst_mul_inv hs
        obtain ⟨_, hl, hq, hq0⟩ := polyMulChecked_props (hvd s v1 hm1) (hvd t v2 hm2) hp
        have hc' := write hc (ks' := cheap) (d := d) (v := p) (fun _ h => h) (fun _ hn => False.elim (hn hl))
        have hseen' : Seen seen (memSet m d p) := write_prop hseen (by
          intro h
          exact False.elim (h (by rw [hq]; exact imDimLe_wedge _ _)))

        obtain ⟨cc, hcsub, hmem, hcost⟩ := ih out seen _ hr hvd' hc' hseen'
        simp only [collectEssMulWedgesExact, buildCreations, traceMulQZero, traceNonMulQZero,
          traceAddSubQZero, isAddSub, isMulInst, hs0, hm1, hm2, memGet_memSet_eq, sumList_cons,
          show countGt 0 (instSrcs (.mul d s t)) = 2 from hreads, Bool.false_eq_true, ite_false,
          ite_true, Nat.zero_add]
        split
        · rename_i he
          have hn := (of_decide_eq_true he).2
          have hw : wedge (lOfPoly v1) (lOfPoly v2) ≠ qZero := hq ▸ hn
          obtain ⟨hq1,hq2⟩ := hq0 hn
          have hl1 : lOfPoly v1 ≠ vZero := fun e => hw (e ▸ (zero_wedge _).1)
          have hl2 : lOfPoly v2 ≠ vZero := fun e => hw (e ▸ (zero_wedge _).2)
          let extra := outside S s v1 ++ outside S t v2
          have hx : extra.length = readPredCount isQZero S m (instSrcs (.mul d s t)) := by
            rw [show extra.length = _ from List.length_append]; exact outside_cost hm1 hm2 hq1 hq2
          have hold : cc ⊆ extra ++ cc := fun _ h => List.mem_append_right _ h
          have h1 : lOfPoly v1 ∈ extra ++ cc := by
            rcases operand_mem hc hspos hm1 hq1 hl1 with h | h
            · exact List.mem_append_left _ (List.mem_append_left _ h)
            · exact hold (hcsub h)
          have h2 : lOfPoly v2 ∈ extra ++ cc := by
            rcases operand_mem hc htpos hm2 hq2 hl2 with h | h
            · exact List.mem_append_left _ (List.mem_append_right _ h)
            · exact hold (hcsub h)

          refine ⟨extra ++ cc, hcsub.trans hold, ?_, ?_⟩
          · intro w hm
            rcases List.mem_cons.mp hm with rfl | h
            · exact ⟨h1,h2⟩
            · exact ⟨hold (hmem _ h).1, hold (hmem _ h).2⟩
          · simp only [List.length_cons, List.length_append]
            omega
        · exact ⟨cc, hcsub, hmem, by omega⟩

      | add d s t =>
        have hspos := (hsrc s (by simp [instSrcs])).1
        have htpos := (hsrc t (by simp [instSrcs])).1
        have hreads := pair_reads s t hspos htpos
        obtain ⟨v1,v2,hm1,hm2,rfl⟩ := stepInst_add_inv hs
        let p := polyAdd v1 v2
        simp only [collectEssMulWedgesExact, buildCreations, traceMulQZero, traceNonMulQZero,
          traceAddSubQZero, isAddSub, isMulInst, hs0, hm1, hm2, memGet_memSet_eq, sumList_cons,
          show countGt 0 (instSrcs (.add d s t)) = 2 from hreads, Bool.false_eq_true, ite_false,
          ite_true, Nat.zero_add]
        by_cases hn : isH3 (qOfPoly p) ∧ qOfPoly p ∉ seen
        · have hz := isH3_ne_zero hn.1
          have hc' := write hc (ks' := cheap) (d := d) (v := p) (fun _ h => h)
            (fun hz' => False.elim (hz hz'))
          have hseen' : Seen (seen ++ [qOfPoly p]) (memSet m d p) :=
            write_prop (fun a v h hh => List.mem_append_left _ (hseen a v h hh))
              (fun _ => List.mem_append_right _ (List.Mem.head _))
          obtain ⟨cc, hcsub, hmem, hcost⟩ := ih out _ _ hr hvd' hc' hseen'
          simp only [show decide (isH3 (qOfPoly (polyAdd v1 v2)) ∧ qOfPoly (polyAdd v1 v2) ∉ seen) = true
            from decide_eq_true hn, ite_true, List.length_cons]
          exact ⟨cc, hcsub, hmem, by dsimp only [p] at hcost; omega⟩
        · have hseen' : Seen seen (memSet m d p) := write_prop hseen
            (fun hh => Classical.byContradiction (fun h => hn ⟨hh,h⟩))
          simp only [show decide (isH3 (qOfPoly (polyAdd v1 v2)) ∧ qOfPoly (polyAdd v1 v2) ∉ seen) = false
            from decide_eq_false hn, Bool.false_eq_true, ite_false]
          have hc' := write_cheap (d := d) (v := p) hc
          have hlen := recordCheap_length S d p cheap
          obtain ⟨cc, hcsub, hmem, hcost⟩ := ih out seen _ hr hvd' hc' hseen'
          exact ⟨cc, (recordCheap_subset S d p cheap).trans hcsub, hmem, by dsimp only [p] at hcost hlen; omega⟩

      | sub d s t =>
        have hspos := (hsrc s (by simp [instSrcs])).1
        have htpos := (hsrc t (by simp [instSrcs])).1
        have hreads := pair_reads s t hspos htpos
        obtain ⟨v1,v2,hm1,hm2,rfl⟩ := stepInst_sub_inv hs
        let p := polySub v1 v2
        simp only [collectEssMulWedgesExact, buildCreations, traceMulQZero, traceNonMulQZero,
          traceAddSubQZero, isAddSub, isMulInst, hs0, hm1, hm2, memGet_memSet_eq, sumList_cons,
          show countGt 0 (instSrcs (.sub d s t)) = 2 from hreads, Bool.false_eq_true, ite_false,
          ite_true, Nat.zero_add]
        by_cases hn : isH3 (qOfPoly p) ∧ qOfPoly p ∉ seen
        · have hz := isH3_ne_zero hn.1
          have hc' := write hc (ks' := cheap) (d := d) (v := p) (fun _ h => h)
            (fun hz' => False.elim (hz hz'))
          have hseen' : Seen (seen ++ [qOfPoly p]) (memSet m d p) :=
            write_prop (fun a v h hh => List.mem_append_left _ (hseen a v h hh))
              (fun _ => List.mem_append_right _ (List.Mem.head _))
          obtain ⟨cc, hcsub, hmem, hcost⟩ := ih out _ _ hr hvd' hc' hseen'
          simp only [show decide (isH3 (qOfPoly (polySub v1 v2)) ∧ qOfPoly (polySub v1 v2) ∉ seen) = true
            from decide_eq_true hn, ite_true, List.length_cons]
          exact ⟨cc, hcsub, hmem, by dsimp only [p] at hcost; omega⟩
        · have hseen' : Seen seen (memSet m d p) := write_prop hseen
            (fun hh => Classical.byContradiction (fun h => hn ⟨hh,h⟩))
          simp only [show decide (isH3 (qOfPoly (polySub v1 v2)) ∧ qOfPoly (polySub v1 v2) ∉ seen) = false
            from decide_eq_false hn, Bool.false_eq_true, ite_false]
          have hc' := write_cheap (d := d) (v := p) hc
          have hlen := recordCheap_length S d p cheap
          obtain ⟨cc, hcsub, hmem, hcost⟩ := ih out seen _ hr hvd' hc' hseen'
          exact ⟨cc, (recordCheap_subset S d p cheap).trans hcsub, hmem, by dsimp only [p] at hcost hlen; omega⟩

/-- Charge cheap operand directions to writes into the tier and above-tier product reads.
    For a quadratic-zero COPY, the source read and its quadratic-zero charge pay for
    the arrival together. Each ADD/SUB contributes both of its ordinary reads. -/
theorem covers (S : Nat) (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    ∃ cc : List LinVec, (∀ w ∈ ws, w.1 ∈ cc ∧ w.2 ∈ cc) ∧
      2 * (ws.length + (buildCreations m [] p.ops).length) + 2 * cc.length +
          traceAddSubQZero m p.ops ≤
        opsReadsAbove 0 p + traceNonMulQZero 0 m p.ops + 2 * traceMulQZero S m p.ops + 2 * S := by
  let m := List.zip p.inputs (symbolicInputs 4)
  let cheap := (List.range S).map (fun i => lOfPoly ((memGet m (i+1)).getD []))
  have hc : Known (fun a => 0 < a ∧ a ≤ S) cheap m := by
    intro a v ha hm _ _
    obtain ⟨_,_⟩ := ha
    exact List.mem_map.mpr ⟨a-1, List.mem_range.mpr (by omega), by rw [show a-1+1 = a by omega, hm]; rfl⟩
  have hseen : Seen [] m := by
    intro a v hm hh
    exact False.elim (isH3_ne_zero hh (initMem_validDeg_and_qZero p.inputs a v hm).2)

  obtain ⟨cc, _, hmem, hcost⟩ := scan S p.ops p.outputs [] cheap hr
    (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1) hc hseen
  exact ⟨cc, hmem, by simpa only [opsReadsAbove, show cheap.length = S by simp [cheap]] using hcost⟩

private theorem pair_arrival {S d s t : Nat} {m : Mem} {v w z : Poly} {cheap : List LinVec}
    (hk : Known (fun a => 0 < a ∧ a ≤ S) cheap m)
    (hs : 0 < s) (ht : 0 < t)
    (hm : memGet m s = some v) (hn : memGet m t = some w)
    (hl : lOfPoly z = vAdd (lOfPoly v) (lOfPoly w)) :
    ∃ next : List LinVec, next = (if isQZero z ∧ lOfPoly z ≠ vZero then recordCheap S d z cheap else cheap) ∧ cheap ⊆ next ∧
      Known (fun a => 0 < a ∧ a ≤ S) next (memSet m d z) ∧
      next.length ≤ cheap.length + readPredCount isQZero 1 m [s,t] +
        (if isQZero z then readPredCount isQNonZero 1 m [s,t] else 0) := by
  by_cases hz : isQZero z ∧ lOfPoly z ≠ vZero
  · have hne : s ≠ t := by
      intro he
      subst t
      rw [hm] at hn
      cases Option.some.inj hn
      apply hz.2
      rw [hl]
      funext u
      exact bxor_self (lOfPoly v u)
    have hread : 1 ≤ readPredCount isQZero 1 m [s,t] +
        (if isQZero z then readPredCount isQNonZero 1 m [s,t] else 0) := by
      have hout : 1 < s ∨ 1 < t := by omega
      rw [ite_eq_left hz.1]
      unfold readPredCount
      simp only [sumList_cons, sumList_nil, hm, hn, Nat.add_zero]
      rcases hout with h | h
      · by_cases hq : isQZero v
        · rw [b2n_decide_pos (show s > 1 ∧ isQZero v from ⟨h,hq⟩)]; omega
        · rw [b2n_decide_pos (show s > 1 ∧ isQNonZero v from ⟨h,hq⟩)]; omega
      · by_cases hq : isQZero w
        · rw [b2n_decide_pos (show t > 1 ∧ isQZero w from ⟨h,hq⟩)]; omega
        · rw [b2n_decide_pos (show t > 1 ∧ isQNonZero w from ⟨h,hq⟩)]; omega
    exact ⟨recordCheap S d z cheap, by rw [ite_eq_left hz], recordCheap_subset S d z cheap, write_cheap hk,
      by have hlen := recordCheap_length S d z cheap; omega⟩
  · exact ⟨cheap, by rw [ite_eq_right hz], fun _ h => h, write hk (fun _ h => h) (fun a b => False.elim (hz ⟨a,b⟩)),
      by omega⟩

/-- Direction entries emitted by the four-cell cover, in instruction order.
    The operands of a product are taken from the memory before its write. -/
noncomputable def pairedEvents (S : Nat) (m : Mem) (out : List Nat) : List Inst → List LinVec
  | [] => []
  | i :: rest =>
    match stepInst m 0 i with
    | none => []
    | some (next, _) =>
      let emit (d : Nat) (v : Poly) :=
        if isQZero v ∧ lOfPoly v ≠ vZero then recordCheap S d v [] else []
      let extra :=
        match i with
        | .copy d a =>
          if S < a then (memGet m a).elim [] (emit d) else []
        | .add d _ _ | .sub d _ _ => (memGet next d).elim [] (emit d)
        | .mul d a b =>
          match memGet m a, memGet m b, memGet next d with
          | some v, some w, some z =>
            if d ∈ qLiveExactBefore next rest out ∧ qOfPoly z ≠ qZero then
              outside S a v ++ outside S b w else []
          | _, _, _ => []
      extra ++ pairedEvents S next out rest

private theorem recordCheap_append (S d : Nat) (v : Poly) (ks : List LinVec) :
    recordCheap S d v [] ++ ks = recordCheap S d v ks := by
  unfold recordCheap
  split <;> rfl

private theorem pair_scan (S : Nat) (hS : 1 ≤ S) (ops : List Inst) :
    ∀ {m f : Mem} {c cf : Nat} (out : List Nat) (cheap : List LinVec),
      runOps m c ops = some (f,cf) →
      (∀ a v, memGet m a = some v → ValidDeg v) →
      Known (fun a => 0 < a ∧ a ≤ S) cheap m →
      ∃ cc : List LinVec, cc.Perm (pairedEvents S m out ops ++ cheap) ∧ cheap ⊆ cc ∧
        (∀ w ∈ collectEssMulWedgesExact m ops out, w.1 ∈ cc ∧ w.2 ∈ cc) ∧
        cc.length ≤ cheap.length + traceMulQZero S m ops +
          traceNonMulQZero 1 m ops + cancellationReads m ops := by
  induction ops with
  | nil =>
    intro m f c cf out cheap _ _ _
    exact ⟨cheap, List.Perm.refl _, fun _ h => h, by simp [collectEssMulWedgesExact],
      by simp [traceMulQZero, traceNonMulQZero, cancellationReads]⟩
  | cons inst rest ih =>
    intro m f c cf out cheap hr hvd hc
    unfold runOps at hr
    cases hs : stepInst m c inst with
    | none => rw [hs] at hr; cases hr
    | some mc =>
      rcases mc with ⟨m', c'⟩
      rw [hs] at hr
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      have hvd' := stepInst_preserves_validDeg hvd hs
      have hsrc := (stepInst_srcs_pos hs).2
      cases inst with
      | copy d s =>
        have hpos : 0 < s := (hsrc s (by simp [instSrcs])).1
        obtain ⟨v, hm, rfl⟩ := stepInst_copy_inv hs
        simp only [collectEssMulWedgesExact, traceMulQZero, traceNonMulQZero, cancellationReads,
          isMulInst, hs0, Bool.false_eq_true, ite_false, Nat.zero_add]
        by_cases hz : S < s ∧ isQZero v ∧ lOfPoly v ≠ vZero
        · obtain ⟨cc, hperm, hsub, hmem, hcost⟩ := ih out _ hr hvd' (write_cheap (d := d) (v := v) hc)
          have hlen := recordCheap_length S d v cheap
          have hread : readPredCount isQZero 1 m (instSrcs (.copy d s)) = 1 := by
            simp [instSrcs, readPredCount, sumList, hm, hz.2.1, show 1 < s by omega, b2n]
          refine ⟨cc, ?_, (recordCheap_subset S d v cheap).trans hsub, hmem, by omega⟩
          simp only [pairedEvents, hs0, hz.1, ite_true, hm, Option.elim_some]
          rw [ite_eq_left hz.2]
          rw [List.append_assoc]
          rw [← recordCheap_append S d v cheap] at hperm
          exact hperm.trans (by simpa only [List.append_assoc] using List.perm_append_comm.append_right cheap)
        · have hc' := write hc (ks' := cheap) (d := d) (v := v) (fun _ h => h) (by
            intro hq hl
            exact hc s v ⟨hpos, by exact Classical.byContradiction (fun h => hz ⟨by omega,hq,hl⟩)⟩ hm hq hl)
          obtain ⟨cc, hperm, hsub, hmem, hcost⟩ := ih out _ hr hvd' hc'
          refine ⟨cc, ?_, hsub, hmem, by omega⟩
          by_cases he : S < s
          · have hh : ¬ (isQZero v ∧ lOfPoly v ≠ vZero) := fun h => hz ⟨he,h⟩
            simpa [pairedEvents, hs0, he, hm, hh] using hperm
          · simpa [pairedEvents, hs0, he] using hperm
      | mul d s t =>
        have hspos := (hsrc s (by simp [instSrcs])).1
        have htpos := (hsrc t (by simp [instSrcs])).1
        obtain ⟨v1, v2, p, hm1, hm2, hp, rfl⟩ := stepInst_mul_inv hs
        obtain ⟨_, hl, hq, hq0⟩ := polyMulChecked_props (hvd s v1 hm1) (hvd t v2 hm2) hp
        have hc' := write hc (ks' := cheap) (d := d) (v := p) (fun _ h => h) (fun _ hn => False.elim (hn hl))
        obtain ⟨cc, hperm, hcsub, hmem, hcost⟩ := ih out _ hr hvd' hc'
        simp only [collectEssMulWedgesExact, traceMulQZero, traceNonMulQZero, cancellationReads,
          isMulInst, hs0, hm1, hm2, memGet_memSet_eq, ite_true, Nat.zero_add]
        split
        · rename_i he
          have hn := (of_decide_eq_true he).2
          have hw : wedge (lOfPoly v1) (lOfPoly v2) ≠ qZero := hq ▸ hn
          obtain ⟨hq1,hq2⟩ := hq0 hn
          have hl1 : lOfPoly v1 ≠ vZero := fun e => hw (e ▸ (zero_wedge _).1)
          have hl2 : lOfPoly v2 ≠ vZero := fun e => hw (e ▸ (zero_wedge _).2)
          let extra := outside S s v1 ++ outside S t v2
          have hx : extra.length = readPredCount isQZero S m (instSrcs (.mul d s t)) := by
            rw [show extra.length = _ from List.length_append]; exact outside_cost hm1 hm2 hq1 hq2
          have hold : cc ⊆ extra ++ cc := fun _ h => List.mem_append_right _ h
          have h1 : lOfPoly v1 ∈ extra ++ cc := by
            rcases operand_mem hc hspos hm1 hq1 hl1 with h | h
            · exact List.mem_append_left _ (List.mem_append_left _ h)
            · exact hold (hcsub h)
          have h2 : lOfPoly v2 ∈ extra ++ cc := by
            rcases operand_mem hc htpos hm2 hq2 hl2 with h | h
            · exact List.mem_append_left _ (List.mem_append_right _ h)
            · exact hold (hcsub h)
          refine ⟨extra ++ cc, ?_, hcsub.trans hold, ?_, ?_⟩
          · simpa [pairedEvents, hs0, hm1, hm2, memGet_memSet_eq, of_decide_eq_true he,
              extra, List.append_assoc] using hperm.append_left extra
          · intro w hm
            rcases List.mem_cons.mp hm with rfl | h
            · exact ⟨h1,h2⟩
            · exact ⟨hold (hmem _ h).1, hold (hmem _ h).2⟩
          · simp only [List.length_append]
            omega
        · rename_i he
          have hh := of_decide_eq_false (Bool.eq_false_iff.mpr he)
          refine ⟨cc, ?_, hcsub, hmem, by omega⟩
          simpa [pairedEvents, hs0, hm1, hm2, memGet_memSet_eq, hh] using hperm
      | add d s t | sub d s t =>
        have hspos := (hsrc s (by simp [instSrcs])).1
        have htpos := (hsrc t (by simp [instSrcs])).1
        obtain ⟨v,w,hm,hn,rfl⟩ := by
          first | exact stepInst_add_inv hs | exact stepInst_sub_inv hs
        first
        | let z := polyAdd v w
          change runOps (memSet m d z) c' rest = some (f,cf) at hr
        | let z := polySub v w
          change runOps (memSet m d z) c' rest = some (f,cf) at hr
        have hz : lOfPoly z = vAdd (lOfPoly v) (lOfPoly w) := by
          first | exact lOfPoly_polyAdd v w | exact lOfPoly_polySub v w
        change runOps (memSet m d z) c' rest = some (f,cf) at hr
        change ∀ a p, memGet (memSet m d z) a = some p → ValidDeg p at hvd'
        obtain ⟨next,hshape,hsub,hknown,hlen⟩ := pair_arrival hc hspos htpos hm hn (d := d) hz
        obtain ⟨cc,hperm,hnext,hmem,hcost⟩ := ih out next hr hvd' hknown
        simp only [collectEssMulWedgesExact, traceMulQZero, traceNonMulQZero, cancellationReads,
          isMulInst, hs0, instSrcs, memGet_memSet_eq, Option.map_some, Option.getD_some,
          Bool.false_eq_true, ite_false, Nat.zero_add, decide_eq_true_eq]
        refine ⟨cc, ?_, hsub.trans hnext, hmem, ?_⟩
        · rw [hshape] at hperm
          by_cases h : isQZero z ∧ lOfPoly z ≠ vZero
          · rw [ite_eq_left h, ← recordCheap_append] at hperm
            have hp := hperm.trans (show (pairedEvents S (memSet m d z) out rest ++ (recordCheap S d z [] ++ cheap)).Perm
              (recordCheap S d z [] ++ (pairedEvents S (memSet m d z) out rest ++ cheap)) from
              by simpa only [List.append_assoc] using List.perm_append_comm.append_right cheap)
            dsimp only [z] at h hp
            simpa [pairedEvents, hs0, memGet_memSet_eq, h, List.append_assoc] using hp
          · rw [ite_eq_right h] at hperm
            dsimp only [z] at h
            simpa [pairedEvents, hs0, memGet_memSet_eq, h] using hperm
        · dsimp only [z] at hcost hlen
          omega

/-- Initial four-cell entries followed by the charges in execution order. -/
noncomputable def pairedLog (S : Nat) (p : Program) : List LinVec :=
  let m := List.zip p.inputs (symbolicInputs 4)
  (List.range S).map (fun i => lOfPoly ((memGet m (i+1)).getD [])) ++
    pairedEvents S m p.outputs p.ops

noncomputable def uniqueDirections : List LinVec → List LinVec
  | [] => []
  | v :: vs => if v ∈ vs then uniqueDirections vs else v :: uniqueDirections vs

theorem uniqueDirections_subset (vs : List LinVec) : (uniqueDirections vs).Sublist vs := by
  induction vs with
  | nil => exact List.Sublist.slnil
  | cons v vs ih =>
    by_cases h : v ∈ vs
    · simpa [uniqueDirections, h] using ih.cons v
    · simpa [uniqueDirections, h] using ih.cons_cons v

theorem mem_uniqueDirections (v : LinVec) (vs : List LinVec) :
    v ∈ uniqueDirections vs ↔ v ∈ vs := by
  induction vs with
  | nil => rfl
  | cons w vs ih =>
    by_cases h : w ∈ vs
    · simp only [uniqueDirections, h, ite_true, ih, List.mem_cons]
      exact ⟨Or.inr, fun hm => hm.elim (fun e => e ▸ h) id⟩
    · simp [uniqueDirections, h, ih]

theorem uniqueDirections_nodup (vs : List LinVec) : (uniqueDirections vs).Nodup := by
  induction vs with
  | nil => exact List.nodup_nil
  | cons v vs ih =>
    by_cases h : v ∈ vs
    · simpa [uniqueDirections, h] using ih
    · simp [uniqueDirections, h, mem_uniqueDirections, ih]

/-- A logged direction is useful only if it occurs on one side of an exact product. -/
def IsProductOperand (ws : List (LinVec × LinVec)) (v : LinVec) : Prop :=
  ∃ w ∈ ws, w.1 = v ∨ w.2 = v

noncomputable def usedDirections (ws : List (LinVec × LinVec)) (log : List LinVec) : List LinVec :=
  uniqueDirections (log.filter (fun v => decide (IsProductOperand ws v)))

theorem usedDirections_sublist (ws : List (LinVec × LinVec)) (log : List LinVec) :
    (usedDirections ws log).Sublist log :=
  (uniqueDirections_subset _).trans List.filter_sublist

theorem usedDirections_nodup (ws : List (LinVec × LinVec)) (log : List LinVec) :
    (usedDirections ws log).Nodup :=
  uniqueDirections_nodup _

theorem mem_usedDirections {ws : List (LinVec × LinVec)} {log : List LinVec} {v : LinVec} :
    v ∈ usedDirections ws log ↔ v ∈ log ∧ IsProductOperand ws v := by
  simp [usedDirections, mem_uniqueDirections]

/-- The chronological charge list covers both operands, even after deduplication. -/
theorem paired_log_cover (S : Nat) (hS : 1 ≤ S) (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    let log := pairedLog S p
    (∀ w ∈ ws, w.1 ∈ usedDirections ws log ∧ w.2 ∈ usedDirections ws log) ∧
      log.length ≤ S + traceMulQZero S m p.ops + traceNonMulQZero 1 m p.ops +
        cancellationReads m p.ops := by
  let m := List.zip p.inputs (symbolicInputs 4)
  let cheap := (List.range S).map (fun i => lOfPoly ((memGet m (i+1)).getD []))
  have hc : Known (fun a => 0 < a ∧ a ≤ S) cheap m := by
    intro a v ha hm _ _
    obtain ⟨_,_⟩ := ha
    exact List.mem_map.mpr ⟨a-1, List.mem_range.mpr (by omega), by rw [show a-1+1 = a by omega, hm]; rfl⟩
  obtain ⟨cc, hp, _, hmem, hcost⟩ := pair_scan S hS p.ops p.outputs cheap hr
    (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1) hc
  have he : cc.Perm (pairedLog S p) := hp.trans List.perm_append_comm
  constructor
  · intro w hw
    obtain ⟨h₁, h₂⟩ := hmem w hw
    exact ⟨mem_usedDirections.mpr ⟨he.subset h₁, w, hw, Or.inl rfl⟩,
      mem_usedDirections.mpr ⟨he.subset h₂, w, hw, Or.inr rfl⟩⟩
  · rw [← he.length_eq]
    simpa only [show cheap.length = S by simp [cheap]] using hcost

/-- The product-direction cover is bounded by the same reads as the chronological log. -/
theorem paired_cover (S : Nat) (hS : 1 ≤ S) (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    ∃ cc : List LinVec, (∀ w ∈ ws, w.1 ∈ cc ∧ w.2 ∈ cc) ∧
      cc.length ≤ S + traceMulQZero S m p.ops + traceNonMulQZero 1 m p.ops +
        cancellationReads m p.ops := by
  obtain ⟨hcover, hcost⟩ := paired_log_cover S hS p hr
  refine ⟨_, hcover, Nat.le_trans ?_ hcost⟩
  exact (usedDirections_sublist _ _).length_le

end Matmul4x4.Proofs.CopyCharge
