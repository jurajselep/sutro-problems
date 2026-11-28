import Matmul4x4.Proofs.CopyChargeCounts
import Matmul4x4.Proofs.FreshForms

section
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
    ∃ next : List LinVec, cheap ⊆ next ∧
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
      rw [if_pos hz.1]
      unfold readPredCount
      simp only [sumList_cons, sumList_nil, hm, hn, Nat.add_zero]
      rcases hout with h | h
      · by_cases hq : isQZero v
        · rw [b2n_decide_pos (show s > 1 ∧ isQZero v from ⟨h,hq⟩)]; omega
        · rw [b2n_decide_pos (show s > 1 ∧ isQNonZero v from ⟨h,hq⟩)]; omega
      · by_cases hq : isQZero w
        · rw [b2n_decide_pos (show t > 1 ∧ isQZero w from ⟨h,hq⟩)]; omega
        · rw [b2n_decide_pos (show t > 1 ∧ isQNonZero w from ⟨h,hq⟩)]; omega
    exact ⟨recordCheap S d z cheap, recordCheap_subset S d z cheap, write_cheap hk,
      by have hlen := recordCheap_length S d z cheap; omega⟩
  · exact ⟨cheap, fun _ h => h, write hk (fun _ h => h) (fun a b => False.elim (hz ⟨a,b⟩)),
      by omega⟩

private theorem pair_scan (S : Nat) (hS : 1 ≤ S) (ops : List Inst) :
    ∀ {m f : Mem} {c cf : Nat} (out : List Nat) (cheap : List LinVec),
      runOps m c ops = some (f,cf) →
      (∀ a v, memGet m a = some v → ValidDeg v) →
      Known (fun a => 0 < a ∧ a ≤ S) cheap m →
      ∃ cc : List LinVec, cheap ⊆ cc ∧
        (∀ w ∈ collectEssMulWedgesExact m ops out, w.1 ∈ cc ∧ w.2 ∈ cc) ∧
        cc.length ≤ cheap.length + traceMulQZero S m ops +
          traceNonMulQZero 1 m ops + cancellationReads m ops := by
  induction ops with
  | nil =>
    intro m f c cf out cheap _ _ _
    exact ⟨cheap, fun _ h => h, by simp [collectEssMulWedgesExact],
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
        · obtain ⟨cc, hsub, hmem, hcost⟩ := ih out _ hr hvd' (write_cheap (d := d) (v := v) hc)
          have hlen := recordCheap_length S d v cheap
          have hread : readPredCount isQZero 1 m (instSrcs (.copy d s)) = 1 := by
            simp [instSrcs, readPredCount, sumList, hm, hz.2.1, show 1 < s by omega, b2n]
          exact ⟨cc, (recordCheap_subset S d v cheap).trans hsub, hmem, by omega⟩
        · have hc' := write hc (ks' := cheap) (d := d) (v := v) (fun _ h => h) (by
            intro hq hl
            exact hc s v ⟨hpos, by exact Classical.byContradiction (fun h => hz ⟨by omega,hq,hl⟩)⟩ hm hq hl)
          obtain ⟨cc, hsub, hmem, hcost⟩ := ih out _ hr hvd' hc'
          exact ⟨cc, hsub, hmem, by omega⟩
      | mul d s t =>
        have hspos := (hsrc s (by simp [instSrcs])).1
        have htpos := (hsrc t (by simp [instSrcs])).1
        obtain ⟨v1, v2, p, hm1, hm2, hp, rfl⟩ := stepInst_mul_inv hs
        obtain ⟨_, hl, hq, hq0⟩ := polyMulChecked_props (hvd s v1 hm1) (hvd t v2 hm2) hp
        have hc' := write hc (ks' := cheap) (d := d) (v := p) (fun _ h => h) (fun _ hn => False.elim (hn hl))
        obtain ⟨cc, hcsub, hmem, hcost⟩ := ih out _ hr hvd' hc'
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
          refine ⟨extra ++ cc, hcsub.trans hold, ?_, ?_⟩
          · intro w hm
            rcases List.mem_cons.mp hm with rfl | h
            · exact ⟨h1,h2⟩
            · exact ⟨hold (hmem _ h).1, hold (hmem _ h).2⟩
          · simp only [List.length_append]
            omega
        · exact ⟨cc, hcsub, hmem, by omega⟩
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
        obtain ⟨next,hsub,hknown,hlen⟩ := pair_arrival hc hspos htpos hm hn (d := d) hz
        obtain ⟨cc,hnext,hmem,hcost⟩ := ih out next hr hvd' hknown
        simp only [collectEssMulWedgesExact, traceMulQZero, traceNonMulQZero, cancellationReads,
          isMulInst, hs0, instSrcs, memGet_memSet_eq, Option.map_some, Option.getD_some,
          Bool.false_eq_true, ite_false, Nat.zero_add, decide_eq_true_eq]
        refine ⟨cc, hsub.trans hnext, hmem, ?_⟩
        dsimp only [z] at hcost hlen
        omega

/-- Both sources are inspected in the pre-write memory. A novel cheap direction
    needs an above-one nonmultiplication read, including in a quadratic cancellation. -/
theorem paired_cover (S : Nat) (hS : 1 ≤ S) (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    ∃ cc : List LinVec, (∀ w ∈ ws, w.1 ∈ cc ∧ w.2 ∈ cc) ∧
      cc.length ≤ S + traceMulQZero S m p.ops + traceNonMulQZero 1 m p.ops +
        cancellationReads m p.ops := by
  let m := List.zip p.inputs (symbolicInputs 4)
  let cheap := (List.range S).map (fun i => lOfPoly ((memGet m (i+1)).getD []))
  have hc : Known (fun a => 0 < a ∧ a ≤ S) cheap m := by
    intro a v ha hm _ _
    obtain ⟨_,_⟩ := ha
    exact List.mem_map.mpr ⟨a-1, List.mem_range.mpr (by omega), by rw [show a-1+1 = a by omega, hm]; rfl⟩
  obtain ⟨cc, _, hmem, hcost⟩ := pair_scan S hS p.ops p.outputs cheap hr
    (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1) hc
  exact ⟨cc, hmem, by simpa only [show cheap.length = S by simp [cheap]] using hcost⟩

end Matmul4x4.Proofs.CopyCharge
end

section
namespace Matmul4x4.Proofs.CleanBasis

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Matmul4x4.Proofs.CreationCluster Matmul4x4.Proofs.CopyCharge
open Classical

private noncomputable def readForm (mem : Mem) (s : Nat) : List LinVec :=
  match memGet mem s with
  | none => []
  | some v => if s > 0 ∧ isQZero v then [lOfPoly v] else []

private noncomputable def localForms (mem : Mem) (inst : Inst) :=
  if isAddSub inst then (instSrcs inst).flatMap (readForm mem) else []

private noncomputable def forms : Mem → List Inst → List LinVec
  | _, [] => []
  | mem, inst :: rest => localForms mem inst ++
    match stepInst mem 0 inst with
    | some (m',_) => forms m' rest
    | none => []

private theorem length_reads (mem : Mem) (srcs : List Nat) :
    (srcs.flatMap (readForm mem)).length = readPredCount isQZero 0 mem srcs := by
  induction srcs with
  | nil => rfl
  | cons s ss ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    change (readForm mem s).length + _ = _ + _
    congr 1
    cases hm : memGet mem s with
    | none => simp [readForm,hm]
    | some v => by_cases h : s > 0 ∧ isQZero v <;> simp [readForm,hm,h,b2n]

private theorem length_forms (ops : List Inst) (mem : Mem) :
    (forms mem ops).length = traceAddSubQZero mem ops := by
  induction ops generalizing mem with
  | nil => rfl
  | cons i rest ih =>
    simp only [forms, List.length_append, traceAddSubQZero]
    have hh : (localForms mem i).length = (if isAddSub i then readPredCount isQZero 0 mem (instSrcs i) else 0) := by
      unfold localForms
      split <;> first | exact length_reads _ _ | rfl
    rw [hh]
    cases hs : stepInst mem 0 i with
    | none => rfl
    | some x => exact congrArg (_ + ·) (ih x.1)

private def Pure (u : Fin 32) (mem : Mem) : Prop :=
  ∀ a v, memGet mem a = some v → lOfPoly v u = true → isQZero v ∧ lOfPoly v = unitVec u

private theorem pure_init (ks : List Nat) (hlen : ks.length = 32) (u : Fin 32) :
    Pure u (List.zip ks (symbolicInputs 4)) := by
  intro b v hm hu
  obtain ⟨_, hq⟩ := invU_initMem ks hlen u b v hm hu
  refine ⟨hq, ?_⟩
  obtain ⟨idx, hlt, _, hv⟩ := memGet_zip_index (vs := symbolicInputs 4) (by simpa [hlen] using (show (symbolicInputs 4).length = 32 by rfl).symm) hm
  rw [hlen] at hlt
  rw [← hv, lOfPoly_symbolicInputs4 hlt] at hu
  have he : idx = u.val := eq_of_beq hu
  funext j
  rw [← hv, lOfPoly_symbolicInputs4 hlt, he]
  change (u.val == j.val) = (j.val == u.val)
  exact BEq.comm

private theorem add_no_component {u : Fin 32} {mem : Mem} {inst : Inst}
    (ha : isAddSub inst = true) (hn : unitVec u ∉ localForms mem inst)
    (hp : Pure u mem) (hs : ∀ a ∈ instSrcs inst, a ≥ 1)
    {s v} (hs' : s ∈ instSrcs inst) (hm : memGet mem s = some v) : lOfPoly v u = false := by
  cases hb : lOfPoly v u with
  | false => rfl
  | true =>
    obtain ⟨hz,he⟩ := hp _ _ hm hb
    exfalso
    apply hn
    simp only [localForms,ha,ite_true,List.mem_flatMap]
    exact ⟨s,hs',by simp [readForm,hm,show s > 0 ∧ isQZero v from ⟨hs s hs',hz⟩,he]⟩

private theorem pure_step {u : Fin 32} {mem mem' : Mem} {cost cost' : Nat} {inst : Inst}
    (hs : stepInst mem cost inst = some (mem', cost'))
    (hvd : ∀ a v, memGet mem a = some v → ValidDeg v)
    (hp : Pure u mem) (hn : unitVec u ∉ localForms mem inst) : Pure u mem' := by
  intro b v hm' hlu
  by_cases hbd : b = instDst inst
  · subst hbd
    have hpos := (stepInst_srcs_pos hs).2
    cases inst with
    | copy d s =>
      obtain ⟨vs, hm, rfl⟩ := stepInst_copy_inv hs
      simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hm'; subst hm'
      exact hp _ _ hm hlu
    | mul d s1 s2 =>
      obtain ⟨v1,v2,prod,hm1,hm2,hpm,rfl⟩ := stepInst_mul_inv hs
      simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hm'; subst hm'
      rw [(polyMulChecked_props (hvd _ _ hm1) (hvd _ _ hm2) hpm).2.1] at hlu
      cases hlu
    | add d s1 s2 =>
      obtain ⟨v1,v2,hm1,hm2,rfl⟩ := stepInst_add_inv hs
      simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hm'; subst hm'
      have h1 := add_no_component rfl hn hp (fun a ha => (hpos a ha).1) (List.Mem.head _) hm1
      have h2 := add_no_component rfl hn hp (fun a ha => (hpos a ha).1) (List.Mem.tail _ (List.Mem.head _)) hm2
      rw [lOfPoly_polyAdd] at hlu
      simp [vAdd,h1,h2,bxor] at hlu
    | sub d s1 s2 =>
      obtain ⟨v1,v2,hm1,hm2,rfl⟩ := stepInst_sub_inv hs
      simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hm'; subst hm'
      have h1 := add_no_component rfl hn hp (fun a ha => (hpos a ha).1) (List.Mem.head _) hm1
      have h2 := add_no_component rfl hn hp (fun a ha => (hpos a ha).1) (List.Mem.tail _ (List.Mem.head _)) hm2
      rw [lOfPoly_polySub] at hlu
      simp [vAdd,h1,h2,bxor] at hlu
  · rw [stepInst_other_eq hs hbd] at hm'
    exact hp _ _ hm' hlu

private theorem shares (u : Fin 32) (ops : List Inst) :
    ∀ {mem final : Mem} {c cf : Nat} (out : List Nat),
      runOps mem c ops = some (final,cf) →
      (∀ a v, memGet mem a = some v → ValidDeg v) →
      Pure u mem → unitVec u ∉ forms mem ops →
      ∀ w ∈ collectEssMulWedges mem ops out, hasU u w = true →
        w.1 = unitVec u ∨ w.2 = unitVec u := by
  induction ops with
  | nil => simp [collectEssMulWedges]
  | cons inst rest ih =>
    intro mem final c cf out hr hvd hp hn
    unfold runOps at hr
    cases hs : stepInst mem c inst with
    | none => rw [hs] at hr; cases hr
    | some mc =>
      rcases mc with ⟨mem',cost'⟩
      rw [hs] at hr
      obtain ⟨_,hs0⟩ := stepInst_zero_of_some hs
      simp only [forms,hs0,List.mem_append,not_or] at hn
      have tail := ih out hr (stepInst_preserves_validDeg hvd hs) (pure_step hs hvd hp hn.1) hn.2
      simp only [collectEssMulWedges,hs0]
      cases inst with
      | copy => exact tail
      | add => exact tail
      | sub => exact tail
      | mul d s1 s2 =>
        obtain ⟨v1,v2,prod,hm1,hm2,_,rfl⟩ := stepInst_mul_inv hs
        simp only [hm1,hm2,memGet_memSet_eq]
        split
        · intro w hw ht
          rcases List.mem_cons.mp hw with rfl | h
          · change (lOfPoly v1 u || lOfPoly v2 u) = true at ht
            rcases Bool.or_eq_true_iff.mp ht with h | h
            · exact Or.inl (hp _ _ hm1 h).2
            · exact Or.inr (hp _ _ hm2 h).2
          · exact tail _ h ht
        · exact tail

theorem frequency (p : Program) {f : Mem} {cf : Nat} (hin : p.inputs.length = 32)
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    ∃ ds : List LinVec, ds.Nodup ∧ 32 ≤ ds.length + traceAddSubQZero m p.ops ∧
      ∀ e ∈ ds, 4 ≤ (ws.filter (fun w => decide (w.1 = e ∨ w.2 = e))).length := by
  classical
  let m := List.zip p.inputs (symbolicInputs 4)
  let ws := collectEssMulWedgesExact m p.ops p.outputs
  let all := (finList 32).map unitVec
  have nd : all.Nodup :=
    List.Pairwise.map unitVec (fun a b hab he => hab (eq_of_beq (by
      have hh := congrFun he a
      simpa [unitVec] using hh.symm))) (show (finList 32).Nodup by decide)
  let miss := fun x : LinVec => decide (x ∉ forms m p.ops)
  let ds := all.filter miss
  let ts := all.filter (fun x => !(miss x))
  have partition := filter_partition_length miss (fun x => !(miss x)) all (fun _ _ => rfl)
  have allLen : all.length = 32 := by simp [all,length_finList]
  have tsSub : ts ⊆ forms m p.ops := by
    intro x hx
    have hh := (List.mem_filter.mp hx).2
    simpa [miss] using hh
  have tLen := List.Nodup.length_le_of_subset (show ts.Nodup from List.Pairwise.filter _ nd) tsSub
  have hlen := length_forms p.ops m
  refine ⟨ds, List.Pairwise.filter _ nd, ?_, ?_⟩
  · change 32 ≤ ds.length + traceAddSubQZero m p.ops
    change all.length = ds.length + ts.length at partition
    omega
  · intro e he
    obtain ⟨ha,hn⟩ := List.mem_filter.mp he
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    have hvd : ∀ a v, memGet m a = some v → ValidDeg v :=
      fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1
    have hh := shares u p.ops p.outputs hr hvd (pure_init _ hin u) (of_decide_eq_true hn)
    have hfour := wedges_filter_hasU_ge_4 u ws (ExactProducts.spans_outputs p hr hc)
    apply Nat.le_trans hfour
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    exact List.countP_mono_left (fun w hw h => decide_eq_true (hh w ((ExactProducts.sublist p.ops m p.outputs).subset hw) h))

theorem cover (p : Program) {f : Mem} {cf : Nat} (hin : p.inputs.length = 32)
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    ∀ cc : List LinVec, (∀ w ∈ ws, w.1 ∈ cc ∧ w.2 ∈ cc) →
    ∃ d : Nat, 32 ≤ d + traceAddSubQZero m p.ops ∧ 480 + 5*d ≤ 4*cc.length+8*ws.length := by
  intro m ws cc hcover
  obtain ⟨ds,hnd,hk,hf⟩ := frequency p hin hr hc
  exact ⟨ds.length,hk,FreshForms.frequent_operand_cover ws cc ds (ExactProducts.spans_outputs p hr hc) hcover hnd hf⟩

/-- The first ADD/SUB read of an isolated basis input cannot also pay for a cheap COPY. -/
theorem tier (S : Nat) (p : Program) {f : Mem} {cf : Nat} (hin : p.inputs.length = 32)
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    ∀ freq : List LinVec, freq.Nodup →
      (∀ e ∈ freq, 4 ≤ (ws.filter (fun w => decide (w.1 = e ∨ w.2 = e))).length) →
      544 + 3*freq.length + 4*(buildCreations m [] p.ops).length ≤
        2*(opsReadsAbove 0 p + traceNonMulQZero 0 m p.ops) +
        4*(traceMulQZero S m p.ops + S) + 4*ws.length := by
  intro m ws freq nd hfreq
  obtain ⟨cc,hcvr,hcost⟩ := CopyCharge.covers S p hr
  obtain ⟨d,hk,hpure⟩ := cover p hin hr hc cc hcvr
  have hold := FreshForms.frequent_operand_cover ws cc freq (ExactProducts.spans_outputs p hr hc) hcvr nd hfreq
  dsimp only [m,ws] at hcost hk hpure hold ⊢
  omega

end Matmul4x4.Proofs.CleanBasis
end
