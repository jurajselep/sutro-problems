import Matmul4x4.Proofs.FourUse
import Matmul4x4.Proofs.FreshForms

section
namespace Matmul4x4.Proofs.CopyCharge

open Matmul4x4.Spec Matmul4x4.Proofs.FourUse Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.TierDecomp

def isAddSub : Inst → Bool
  | .add _ _ _ | .sub _ _ _ => true
  | _ => false

/-- Count quadratic-zero operand reads at positive addresses in ADD and SUB instructions. -/
noncomputable def traceAddSubQZero : Mem → List Inst → Nat
  | _, [] => 0
  | mem, inst :: rest =>
    (if isAddSub inst then readPredCount isQZero 0 mem (instSrcs inst) else 0) +
    match stepInst mem 0 inst with
    | some (mem', _) => traceAddSubQZero mem' rest
    | none => 0

end Matmul4x4.Proofs.CopyCharge
end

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

section
namespace Matmul4x4.Proofs.CheapScan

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


/-- Before a mixed write, each cell has either a zero quadratic projection
    or a zero linear projection. -/
private def Pure (m : Mem) :=
  ∀ a v, memGet m a = some v → isQZero v ∨ lOfPoly v = vZero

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

private theorem qadd_zero (x : QuadForm) : qAdd x qZero = x := by
  funext a b; exact bxor_false (x a b)

private theorem zero_qadd (x : QuadForm) : qAdd qZero x = x := by
  funext a b; exact false_bxor (x a b)

private theorem vadd_zero : vAdd vZero vZero = vZero := rfl

private theorem becomes_linear {v w z : Poly}
    (hq : qOfPoly z = qAdd (qOfPoly v) (qOfPoly w))
    (hl : lOfPoly z = vAdd (lOfPoly v) (lOfPoly w))
    (hv : isQZero v ∨ lOfPoly v = vZero)
    (hw : isQZero w ∨ lOfPoly w = vZero)
    (hz : isQZero z) (hn : lOfPoly z ≠ vZero) :
    isQZero v ∧ isQZero w := by
  unfold isQZero at *
  by_cases ha : qOfPoly v = qZero
  · exact ⟨ha, by simpa [ha, zero_qadd] using hq.symm.trans hz⟩
  · have hb : qOfPoly w ≠ qZero := by
      intro hb; exact ha (by simpa [hb, qadd_zero] using hq.symm.trans hz)
    exact False.elim (hn (by rw [hl, hv.resolve_left ha, hw.resolve_left hb, vadd_zero]))

private theorem pure_new {v w z : Poly}
    (hq : qOfPoly z = qAdd (qOfPoly v) (qOfPoly w))
    (hl : lOfPoly z = vAdd (lOfPoly v) (lOfPoly w))
    (hv : isQZero v ∨ lOfPoly v = vZero)
    (hw : isQZero w ∨ lOfPoly w = vZero)
    (hs : List QuadForm) (hsv : isH3 (qOfPoly v) → qOfPoly v ∈ hs)
    (hsw : isH3 (qOfPoly w) → qOfPoly w ∈ hs)
    (hn : isH3 (qOfPoly z) ∧ qOfPoly z ∉ hs) :
    lOfPoly z = vZero := by
  by_cases h0 : isQZero v
  · have he : qOfPoly z = qOfPoly w := by rw [hq, show qOfPoly v = qZero from h0, zero_qadd]
    exact False.elim (hn.2 (he ▸ hsw (he ▸ hn.1)))
  · by_cases h1 : isQZero w
    · have he : qOfPoly z = qOfPoly v := by rw [hq, show qOfPoly w = qZero from h1, qadd_zero]
      exact False.elim (hn.2 (he ▸ hsv (he ▸ hn.1)))
    · rw [hl, hv.resolve_left h0, hw.resolve_left h1, vadd_zero]

private theorem isH3_ne_zero {v : Poly} (h : isH3 (qOfPoly v)) : ¬ isQZero v := by
  intro hz
  exact h (by rw [show qOfPoly v = qZero from hz]; exact imDimLe_mono (by decide) imDimLe_zero)

private theorem read_pair_zero {m : Mem} {s t : Nat} {v w : Poly}
    (hs : 0 < s) (ht : 0 < t) (hv : memGet m s = some v) (hw : memGet m t = some w)
    (hzv : isQZero v) (hzw : isQZero w) :
    readPredCount isQZero 0 m [s,t] = 2 := by
  simp [readPredCount, sumList, hv, hw, hs, ht, hzv, hzw, b2n]

private theorem scan (S : Nat) (ops : List Inst) :
    ∀ {m f : Mem} {c cf : Nat} (out : List Nat) (seen : List QuadForm) (full cheap : List LinVec),
      runOps m c ops = some (f,cf) →
      (∀ a v, memGet m a = some v → ValidDeg v) → Known (fun _ => True) full m →
      Known (fun a => 0 < a ∧ a ≤ S) cheap m → Seen seen m →
      ∃ ff cc : List LinVec, full ⊆ ff ∧ cheap ⊆ cc ∧
      (∀ w ∈ collectEssMulWedges m ops out, w.1 ∈ ff ∧ w.2 ∈ ff ∧ w.1 ∈ cc ∧ w.2 ∈ cc) ∧
      (2 * ((collectEssMulWedges m ops out).length + (buildCreations m seen ops).length) + ff.length + cc.length ≤
        sumList (fun i => countGt 0 (instSrcs i)) ops + traceMulQZero S m ops + full.length + cheap.length) ∧
      (Pure m → (2 * ((collectEssMulWedges m ops out).length + (buildCreations m seen ops).length) + ff.length + cc.length <
        sumList (fun i => countGt 0 (instSrcs i)) ops + traceMulQZero S m ops + full.length + cheap.length) ∨
        ff.length + cc.length ≤ traceNonMulQZero 0 m ops + traceMulQZero S m ops + full.length + cheap.length) := by
  induction ops with
  | nil =>
    intro m f c cf out seen full cheap _ _ _ _ _
    exact ⟨full, cheap, fun _ h => h, fun _ h => h, by simp [collectEssMulWedges],
      by simp [collectEssMulWedges, buildCreations, sumList, traceMulQZero],
      by intro _; exact Or.inr (by simp [traceNonMulQZero, traceMulQZero])⟩
  | cons inst rest ih =>
    intro m f c cf out seen full cheap hr hvd hf hc hseen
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
        have hf' := write hf (ks' := full) (d := d) (fun _ h => h) (hf s v trivial hm)
        have hseen' : Seen seen (memSet m d v) := write_prop hseen (hseen _ _ hm)
        by_cases hz : isQZero v ∧ lOfPoly v ≠ vZero
        · have hc' := write_cheap (d := d) (v := v) hc
          have hlen := recordCheap_length S d v cheap
          obtain ⟨ff, cc, hfsub, hcsub, hmem, hcost, hcharge⟩ := ih out seen _ _ hr hvd' hf' hc' hseen'
          refine ⟨ff, cc, hfsub, (recordCheap_subset S d v cheap).trans hcsub, ?_, ?_, ?_⟩
          · simpa only [collectEssMulWedges, hs0] using hmem
          · simp only [collectEssMulWedges, buildCreations, traceMulQZero, isMulInst, hs0, sumList_cons, hreads, Bool.false_eq_true, ite_false, Nat.zero_add]
            omega
          · intro hp
            have hstep := hcharge (write_prop hp (hp _ _ hm))
            simp only [collectEssMulWedges, buildCreations, traceMulQZero, traceNonMulQZero, isMulInst, hs0, sumList_cons, hreads, Bool.false_eq_true, ite_false, Nat.zero_add]
            have hread : readPredCount isQZero 0 m (instSrcs (.copy d s)) = 1 := by
              simp [instSrcs, readPredCount, sumList, hm, hz.1, show s ≠ 0 by omega, b2n]
            omega
        · have hc' := write hc (ks' := cheap) (d := d) (v := v) (fun _ h => h) (fun a b => False.elim (hz ⟨a,b⟩))
          obtain ⟨ff, cc, hfsub, hcsub, hmem, hcost, _⟩ := ih out seen _ _ hr hvd' hf' hc' hseen'
          refine ⟨ff, cc, hfsub, hcsub, ?_, ?_, ?_⟩
          · simpa only [collectEssMulWedges, hs0] using hmem
          · simp only [collectEssMulWedges, buildCreations, traceMulQZero, isMulInst, hs0, sumList_cons, hreads, Bool.false_eq_true, ite_false, Nat.zero_add]; omega
          · intro _
            apply Or.inl
            simp only [collectEssMulWedges, buildCreations, traceMulQZero, isMulInst, hs0, sumList_cons, hreads, Bool.false_eq_true, ite_false, Nat.zero_add]; omega
      | mul d s t =>
        have hspos := (hsrc s (by simp [instSrcs])).1
        have htpos := (hsrc t (by simp [instSrcs])).1
        have hreads := pair_reads s t hspos htpos
        obtain ⟨v1, v2, p, hm1, hm2, hp, rfl⟩ := stepInst_mul_inv hs
        obtain ⟨_, hl, hq, hq0⟩ := polyMulChecked_props (hvd s v1 hm1) (hvd t v2 hm2) hp
        have hf' := write hf (ks' := full) (d := d) (v := p) (fun _ h => h) (fun _ hn => False.elim (hn hl))
        have hc' := write hc (ks' := cheap) (d := d) (v := p) (fun _ h => h) (fun _ hn => False.elim (hn hl))
        have hseen' : Seen seen (memSet m d p) := write_prop hseen (by
          intro h
          exact False.elim (h (by rw [hq]; exact imDimLe_wedge _ _)))
        obtain ⟨ff, cc, hfsub, hcsub, hmem, hcost, hcharge⟩ := ih out seen _ _ hr hvd' hf' hc' hseen'
        simp only [collectEssMulWedges, buildCreations, traceMulQZero, traceNonMulQZero, isMulInst, hs0, hm1, hm2, memGet_memSet_eq,
          sumList_cons, show countGt 0 (instSrcs (.mul d s t)) = 2 from hreads, ite_true]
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
          refine ⟨ff, extra ++ cc, hfsub, hcsub.trans hold, ?_, ?_, ?_⟩
          · intro w hm
            rcases List.mem_cons.mp hm with rfl | h
            · exact ⟨hfsub (hf _ _ trivial hm1 hq1 hl1), hfsub (hf _ _ trivial hm2 hq2 hl2), h1, h2⟩
            · obtain ⟨a,b,c,d⟩ := hmem _ h; exact ⟨a,b,hold c,hold d⟩
          · simp only [List.length_cons, List.length_append]; omega
          · intro hp
            have hh := hcharge (write_prop hp (Or.inr hl))
            simp only [List.length_cons, List.length_append]
            omega
        · refine ⟨ff, cc, hfsub, hcsub, hmem, by omega, ?_⟩
          intro hp
          have hh := hcharge (write_prop hp (Or.inr hl))
          omega

      | add d s t =>
        have hspos := (hsrc s (by simp [instSrcs])).1
        have htpos := (hsrc t (by simp [instSrcs])).1
        have hreads := pair_reads s t hspos htpos
        obtain ⟨v1,v2,hm1,hm2,rfl⟩ := stepInst_add_inv hs
        let p := polyAdd v1 v2
        have hq : qOfPoly p = qAdd (qOfPoly v1) (qOfPoly v2) := qOfPoly_polyAdd _ _
        have hl : lOfPoly p = vAdd (lOfPoly v1) (lOfPoly v2) := lOfPoly_polyAdd _ _
        simp only [collectEssMulWedges, buildCreations, traceMulQZero, traceNonMulQZero, isMulInst, hs0,
          hm1, hm2, memGet_memSet_eq, sumList_cons, show countGt 0 (instSrcs (.add d s t)) = 2 from hreads, Bool.false_eq_true, ite_false, Nat.zero_add]
        by_cases hn : isH3 (qOfPoly p) ∧ qOfPoly p ∉ seen
        · have hz := isH3_ne_zero hn.1
          have hf' := write hf (ks' := full) (d := d) (v := p) (fun _ h => h) (fun hz' => False.elim (hz hz'))
          have hc' := write hc (ks' := cheap) (d := d) (v := p) (fun _ h => h) (fun hz' => False.elim (hz hz'))
          have hseen' : Seen (seen ++ [qOfPoly p]) (memSet m d p) :=
            write_prop (fun a v h hh => List.mem_append_left _ (hseen a v h hh))
              (fun _ => List.mem_append_right _ (List.Mem.head _))
          obtain ⟨ff, cc, hfsub, hcsub, hmem, hcost, hcharge⟩ := ih out _ _ _ hr hvd' hf' hc' hseen'
          simp only [show decide (isH3 (qOfPoly (polyAdd v1 v2)) ∧ qOfPoly (polyAdd v1 v2) ∉ seen) = true from decide_eq_true hn, ite_true, List.length_cons]
          refine ⟨ff, cc, hfsub, hcsub, hmem, by dsimp only [p] at hcost; omega, ?_⟩
          intro hp
          have hp' : Pure (memSet m d p) := write_prop hp (Or.inr
            (pure_new hq hl (hp _ _ hm1) (hp _ _ hm2) seen (hseen _ _ hm1) (hseen _ _ hm2) hn))
          have he := hcharge hp'
          dsimp only [p] at he
          rcases he with he | he <;> omega
        · have hseen' : Seen seen (memSet m d p) := write_prop hseen
            (fun hh => Classical.byContradiction (fun h => hn ⟨hh,h⟩))
          simp only [show decide (isH3 (qOfPoly (polyAdd v1 v2)) ∧ qOfPoly (polyAdd v1 v2) ∉ seen) = false from decide_eq_false hn, Bool.false_eq_true, ite_false]
          by_cases hz : isQZero p ∧ lOfPoly p ≠ vZero
          · have hf' := write hf (ks' := lOfPoly p :: full) (d := d) (v := p) (sub_cons _ _) (fun _ _ => List.Mem.head _)
            have hc' := write_cheap (d := d) (v := p) hc
            have hlen := recordCheap_length S d p cheap
            obtain ⟨ff, cc, hfsub, hcsub, hmem, hcost, hcharge⟩ := ih out seen _ _ hr hvd' hf' hc' hseen'
            refine ⟨ff, cc, (sub_cons _ _).trans hfsub, (recordCheap_subset S d p cheap).trans hcsub, hmem, ?_, ?_⟩
            · simp only [List.length_cons] at hcost; omega
            · intro hp
              obtain ⟨ha,hb⟩ := becomes_linear hq hl (hp _ _ hm1) (hp _ _ hm2) hz.1 hz.2
              have hread := read_pair_zero hspos htpos hm1 hm2 ha hb
              change readPredCount isQZero 0 m (instSrcs (.add d s t)) = 2 at hread
              have he := hcharge (write_prop hp (Or.inl hz.1))
              simp only [List.length_cons] at he
              rcases he with he | he <;> omega
          · have hf' := write hf (ks' := full) (d := d) (v := p) (fun _ h => h)
              (fun a b => False.elim (hz ⟨a,b⟩))
            have hc' := write hc (ks' := cheap) (d := d) (v := p) (fun _ h => h)
              (fun a b => False.elim (hz ⟨a,b⟩))
            obtain ⟨ff, cc, hfsub, hcsub, hmem, hcost, _⟩ := ih out seen _ _ hr hvd' hf' hc' hseen'
            exact ⟨ff, cc, hfsub, hcsub, hmem, by omega, fun _ => Or.inl (by omega)⟩
      | sub d s t =>
        have hspos := (hsrc s (by simp [instSrcs])).1
        have htpos := (hsrc t (by simp [instSrcs])).1
        have hreads := pair_reads s t hspos htpos
        obtain ⟨v1,v2,hm1,hm2,rfl⟩ := stepInst_sub_inv hs
        let p := polySub v1 v2
        have hq : qOfPoly p = qAdd (qOfPoly v1) (qOfPoly v2) := qOfPoly_polySub _ _
        have hl : lOfPoly p = vAdd (lOfPoly v1) (lOfPoly v2) := lOfPoly_polySub _ _
        simp only [collectEssMulWedges, buildCreations, traceMulQZero, traceNonMulQZero, isMulInst, hs0,
          hm1, hm2, memGet_memSet_eq, sumList_cons, show countGt 0 (instSrcs (.sub d s t)) = 2 from hreads, Bool.false_eq_true, ite_false, Nat.zero_add]
        by_cases hn : isH3 (qOfPoly p) ∧ qOfPoly p ∉ seen
        · have hz := isH3_ne_zero hn.1
          have hf' := write hf (ks' := full) (d := d) (v := p) (fun _ h => h) (fun hz' => False.elim (hz hz'))
          have hc' := write hc (ks' := cheap) (d := d) (v := p) (fun _ h => h) (fun hz' => False.elim (hz hz'))
          have hseen' : Seen (seen ++ [qOfPoly p]) (memSet m d p) :=
            write_prop (fun a v h hh => List.mem_append_left _ (hseen a v h hh))
              (fun _ => List.mem_append_right _ (List.Mem.head _))
          obtain ⟨ff, cc, hfsub, hcsub, hmem, hcost, hcharge⟩ := ih out _ _ _ hr hvd' hf' hc' hseen'
          simp only [show decide (isH3 (qOfPoly (polySub v1 v2)) ∧ qOfPoly (polySub v1 v2) ∉ seen) = true from decide_eq_true hn, ite_true, List.length_cons]
          refine ⟨ff, cc, hfsub, hcsub, hmem, by dsimp only [p] at hcost; omega, ?_⟩
          intro hp
          have hp' : Pure (memSet m d p) := write_prop hp (Or.inr
            (pure_new hq hl (hp _ _ hm1) (hp _ _ hm2) seen (hseen _ _ hm1) (hseen _ _ hm2) hn))
          have he := hcharge hp'
          dsimp only [p] at he
          rcases he with he | he <;> omega
        · have hseen' : Seen seen (memSet m d p) := write_prop hseen
            (fun hh => Classical.byContradiction (fun h => hn ⟨hh,h⟩))
          simp only [show decide (isH3 (qOfPoly (polySub v1 v2)) ∧ qOfPoly (polySub v1 v2) ∉ seen) = false from decide_eq_false hn, Bool.false_eq_true, ite_false]
          by_cases hz : isQZero p ∧ lOfPoly p ≠ vZero
          · have hf' := write hf (ks' := lOfPoly p :: full) (d := d) (v := p) (sub_cons _ _) (fun _ _ => List.Mem.head _)
            have hc' := write_cheap (d := d) (v := p) hc
            have hlen := recordCheap_length S d p cheap
            obtain ⟨ff, cc, hfsub, hcsub, hmem, hcost, hcharge⟩ := ih out seen _ _ hr hvd' hf' hc' hseen'
            refine ⟨ff, cc, (sub_cons _ _).trans hfsub, (recordCheap_subset S d p cheap).trans hcsub, hmem, ?_, ?_⟩
            · simp only [List.length_cons] at hcost; omega
            · intro hp
              obtain ⟨ha,hb⟩ := becomes_linear hq hl (hp _ _ hm1) (hp _ _ hm2) hz.1 hz.2
              have hread := read_pair_zero hspos htpos hm1 hm2 ha hb
              change readPredCount isQZero 0 m (instSrcs (.sub d s t)) = 2 at hread
              have he := hcharge (write_prop hp (Or.inl hz.1))
              simp only [List.length_cons] at he
              rcases he with he | he <;> omega
          · have hf' := write hf (ks' := full) (d := d) (v := p) (fun _ h => h)
              (fun a b => False.elim (hz ⟨a,b⟩))
            have hc' := write hc (ks' := cheap) (d := d) (v := p) (fun _ h => h)
              (fun a b => False.elim (hz ⟨a,b⟩))
            obtain ⟨ff, cc, hfsub, hcsub, hmem, hcost, _⟩ := ih out seen _ _ hr hvd' hf' hc' hseen'
            exact ⟨ff, cc, hfsub, hcsub, hmem, by omega, fun _ => Or.inl (by omega)⟩

/-- Scan operand arrivals in full memory and in cells 1 through S.
    A product uses the two operands present in the same pre-write state.
    An essential source above S contributes its own charged read to the cheap cover.
    If there is no spare read in the combined cover, every linear arrival is paid
    by a quadratic-zero read. The first mixed write would leave a spare read. -/
theorem covers (S : Nat) (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedges m p.ops p.outputs
    ∃ full cheap : List LinVec, (∀ w ∈ ws, w.1 ∈ full ∧ w.2 ∈ full) ∧
      (∀ w ∈ ws, w.1 ∈ cheap ∧ w.2 ∈ cheap) ∧
      (2 * (ws.length + (buildCreations m [] p.ops).length) + full.length + cheap.length ≤
        opsReadsAbove 0 p + traceMulQZero S m p.ops + 32 + S) ∧
      (2 * (ws.length + (buildCreations m [] p.ops).length) + full.length + cheap.length <
        opsReadsAbove 0 p + traceMulQZero S m p.ops + 32 + S ∨
        full.length + cheap.length ≤ traceNonMulQZero 0 m p.ops + traceMulQZero S m p.ops + 32 + S) := by
  let m := List.zip p.inputs (symbolicInputs 4)
  let full := (symbolicInputs 4).map lOfPoly
  let cheap := (List.range S).map (fun i => lOfPoly ((memGet m (i+1)).getD []))
  have hf : Known (fun _ => True) full m := by
    intro a v _ hm _ _
    exact List.mem_map.mpr ⟨v, memGet_zip_mem hm, rfl⟩
  have hc : Known (fun a => 0 < a ∧ a ≤ S) cheap m := by
    intro a v ha hm _ _
    obtain ⟨_,_⟩ := ha
    exact List.mem_map.mpr ⟨a-1, List.mem_range.mpr (by omega), by rw [show a-1+1 = a by omega, hm]; rfl⟩
  have hseen : Seen [] m := by
    intro a v hm hh
    exact False.elim (isH3_ne_zero hh (initMem_validDeg_and_qZero p.inputs a v hm).2)
  have hp : Pure m := fun a v hm => Or.inl (initMem_validDeg_and_qZero p.inputs a v hm).2
  obtain ⟨ff, cc, _, _, hmem, hcost, hcharge⟩ := scan S p.ops p.outputs [] full cheap hr
    (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1) hf hc hseen
  refine ⟨ff, cc, fun w h => ⟨(hmem w h).1, (hmem w h).2.1⟩, fun w h => (hmem w h).2.2, ?_⟩
  simpa only [opsReadsAbove, show full.length = 32 from rfl, show cheap.length = S by simp [cheap]] using And.intro hcost (hcharge hp)

private theorem pairPayment {m : Mem} {s t : Nat} {v w z : Poly}
    (hs : 0 < s) (ht : 0 < t) (hm : memGet m s = some v) (hn : memGet m t = some w)
    (hq : qOfPoly z = qAdd (qOfPoly v) (qOfPoly w))
    (hl : lOfPoly z = vAdd (lOfPoly v) (lOfPoly w))
    (hz : isQZero z) (hne : lOfPoly z ≠ vZero) :
    2 ≤ readPredCount isQZero 0 m [s,t] + 2 * readPredCount isQNonZero 1 m [s,t] := by
  by_cases hv : isQZero v
  · have hw : isQZero w := by
      unfold isQZero at *
      simpa [hv, zero_qadd] using hq.symm.trans hz
    rw [read_pair_zero hs ht hm hn hv hw]
    omega
  · have hw : ¬ isQZero w := by
      intro hw
      apply hv
      change qOfPoly v = qZero
      simpa [show qOfPoly w = qZero from hw, qadd_zero] using hq.symm.trans hz
    have hd : s ≠ t := by
      intro h
      subst t
      rw [hm] at hn
      cases Option.some.inj hn
      apply hne
      rw [hl]
      funext u
      exact bxor_self _
    have hgt : s > 1 ∨ t > 1 := by omega
    simp only [readPredCount, sumList_cons, sumList_nil, hm, hn, Nat.add_zero]
    rcases hgt with h | h
    · rw [b2n_decide_pos (show s > 1 ∧ isQNonZero v from ⟨h,hv⟩)]
      omega
    · rw [b2n_decide_pos (show t > 1 ∧ isQNonZero w from ⟨h,hw⟩)]
      omega

private theorem combinedScan (S : Nat) (ops : List Inst) :
    ∀ {m f : Mem} {c cf : Nat} (out : List Nat) (full cheap : List LinVec),
      runOps m c ops = some (f,cf) →
      (∀ a v, memGet m a = some v → ValidDeg v) → Known (fun _ => True) full m →
      Known (fun a => 0 < a ∧ a ≤ S) cheap m →
      ∃ ff cc : List LinVec, full ⊆ ff ∧ cheap ⊆ cc ∧
      (∀ w ∈ collectEssMulWedgesExact m ops out, w.1 ∈ ff ∧ w.2 ∈ ff ∧ w.1 ∈ cc ∧ w.2 ∈ cc) ∧
      ff.length + cc.length ≤ traceNonMulQZero 0 m ops + traceMulQZero S m ops +
        full.length + cheap.length + 2 * cancellationReads m ops := by
  induction ops with
  | nil =>
    intro m f c cf out full cheap _ _ _ _
    exact ⟨full, cheap, fun _ h => h, fun _ h => h, by simp [collectEssMulWedgesExact],
      by simp [traceNonMulQZero, traceMulQZero, cancellationReads]⟩
  | cons inst rest ih =>
    intro m f c cf out full cheap hr hvd hf hc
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
        have hp : 0 < s := (hsrc s (by simp [instSrcs])).1
        obtain ⟨v, hm, rfl⟩ := stepInst_copy_inv hs
        have hf' := write hf (ks' := full) (d := d) (fun _ h => h) (hf s v trivial hm)
        simp only [collectEssMulWedgesExact, traceMulQZero, traceNonMulQZero, cancellationReads,
          isMulInst, hs0, Bool.false_eq_true, ite_false, Nat.zero_add]
        by_cases hz : isQZero v ∧ lOfPoly v ≠ vZero
        · obtain ⟨ff, cc, hfsub, hcsub, hmem, hcost⟩ := ih out full _ hr hvd' hf' (write_cheap (d := d) (v := v) hc)
          have hlen := recordCheap_length S d v cheap
          have hread : readPredCount isQZero 0 m (instSrcs (.copy d s)) = 1 := by
            simp [instSrcs, readPredCount, sumList, hm, hp, hz.1, b2n]
          exact ⟨ff, cc, hfsub, (recordCheap_subset S d v cheap).trans hcsub, hmem, by omega⟩
        · have hc' := write hc (ks' := cheap) (d := d) (v := v) (fun _ h => h)
            (fun a b => False.elim (hz ⟨a,b⟩))
          obtain ⟨ff, cc, hfsub, hcsub, hmem, hcost⟩ := ih out full cheap hr hvd' hf' hc'
          exact ⟨ff, cc, hfsub, hcsub, hmem, by omega⟩
      | mul d s t =>
        have hspos := (hsrc s (by simp [instSrcs])).1
        have htpos := (hsrc t (by simp [instSrcs])).1
        have hreads := pair_reads s t hspos htpos
        obtain ⟨v1, v2, p, hm1, hm2, hp, rfl⟩ := stepInst_mul_inv hs
        obtain ⟨_, hl, hq, hq0⟩ := polyMulChecked_props (hvd s v1 hm1) (hvd t v2 hm2) hp
        have hf' := write hf (ks' := full) (d := d) (v := p) (fun _ h => h) (fun _ hn => False.elim (hn hl))
        have hc' := write hc (ks' := cheap) (d := d) (v := p) (fun _ h => h) (fun _ hn => False.elim (hn hl))
        obtain ⟨ff, cc, hfsub, hcsub, hmem, hcost⟩ := ih out _ _ hr hvd' hf' hc'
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
          refine ⟨ff, extra ++ cc, hfsub, hcsub.trans hold, ?_, ?_⟩
          · intro w hm
            rcases List.mem_cons.mp hm with rfl | h
            · exact ⟨hfsub (hf _ _ trivial hm1 hq1 hl1), hfsub (hf _ _ trivial hm2 hq2 hl2), h1, h2⟩
            · obtain ⟨a,b,c,d⟩ := hmem _ h; exact ⟨a,b,hold c,hold d⟩
          · simp only [List.length_cons, List.length_append]; omega
        · exact ⟨ff, cc, hfsub, hcsub, hmem, by omega⟩
      | add d s t | sub d s t =>
        have hp : 0 < s := (hsrc s (by simp [instSrcs])).1
        have ht : 0 < t := (hsrc t (by simp [instSrcs])).1
        obtain ⟨v,w,hm,hn,rfl⟩ := by first | exact stepInst_add_inv hs | exact stepInst_sub_inv hs
        first
        | let z := polyAdd v w
          change runOps (memSet m d z) c' rest = some (f,cf) at hr
        | let z := polySub v w
          change runOps (memSet m d z) c' rest = some (f,cf) at hr
        have hq : qOfPoly z = qAdd (qOfPoly v) (qOfPoly w) := by
          first | exact qOfPoly_polyAdd v w | exact qOfPoly_polySub v w
        have hl : lOfPoly z = vAdd (lOfPoly v) (lOfPoly w) := by
          first | exact lOfPoly_polyAdd v w | exact lOfPoly_polySub v w
        change ∀ a p, memGet (memSet m d z) a = some p → ValidDeg p at hvd'
        simp only [collectEssMulWedgesExact, traceMulQZero, traceNonMulQZero, cancellationReads,
          isMulInst, hs0, instSrcs, memGet_memSet_eq, Option.map_some, Option.getD_some,
          Bool.false_eq_true, ite_false, Nat.zero_add, decide_eq_true_eq]
        by_cases hz : isQZero z ∧ lOfPoly z ≠ vZero
        · have hf' := write hf (ks' := lOfPoly z :: full) (d := d) (v := z)
            (sub_cons _ _) (fun _ _ => List.Mem.head _)
          have hc' := write_cheap (d := d) (v := z) hc
          have hlen := recordCheap_length S d z cheap
          have hpay := pairPayment hp ht hm hn hq hl hz.1 hz.2
          obtain ⟨ff, cc, hfsub, hcsub, hmem, hcost⟩ := ih out _ _ hr hvd' hf' hc'
          refine ⟨ff, cc, (sub_cons _ _).trans hfsub, (recordCheap_subset S d z cheap).trans hcsub, hmem, ?_⟩
          simp only [List.length_cons] at hcost
          obtain ⟨hzq,_⟩ := hz
          dsimp only [z] at hzq hcost hpay hlen
          rw [if_pos hzq]
          omega
        · have hf' := write hf (ks' := full) (d := d) (v := z) (fun _ h => h)
            (fun a b => False.elim (hz ⟨a,b⟩))
          have hc' := write hc (ks' := cheap) (d := d) (v := z) (fun _ h => h)
            (fun a b => False.elim (hz ⟨a,b⟩))
          obtain ⟨ff, cc, hfsub, hcsub, hmem, hcost⟩ := ih out _ _ hr hvd' hf' hc'
          exact ⟨ff, cc, hfsub, hcsub, hmem, by dsimp only [z] at hcost; omega⟩

/-- Charge a direction shared by the full and cheap covers to both sources of
    its creation. A quadratic cancellation can borrow from its reserved reads. -/
theorem combined_cover (S : Nat) (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    ∃ full cheap : List LinVec, (∀ w ∈ ws, w.1 ∈ full ∧ w.2 ∈ full) ∧
      (∀ w ∈ ws, w.1 ∈ cheap ∧ w.2 ∈ cheap) ∧
      full.length + cheap.length ≤ traceNonMulQZero 0 m p.ops +
        traceMulQZero S m p.ops + 32 + S + 2 * cancellationReads m p.ops := by
  let m := List.zip p.inputs (symbolicInputs 4)
  let full := (symbolicInputs 4).map lOfPoly
  let cheap := (List.range S).map (fun i => lOfPoly ((memGet m (i+1)).getD []))
  have hf : Known (fun _ => True) full m := by
    intro a v _ hm _ _
    exact List.mem_map.mpr ⟨v, memGet_zip_mem hm, rfl⟩
  have hc : Known (fun a => 0 < a ∧ a ≤ S) cheap m := by
    intro a v ha hm _ _
    exact List.mem_map.mpr ⟨a-1, List.mem_range.mpr (by omega), by rw [show a-1+1 = a by omega, hm]; rfl⟩
  obtain ⟨ff, cc, _, _, hmem, hcost⟩ := combinedScan S p.ops p.outputs full cheap hr
    (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1) hf hc
  refine ⟨ff, cc, fun w h => ⟨(hmem w h).1, (hmem w h).2.1⟩, fun w h => (hmem w h).2.2, ?_⟩
  simpa only [show full.length = 32 from rfl, show cheap.length = S by simp [cheap]] using hcost

open Matmul4x4.Proofs.CopyCharge

private theorem hallScan (S : Nat) (ops : List Inst) :
    ∀ {m f : Mem} {c cf : Nat} (out : List Nat) (cheap : List LinVec),
      runOps m c ops = some (f,cf) →
      (∀ a v, memGet m a = some v → ValidDeg v) →
      Known (fun a => 0 < a ∧ a ≤ S) cheap m →
      ∃ cc : List LinVec, cheap ⊆ cc ∧
        (∀ w ∈ collectEssMulWedgesExact m ops out, w.1 ∈ cc ∧ w.2 ∈ cc) ∧
        2 * cc.length + traceAddSubQZero m ops ≤
          2 * (cheap.length + traceMulQZero S m ops +
            traceNonMulQZero 0 m ops + cancellationReads m ops) := by
  induction ops with
  | nil =>
    intro m f c cf out cheap _ _ _
    exact ⟨cheap, fun _ h => h, by simp [collectEssMulWedgesExact],
      by simp [traceMulQZero, traceNonMulQZero, cancellationReads, traceAddSubQZero]⟩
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
        simp only [collectEssMulWedgesExact, traceMulQZero, traceNonMulQZero, cancellationReads, traceAddSubQZero, isAddSub,
          isMulInst, hs0, Bool.false_eq_true, ite_false, Nat.zero_add]
        by_cases hz : S < s ∧ isQZero v ∧ lOfPoly v ≠ vZero
        · obtain ⟨cc, hsub, hmem, hcost⟩ := ih out _ hr hvd' (write_cheap (d := d) (v := v) hc)
          have hlen := recordCheap_length S d v cheap
          have hread : readPredCount isQZero 0 m (instSrcs (.copy d s)) = 1 := by
            simp [instSrcs, readPredCount, sumList, hm, hz.2.1, hpos, b2n]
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
        simp only [collectEssMulWedgesExact, traceMulQZero, traceNonMulQZero, cancellationReads, traceAddSubQZero, isAddSub,
          isMulInst, Bool.false_eq_true, ite_false, hs0, hm1, hm2, memGet_memSet_eq, ite_true, Nat.zero_add]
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
        change ∀ a p, memGet (memSet m d z) a = some p → ValidDeg p at hvd'
        simp only [collectEssMulWedgesExact, traceMulQZero, traceNonMulQZero, cancellationReads,
          traceAddSubQZero, isAddSub, isMulInst, hs0, instSrcs, memGet_memSet_eq,
          Option.map_some, Option.getD_some, Bool.false_eq_true, ite_false, ite_true,
          Nat.zero_add, decide_eq_true_eq]
        by_cases hz : isQZero z ∧ lOfPoly z ≠ vZero
        · have hlen := recordCheap_length S d z cheap
          have hpay := pairPayment hp ht hu hv hq hl hz.1 hz.2
          obtain ⟨cc,hsub,hmem,hcost⟩ := ih out _ hr hvd' (write_cheap (d := d) (v := z) hc)
          have hzq := hz.1
          dsimp only [z] at hzq hcost hlen
          rw [ite_eq_left hzq]
          exact ⟨cc,(recordCheap_subset S d z cheap).trans hsub,hmem,by omega⟩
        · have hc' := write hc (d := d) (v := z) (fun _ h => h) (fun hq hl => False.elim (hz ⟨hq,hl⟩))
          obtain ⟨cc,hsub,hmem,hcost⟩ := ih out _ hr hvd' hc'
          exact ⟨cc,hsub,hmem,by dsimp only [z] at hcost; omega⟩

/-- Match first cheap operand directions to arrivals while reserving one token
    for every quadratic-zero ADD/SUB source occurrence. -/
theorem hall_cover (S : Nat) (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    ∃ cc : List LinVec, (∀ w ∈ ws, w.1 ∈ cc ∧ w.2 ∈ cc) ∧
      2 * cc.length + traceAddSubQZero m p.ops ≤
        2 * (S + traceMulQZero S m p.ops + traceNonMulQZero 0 m p.ops + cancellationReads m p.ops) := by
  let m := List.zip p.inputs (symbolicInputs 4)
  let cheap := (List.range S).map (fun i => lOfPoly ((memGet m (i+1)).getD []))
  have hc : Known (fun a => 0 < a ∧ a ≤ S) cheap m := by
    intro a v ha hm _ _
    exact List.mem_map.mpr ⟨a-1, List.mem_range.mpr (by omega), by rw [show a-1+1 = a by omega, hm]; rfl⟩
  obtain ⟨cc, _, hmem, hcost⟩ := hallScan S p.ops p.outputs cheap hr
    (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1) hc
  exact ⟨cc, hmem, by simpa only [show cheap.length = S by simp [cheap]] using hcost⟩

/-- The clean initial basis directions compete for the same source tokens as
    cheap exact-product arrivals. -/
theorem hall_bound (p : Program) {f : Mem} {cf : Nat} (hin : p.inputs.length = 32)
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    264 ≤ 2 * (traceMulQZero 4 m p.ops + traceNonMulQZero 0 m p.ops + cancellationReads m p.ops) +
      4 * ws.length := by
  obtain ⟨cc,hmem,hcost⟩ := hall_cover 4 p hr
  obtain ⟨clean,htouch,hfreq⟩ := CleanBasis.cover p hin hr hc cc hmem
  dsimp only at hcost htouch hfreq ⊢
  omega

end Matmul4x4.Proofs.CheapScan
end
