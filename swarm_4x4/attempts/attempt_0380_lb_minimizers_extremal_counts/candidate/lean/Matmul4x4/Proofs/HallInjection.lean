import Matmul4x4.Proofs.SmallProductTierCovers

namespace Matmul4x4.Proofs.HallInjection

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Classical
open Matmul4x4.Proofs.CopyCharge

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

private theorem read_pair_zero {m : Mem} {s t : Nat} {v w : Poly}
    (hs : 0 < s) (ht : 0 < t) (hv : memGet m s = some v) (hw : memGet m t = some w)
    (hzv : isQZero v) (hzw : isQZero w) :
    readPredCount isQZero 0 m [s,t] = 2 := by
  simp [readPredCount, sumList, hv, hw, hs, ht, hzv, hzw, b2n]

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


/-- One pure source and one quadratic source consume a linear read without
making a new linear direction available. -/
noncomputable def mixed : Mem → List Inst → Nat
  | _, [] => 0
  | m, i :: rest =>
    (if isAddSub i then if readPredCount isQZero 0 m (instSrcs i) = 1 then 1 else 0 else 0) +
      match stepInst m 0 i with
      | some (m', _) => mixed m' rest
      | none => 0

private theorem charge_le (r : Nat) : (if r = 1 then 1 else 0) ≤ r := by
  split <;> omega

private theorem source_count {m : Mem} {s t : Nat} {v w : Poly}
    (hs : 0 < s) (ht : 0 < t) (hm : memGet m s = some v) (hn : memGet m t = some w) :
    readPredCount isQZero 0 m [s,t] =
      (if isQZero v then 1 else 0) + (if isQZero w then 1 else 0) := by
  by_cases hv : isQZero v <;> by_cases hw : isQZero w <;>
    simp [readPredCount, sumList, hm, hn, hs, ht, hv, hw, b2n]

private theorem linear_no_mix {v w z : Poly}
    (hq : qOfPoly z = qAdd (qOfPoly v) (qOfPoly w)) (hz : isQZero z) :
    (if isQZero v then 1 else 0) + (if isQZero w then 1 else 0) ≠ (1 : Nat) := by
  by_cases hv : isQZero v <;> by_cases hw : isQZero w
  · simp [hv,hw]
  · exact False.elim (hw (by simpa [isQZero, show qOfPoly v = qZero from hv, zero_qadd] using hq.symm.trans hz))
  · exact False.elim (hv (by simpa [isQZero, show qOfPoly w = qZero from hw, qadd_zero] using hq.symm.trans hz))
  · simp [hv,hw]

private theorem pure_of_no_mix {v w z : Poly}
    (hq : qOfPoly z = qAdd (qOfPoly v) (qOfPoly w))
    (hl : lOfPoly z = vAdd (lOfPoly v) (lOfPoly w))
    (hv : isQZero v ∨ lOfPoly v = vZero) (hw : isQZero w ∨ lOfPoly w = vZero)
    (hn : (if isQZero v then 1 else 0) + (if isQZero w then 1 else 0) ≠ (1 : Nat)) :
    isQZero z ∨ lOfPoly z = vZero := by
  by_cases ha : isQZero v <;> by_cases hb : isQZero w
  · exact Or.inl (by simpa [isQZero, (show qOfPoly v = qZero from ha),
      (show qOfPoly w = qZero from hb), qadd_zero] using hq)
  · simp [ha,hb] at hn
  · simp [ha,hb] at hn
  · exact Or.inr (by rw [hl, hv.resolve_left ha, hw.resolve_left hb, vadd_zero])
private theorem hallScan (S : Nat) (ops : List Inst) :
    ∀ {m f : Mem} {c cf : Nat} (out : List Nat) (cheap : List LinVec),
      runOps m c ops = some (f,cf) →
      (∀ a v, memGet m a = some v → ValidDeg v) →
      Known (fun a => 0 < a ∧ a ≤ S) cheap m →
      ∃ cc : List LinVec, cheap ⊆ cc ∧
        (∀ w ∈ collectEssMulWedgesExact m ops out, w.1 ∈ cc ∧ w.2 ∈ cc) ∧
        (2 * cc.length + traceAddSubQZero m ops + mixed m ops ≤
          2 * (cheap.length + traceMulQZero S m ops +
            traceNonMulQZero 0 m ops + cancellationReads m ops)) ∧
        (Pure m → mixed m ops = 0 →
          2 * cc.length + traceAddSubQZero m ops ≤
            2 * (cheap.length + traceMulQZero S m ops + traceNonMulQZero 0 m ops)) := by
  induction ops with
  | nil =>
    intro m f c cf out cheap _ _ _
    exact ⟨cheap, fun _ h => h, by simp [collectEssMulWedgesExact],
      by simp [traceMulQZero, traceNonMulQZero, cancellationReads, traceAddSubQZero, mixed]⟩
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
        simp only [collectEssMulWedgesExact, traceMulQZero, traceNonMulQZero, cancellationReads, traceAddSubQZero, mixed, isAddSub,
          isMulInst, hs0, Bool.false_eq_true, ite_false, Nat.zero_add]
        by_cases hz : S < s ∧ isQZero v ∧ lOfPoly v ≠ vZero
        · obtain ⟨cc, hsub, hmem, hcost, hpure⟩ := ih out _ hr hvd' (write_cheap (d := d) (v := v) hc)
          have hlen := recordCheap_length S d v cheap
          have hread : readPredCount isQZero 0 m (instSrcs (.copy d s)) = 1 := by
            simp [instSrcs, readPredCount, sumList, hm, hz.2.1, hpos, b2n]
          refine ⟨cc, (recordCheap_subset S d v cheap).trans hsub, hmem, by omega, ?_⟩
          intro h hmixed
          have hh := hpure (write_prop h (h _ _ hm)) hmixed
          omega
        · have hc' := write hc (ks' := cheap) (d := d) (v := v) (fun _ h => h) (by
            intro hq hl
            exact hc s v ⟨hpos, by exact Classical.byContradiction (fun h => hz ⟨by omega,hq,hl⟩)⟩ hm hq hl)
          obtain ⟨cc, hsub, hmem, hcost, hpure⟩ := ih out _ hr hvd' hc'
          refine ⟨cc, hsub, hmem, by omega, ?_⟩
          intro h hmixed
          have hh := hpure (write_prop h (h _ _ hm)) hmixed
          omega
      | mul d s t =>
        have hspos := (hsrc s (by simp [instSrcs])).1
        have htpos := (hsrc t (by simp [instSrcs])).1
        obtain ⟨v1, v2, p, hm1, hm2, hp, rfl⟩ := stepInst_mul_inv hs
        obtain ⟨_, hl, hq, hq0⟩ := polyMulChecked_props (hvd s v1 hm1) (hvd t v2 hm2) hp
        have hc' := write hc (ks' := cheap) (d := d) (v := p) (fun _ h => h) (fun _ hn => False.elim (hn hl))
        obtain ⟨cc, hcsub, hmem, hcost, hpure⟩ := ih out _ hr hvd' hc'
        simp only [collectEssMulWedgesExact, traceMulQZero, traceNonMulQZero, cancellationReads, traceAddSubQZero, mixed, isAddSub,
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
          refine ⟨extra ++ cc, hcsub.trans hold, ?_, ?_, ?_⟩
          · intro w hm
            rcases List.mem_cons.mp hm with rfl | h
            · exact ⟨h1,h2⟩
            · exact ⟨hold (hmem _ h).1, hold (hmem _ h).2⟩
          · simp only [List.length_append]
            omega
          · intro h hmixed
            have hh := hpure (write_prop h (Or.inr hl)) hmixed
            simp only [List.length_append]
            omega
        · refine ⟨cc, hcsub, hmem, by omega, ?_⟩
          intro h hmixed
          have hh := hpure (write_prop h (Or.inr hl)) hmixed
          omega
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
          traceAddSubQZero, mixed, isAddSub, isMulInst, hs0, memGet_memSet_eq,
          Option.map_some, Option.getD_some, Bool.false_eq_true, ite_false, ite_true,
          Nat.zero_add, decide_eq_true_eq]
        first
        | rw [show instSrcs (.add d s t) = [s,t] from rfl]
        | rw [show instSrcs (.sub d s t) = [s,t] from rfl]
        have hreads := source_count hp ht hu hv
        have hcharge := charge_le (readPredCount isQZero 0 m [s,t])
        by_cases hz : isQZero z ∧ lOfPoly z ≠ vZero
        · have hlen := recordCheap_length S d z cheap
          have hpay := pairPayment hp ht hu hv hq hl hz.1 hz.2
          obtain ⟨cc,hsub,hmem,hcost,hpure⟩ := ih out _ hr hvd' (write_cheap (d := d) (v := z) hc)
          have hzq := hz.1
          dsimp only [z] at hzq hcost hlen
          rw [ite_eq_left hzq]
          have hno : readPredCount isQZero 0 m [s,t] ≠ 1 := hreads ▸ linear_no_mix hq hz.1
          simp only [ite_eq_right hno, Nat.zero_add]
          refine ⟨cc,(recordCheap_subset S d z cheap).trans hsub,hmem,by omega,?_⟩
          intro h hmixed
          have hh := hpure (write_prop h (Or.inl hz.1)) hmixed
          obtain ⟨hzu,hzv⟩ := becomes_linear hq hl (h _ _ hu) (h _ _ hv) hz.1 hz.2
          have htwo := read_pair_zero hp ht hu hv hzu hzv
          dsimp only [z] at hh
          omega
        · have hc' := write hc (d := d) (v := z) (fun _ h => h) (fun hq hl => False.elim (hz ⟨hq,hl⟩))
          obtain ⟨cc,hsub,hmem,hcost,hpure⟩ := ih out _ hr hvd' hc'
          refine ⟨cc,hsub,hmem,by dsimp only [z] at hcost; omega,?_⟩
          intro h hmixed
          have hno : readPredCount isQZero 0 m [s,t] ≠ 1 := by
            intro he
            simp [he] at hmixed
          have hp' := pure_of_no_mix hq hl (h _ _ hu) (h _ _ hv) (hreads ▸ hno)
          have htail : mixed (memSet m d z) rest = 0 := by
            simpa only [ite_eq_right hno, Nat.zero_add] using hmixed
          have hh := hpure (write_prop h hp') htail
          dsimp only [z] at hh
          omega

/-- Match first cheap operand directions to arrivals while reserving one token
    for every quadratic-zero ADD/SUB source occurrence. -/
theorem hall_cover (S : Nat) (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    ∃ cc : List LinVec, (∀ w ∈ ws, w.1 ∈ cc ∧ w.2 ∈ cc) ∧
      (2 * cc.length + traceAddSubQZero m p.ops + mixed m p.ops ≤
        2 * (S + traceMulQZero S m p.ops + traceNonMulQZero 0 m p.ops + cancellationReads m p.ops)) ∧
      (mixed m p.ops = 0 → 2 * cc.length + traceAddSubQZero m p.ops ≤
        2 * (S + traceMulQZero S m p.ops + traceNonMulQZero 0 m p.ops)) := by
  let m := List.zip p.inputs (symbolicInputs 4)
  let cheap := (List.range S).map (fun i => lOfPoly ((memGet m (i+1)).getD []))
  have hc : Known (fun a => 0 < a ∧ a ≤ S) cheap m := by
    intro a v ha hm _ _
    exact List.mem_map.mpr ⟨a-1, List.mem_range.mpr (by omega), by rw [show a-1+1 = a by omega, hm]; rfl⟩
  obtain ⟨cc, _, hmem, hcost, hpure⟩ := hallScan S p.ops p.outputs cheap hr
    (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1) hc
  have hp : Pure m := fun a v hm => Or.inl (initMem_validDeg_and_qZero p.inputs a v hm).2
  exact ⟨cc, hmem, by simpa only [show cheap.length = S by simp [cheap]] using And.intro hcost (hpure hp)⟩


/-- The exact operand count and the clean-basis frequency bound constrain
the same trace. At zero mixed slack we can omit cancellation supplies. -/
theorem program_budget (S : Nat) (p : Program) (hv : ValidMatmul4x4 p) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    let D := SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd
    let N := S + traceMulQZero S m p.ops + traceNonMulQZero 0 m p.ops
    let e := cancellationReads m p.ops
    ∃ clean : Nat,
      480 + 5*clean ≤ 4*D+8*ws.length ∧
      ((ws.length ≤ 38 ∨ 4*ws.length < 152+3*clean+(clean+3)/4) →
        485+5*clean ≤ 4*D+8*ws.length) ∧
      32+2*D+mixed m p.ops ≤ clean+2*(N+e) ∧
      (mixed m p.ops = 0 → 32+2*D ≤ clean+2*N) := by
  obtain ⟨hin, _, _, _, _, hr, hc⟩ := unpack_valid p hv
  obtain ⟨cc, hcover, hbudget, hzero⟩ := hall_cover S p hr
  obtain ⟨clean, hnd, htouch, hfreq⟩ := CleanBasis.frequency p hin hr hc
  let ws := collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs
  obtain ⟨ks, hlen, hks⟩ := SaturatedLeafRows.distinct_cover ws Prod.fst Prod.snd
  have hspan := ExactProducts.spans_outputs p hr hc
  have hbase := FreshForms.frequent_operand_cover ws ks clean hspan hks hnd hfreq
  have hstrong := SmallProductTierCovers.stronger ws ks clean hspan hks hnd hfreq
  have hD := SaturatedLeafRows.distinct_le_cover ws Prod.fst Prod.snd cc hcover
  dsimp only [ws] at hlen hbase hstrong hD
  rw [hlen] at hbase hstrong
  refine ⟨clean.length, hbase, hstrong, ?_, ?_⟩
  · try dsimp only at hbudget htouch ⊢
    omega
  · intro hm
    have hbound := hzero hm
    try dsimp only at hbound htouch ⊢
    omega

end Matmul4x4.Proofs.HallInjection
