import Matmul4x4.Proofs.ExactProducts
import Matmul4x4.Proofs.UntouchedRank
import Matmul4x4.Proofs.FreshForms
import Matmul4x4.Proofs.CopyCharge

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
