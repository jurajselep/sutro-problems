import Matmul4x4.Proofs.FreshForms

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

private noncomputable def collect (live : Mem → List Inst → List Nat → List Nat) : Mem → List Inst → List Nat → List (LinVec × LinVec)
  | _, [], _ => []
  | mem, inst :: rest, outLive =>
    match stepInst mem 0 inst with
    | none => []
    | some (mem', _) =>
      let liveAfter := live mem' rest outLive
      let tail := collect live mem' rest outLive
      match inst with
      | .mul d s1 s2 =>
        match memGet mem s1, memGet mem s2, memGet mem' d with
        | some v1, some v2, some prod =>
          if decide (d ∈ liveAfter ∧ qOfPoly prod ≠ qZero) then
            (lOfPoly v1, lOfPoly v2) :: tail
          else tail
        | _, _, _ => tail
      | _ => tail


private theorem collect_original (m : Mem) (ops : List Inst) (out : List Nat) :
    collect (fun _ => qLiveBefore) m ops out = collectEssMulWedges m ops out := by
  induction ops generalizing m with
  | nil => rfl
  | cons i rest ih =>
    cases h : stepInst m 0 i with
    | none => simp only [collect, collectEssMulWedges, h]
    | some result =>
      obtain ⟨m', cost⟩ := result
      cases i <;> simp only [collect, collectEssMulWedges, h, ih] <;> rfl

private theorem collect_exact (m : Mem) (ops : List Inst) (out : List Nat) :
    collect qLiveExactBefore m ops out = collectEssMulWedgesExact m ops out := by
  induction ops generalizing m with
  | nil => rfl
  | cons i rest ih =>
    cases h : stepInst m 0 i with
    | none => simp only [collect, collectEssMulWedgesExact, h]
    | some result =>
      obtain ⟨m', cost⟩ := result
      cases i <;> simp only [collect, collectEssMulWedgesExact, h, ih] <;> rfl

private theorem scan (live : Mem → List Inst → List Nat → List Nat) (S : Nat) (ops : List Inst) :
    ∀ {m f : Mem} {c cf : Nat} (out : List Nat) (seen : List QuadForm) (full cheap : List LinVec),
      runOps m c ops = some (f,cf) →
      (∀ a v, memGet m a = some v → ValidDeg v) → Known (fun _ => True) full m →
      Known (fun a => 0 < a ∧ a ≤ S) cheap m →
      ∃ ff cc : List LinVec, full ⊆ ff ∧ cheap ⊆ cc ∧
      (∀ w ∈ collect live m ops out, w.1 ∈ ff ∧ w.2 ∈ ff ∧ w.1 ∈ cc ∧ w.2 ∈ cc) ∧
      2 * ((collect live m ops out).length + (buildCreations m seen ops).length) + ff.length + cc.length ≤
        sumList (fun i => countGt 0 (instSrcs i)) ops + traceMulQZero S m ops + full.length + cheap.length := by
  induction ops with
  | nil =>
    intro m f c cf out seen full cheap _ _ _ _
    exact ⟨full, cheap, fun _ h => h, fun _ h => h, by simp [collect],
      by simp [collect, buildCreations, sumList, traceMulQZero]⟩
  | cons inst rest ih =>
    intro m f c cf out seen full cheap hr hvd hf hc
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
        have hpos := (hsrc s (by simp [instSrcs])).1
        have hreads : countGt 0 (instSrcs (.copy d s)) = 1 := by simp [instSrcs, countGt, sumList, show 0 < s by omega]
        obtain ⟨v, hm, rfl⟩ := stepInst_copy_inv hs
        have hf' := write hf (ks' := full) (d := d) (fun _ h => h) (hf s v trivial hm)
        have hc' := write hc (ks' := lOfPoly v :: cheap) (d := d) (v := v) (sub_cons _ _) (fun _ _ => List.Mem.head _)
        obtain ⟨ff, cc, hfsub, hcsub, hmem, hcost⟩ := ih out seen _ _ hr hvd' hf' hc'
        refine ⟨ff, cc, hfsub, (sub_cons _ _).trans hcsub, ?_, ?_⟩
        · simpa only [collect, hs0] using hmem
        · simp only [collect, buildCreations, traceMulQZero, isMulInst, hs0, sumList_cons, hreads, Bool.false_eq_true, ite_false, Nat.zero_add]
          simp only [List.length_cons] at hcost
          omega
      | mul d s t =>
        have hspos := (hsrc s (by simp [instSrcs])).1
        have htpos := (hsrc t (by simp [instSrcs])).1
        have hreads := pair_reads s t hspos htpos
        obtain ⟨v1, v2, p, hm1, hm2, hp, rfl⟩ := stepInst_mul_inv hs
        obtain ⟨_, hl, hq, hq0⟩ := polyMulChecked_props (hvd s v1 hm1) (hvd t v2 hm2) hp
        have hf' := write hf (ks' := full) (d := d) (v := p) (fun _ h => h) (fun _ hn => False.elim (hn hl))
        have hc' := write hc (ks' := cheap) (d := d) (v := p) (fun _ h => h) (fun _ hn => False.elim (hn hl))
        obtain ⟨ff, cc, hfsub, hcsub, hmem, hcost⟩ := ih out seen _ _ hr hvd' hf' hc'
        simp only [collect, buildCreations, traceMulQZero, isMulInst, hs0, hm1, hm2, memGet_memSet_eq,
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
          refine ⟨ff, extra ++ cc, hfsub, hcsub.trans hold, ?_, ?_⟩
          · intro w hm
            rcases List.mem_cons.mp hm with rfl | h
            · exact ⟨hfsub (hf _ _ trivial hm1 hq1 hl1), hfsub (hf _ _ trivial hm2 hq2 hl2), h1, h2⟩
            · obtain ⟨a,b,c,d⟩ := hmem _ h; exact ⟨a,b,hold c,hold d⟩
          · simp only [List.length_cons, List.length_append]; omega
        · exact ⟨ff, cc, hfsub, hcsub, hmem, by omega⟩
      | add d s t =>
        have hreads := pair_reads s t (hsrc s (by simp [instSrcs])).1 (hsrc t (by simp [instSrcs])).1
        obtain ⟨v1,v2,hm1,hm2,rfl⟩ := stepInst_add_inv hs
        let p := polyAdd v1 v2
        simp only [collect, buildCreations, traceMulQZero, isMulInst, hs0, hm1, hm2, memGet_memSet_eq,
          sumList_cons, show countGt 0 (instSrcs (.add d s t)) = 2 from hreads, Bool.false_eq_true, ite_false, Nat.zero_add]
        by_cases hz : isQZero p
        · have hn : ¬ (isH3 (qOfPoly p) ∧ qOfPoly p ∉ seen) := by
            intro hh
            exact hh.1 (by rw [show qOfPoly p = qZero from hz]; exact imDimLe_mono (by decide) imDimLe_zero)
          have hf' := write hf (ks' := lOfPoly p :: full) (d := d) (v := p) (sub_cons _ _) (fun _ _ => List.Mem.head _)
          have hc' := write hc (ks' := lOfPoly p :: cheap) (d := d) (v := p) (sub_cons _ _) (fun _ _ => List.Mem.head _)
          obtain ⟨ff, cc, hfsub, hcsub, hmem, hcost⟩ := ih out seen _ _ hr hvd' hf' hc'
          refine ⟨ff, cc, (sub_cons _ _).trans hfsub, (sub_cons _ _).trans hcsub, hmem, ?_⟩
          simp only [show decide (isH3 (qOfPoly (polyAdd v1 v2)) ∧ qOfPoly (polyAdd v1 v2) ∉ seen) = false from decide_eq_false hn, Bool.false_eq_true, ite_false]
          simp only [List.length_cons] at hcost
          omega
        · have hf' := write hf (ks' := full) (d := d) (v := p) (fun _ h => h) (fun hz' => False.elim (hz hz'))
          have hc' := write hc (ks' := cheap) (d := d) (v := p) (fun _ h => h) (fun hz' => False.elim (hz hz'))
          by_cases hn : isH3 (qOfPoly p) ∧ qOfPoly p ∉ seen
          · obtain ⟨ff, cc, hfsub, hcsub, hmem, hcost⟩ := ih out (seen ++ [qOfPoly p]) _ _ hr hvd' hf' hc'
            try dsimp only [p] at hcost
            refine ⟨ff, cc, hfsub, hcsub, hmem, ?_⟩
            simp only [show decide (isH3 (qOfPoly (polyAdd v1 v2)) ∧ qOfPoly (polyAdd v1 v2) ∉ seen) = true from decide_eq_true hn, ite_true, List.length_cons]; omega
          · obtain ⟨ff, cc, hfsub, hcsub, hmem, hcost⟩ := ih out seen _ _ hr hvd' hf' hc'
            try dsimp only [p] at hcost
            refine ⟨ff, cc, hfsub, hcsub, hmem, ?_⟩
            simp only [show decide (isH3 (qOfPoly (polyAdd v1 v2)) ∧ qOfPoly (polyAdd v1 v2) ∉ seen) = false from decide_eq_false hn, Bool.false_eq_true, ite_false]; omega
      | sub d s t =>
        have hreads := pair_reads s t (hsrc s (by simp [instSrcs])).1 (hsrc t (by simp [instSrcs])).1
        obtain ⟨v1,v2,hm1,hm2,rfl⟩ := stepInst_sub_inv hs
        let p := polySub v1 v2
        simp only [collect, buildCreations, traceMulQZero, isMulInst, hs0, hm1, hm2, memGet_memSet_eq,
          sumList_cons, show countGt 0 (instSrcs (.sub d s t)) = 2 from hreads, Bool.false_eq_true, ite_false, Nat.zero_add]
        by_cases hz : isQZero p
        · have hn : ¬ (isH3 (qOfPoly p) ∧ qOfPoly p ∉ seen) := by
            intro hh
            exact hh.1 (by rw [show qOfPoly p = qZero from hz]; exact imDimLe_mono (by decide) imDimLe_zero)
          have hf' := write hf (ks' := lOfPoly p :: full) (d := d) (v := p) (sub_cons _ _) (fun _ _ => List.Mem.head _)
          have hc' := write hc (ks' := lOfPoly p :: cheap) (d := d) (v := p) (sub_cons _ _) (fun _ _ => List.Mem.head _)
          obtain ⟨ff, cc, hfsub, hcsub, hmem, hcost⟩ := ih out seen _ _ hr hvd' hf' hc'
          refine ⟨ff, cc, (sub_cons _ _).trans hfsub, (sub_cons _ _).trans hcsub, hmem, ?_⟩
          simp only [show decide (isH3 (qOfPoly (polySub v1 v2)) ∧ qOfPoly (polySub v1 v2) ∉ seen) = false from decide_eq_false hn, Bool.false_eq_true, ite_false]
          simp only [List.length_cons] at hcost
          omega
        · have hf' := write hf (ks' := full) (d := d) (v := p) (fun _ h => h) (fun hz' => False.elim (hz hz'))
          have hc' := write hc (ks' := cheap) (d := d) (v := p) (fun _ h => h) (fun hz' => False.elim (hz hz'))
          by_cases hn : isH3 (qOfPoly p) ∧ qOfPoly p ∉ seen
          · obtain ⟨ff, cc, hfsub, hcsub, hmem, hcost⟩ := ih out (seen ++ [qOfPoly p]) _ _ hr hvd' hf' hc'
            try dsimp only [p] at hcost
            refine ⟨ff, cc, hfsub, hcsub, hmem, ?_⟩
            simp only [show decide (isH3 (qOfPoly (polySub v1 v2)) ∧ qOfPoly (polySub v1 v2) ∉ seen) = true from decide_eq_true hn, ite_true, List.length_cons]; omega
          · obtain ⟨ff, cc, hfsub, hcsub, hmem, hcost⟩ := ih out seen _ _ hr hvd' hf' hc'
            try dsimp only [p] at hcost
            refine ⟨ff, cc, hfsub, hcsub, hmem, ?_⟩
            simp only [show decide (isH3 (qOfPoly (polySub v1 v2)) ∧ qOfPoly (polySub v1 v2) ∉ seen) = false from decide_eq_false hn, Bool.false_eq_true, ite_false]; omega

/-- The same operation scan pays for a cover from full memory and a cover starting
    with addresses 1 through S. Each essential product source above S can extend
    the latter cover at the cost of its observed multiplication read. -/
private theorem covers_for (live : Mem → List Inst → List Nat → List Nat) (S : Nat) (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collect live m p.ops p.outputs
    ∃ full cheap : List LinVec, (∀ w ∈ ws, w.1 ∈ full ∧ w.2 ∈ full) ∧
      (∀ w ∈ ws, w.1 ∈ cheap ∧ w.2 ∈ cheap) ∧
      2 * (ws.length + (buildCreations m [] p.ops).length) + full.length + cheap.length ≤
        opsReadsAbove 0 p + traceMulQZero S m p.ops + 32 + S := by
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
  obtain ⟨ff, cc, _, _, hmem, hcost⟩ := scan live S p.ops p.outputs [] full cheap hr
    (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1) hf hc
  refine ⟨ff, cc, fun w h => ⟨(hmem w h).1, (hmem w h).2.1⟩, fun w h => (hmem w h).2.2, ?_⟩
  simpa only [opsReadsAbove, show full.length = 32 from rfl, show cheap.length = S by simp [cheap]] using hcost

theorem covers (S : Nat) (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedges m p.ops p.outputs
    ∃ full cheap : List LinVec, (∀ w ∈ ws, w.1 ∈ full ∧ w.2 ∈ full) ∧
      (∀ w ∈ ws, w.1 ∈ cheap ∧ w.2 ∈ cheap) ∧
      2 * (ws.length + (buildCreations m [] p.ops).length) + full.length + cheap.length ≤
        opsReadsAbove 0 p + traceMulQZero S m p.ops + 32 + S := by
  simpa only [collect_original] using covers_for (fun _ => qLiveBefore) S p hr

theorem covers_exact (S : Nat) (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    ∃ full cheap : List LinVec, (∀ w ∈ ws, w.1 ∈ full ∧ w.2 ∈ full) ∧
      (∀ w ∈ ws, w.1 ∈ cheap ∧ w.2 ∈ cheap) ∧
      2 * (ws.length + (buildCreations m [] p.ops).length) + full.length + cheap.length ≤
        opsReadsAbove 0 p + traceMulQZero S m p.ops + 32 + S := by
  simpa only [collect_exact] using covers_for qLiveExactBefore S p hr

end Matmul4x4.Proofs.CheapScan
