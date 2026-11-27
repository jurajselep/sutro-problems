import Matmul4x4.Proofs.DistinctOperandList

namespace Matmul4x4.Proofs.FreshForms

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Classical

private theorem pair_reads (s t : Nat) (hp : s ≥ 1) (hq : t ≥ 1) : countGt 0 [s,t] = 2 := by
  simp [countGt, sumList, show s > 0 by omega, show t > 0 by omega]

private def Known (ks : List LinVec) (mem : Mem) :=
  ∀ a v, memGet mem a = some v → isQZero v → lOfPoly v ≠ vZero → lOfPoly v ∈ ks

private theorem known_write {ks ks' : List LinVec} {mem : Mem} {d : Nat} {v : Poly}
    (hk : Known ks mem) (hsub : ∀ x ∈ ks, x ∈ ks')
    (hw : isQZero v → lOfPoly v ≠ vZero → lOfPoly v ∈ ks') : Known ks' (memSet mem d v) := by
  intro a w hm hz hl
  by_cases he : a = d
  · subst he
    rw [memGet_memSet_eq] at hm
    cases Option.some.inj hm
    exact hw hz hl
  · rw [memGet_memSet_ne _ _ he] at hm
    exact hsub _ (hk _ _ hm hz hl)

private theorem zero_wedge (v : LinVec) : wedge vZero v = qZero ∧ wedge v vZero = qZero := by
  constructor <;> funext a b <;> simp [wedge, qZero, vZero, bxor]

private theorem form_scan (ops : List Inst) :
    ∀ {m f : Mem} {c cf : Nat} (out : List Nat) (seen : List QuadForm) (ks : List LinVec),
      runOps m c ops = some (f,cf) →
      (∀ a v, memGet m a = some v → ValidDeg v) → Known ks m →
      ∃ added : List LinVec,
      2 * ((collectEssMulWedges m ops out).length + (buildCreations m seen ops).length + added.length)
        ≤ sumList (fun i => countGt 0 (instSrcs i)) ops ∧
      ∀ w ∈ collectEssMulWedges m ops out, wedge w.1 w.2 ≠ qZero ∧
        w.1 ∈ ks ++ added ∧ w.2 ∈ ks ++ added := by
  induction ops with
  | nil => intro m f c cf out seen ks _ _ _; exact ⟨[], by simp [collectEssMulWedges, buildCreations, sumList], by simp [collectEssMulWedges]⟩
  | cons inst rest ih =>
    intro m f c cf out seen ks hr hvd hk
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
        obtain ⟨v, hm, rfl⟩ := stepInst_copy_inv hs
        have hk' := known_write hk (ks' := ks) (d := d) (fun _ h => h) (hk s v hm)
        obtain ⟨added, hcost, hmem⟩ := ih out seen ks hr hvd' hk'
        refine ⟨added, ?_, ?_⟩
        · simp only [collectEssMulWedges, buildCreations, hs0, sumList_cons]; omega
        · simpa only [collectEssMulWedges, hs0] using hmem
      | mul d s t =>
        have hreads := pair_reads s t (hsrc s (by simp [instSrcs])).1 (hsrc t (by simp [instSrcs])).1
        obtain ⟨v1, v2, p, hm1, hm2, hp, rfl⟩ := stepInst_mul_inv hs
        obtain ⟨_, hl, hq, hq0⟩ := polyMulChecked_props (hvd s v1 hm1) (hvd t v2 hm2) hp
        have hk' := known_write hk (ks' := ks) (d := d) (v := p) (fun _ h => h)
          (fun _ hn => False.elim (hn hl))
        obtain ⟨added, hcost, hmem⟩ := ih out seen ks hr hvd' hk'
        refine ⟨added, ?_⟩
        simp only [collectEssMulWedges, buildCreations, hs0, hm1, hm2, memGet_memSet_eq,
          sumList_cons, show countGt 0 (instSrcs (.mul d s t)) = 2 from hreads]
        split
        · rename_i hc
          have hn := (of_decide_eq_true hc).2
          have hw : wedge (lOfPoly v1) (lOfPoly v2) ≠ qZero := hq ▸ hn
          obtain ⟨hq1,hq2⟩ := hq0 hn
          have hl1 : lOfPoly v1 ≠ vZero := fun e => hw (e ▸ (zero_wedge _).1)
          have hl2 : lOfPoly v2 ≠ vZero := fun e => hw (e ▸ (zero_wedge _).2)
          refine ⟨by simp only [List.length_cons]; omega, ?_⟩
          intro w hwmem
          rcases List.mem_cons.mp hwmem with rfl | htail
          · exact ⟨hw, List.mem_append_left _ (hk s v1 hm1 hq1 hl1),
                       List.mem_append_left _ (hk t v2 hm2 hq2 hl2)⟩
          · exact hmem w htail
        · exact ⟨by omega, hmem⟩
      | add d s t =>
        have hreads := pair_reads s t (hsrc s (by simp [instSrcs])).1 (hsrc t (by simp [instSrcs])).1
        obtain ⟨v1,v2,hm1,hm2,rfl⟩ := stepInst_add_inv hs
        let p := polyAdd v1 v2
        simp only [collectEssMulWedges, buildCreations, hs0, hm1, hm2, memGet_memSet_eq,
          sumList_cons, show countGt 0 (instSrcs (.add d s t)) = 2 from hreads]
        by_cases hz : isQZero p
        · have hn : ¬ (isH3 (qOfPoly p) ∧ qOfPoly p ∉ seen) := by
            intro hh
            exact hh.1 (by rw [show qOfPoly p = qZero from hz]; exact imDimLe_mono (by decide) imDimLe_zero)
          have hk' := known_write hk (ks' := lOfPoly p :: ks) (d := d) (v := p)
            (fun _ h => List.Mem.tail _ h) (fun _ _ => List.Mem.head _)
          obtain ⟨added, hcost, hmem⟩ := ih out seen _ hr hvd' hk'
          refine ⟨lOfPoly p :: added, ?_, ?_⟩
          · simp only [show decide (isH3 (qOfPoly (polyAdd v1 v2)) ∧ qOfPoly (polyAdd v1 v2) ∉ seen) = false from decide_eq_false hn,
                       Bool.false_eq_true, ite_false, List.length_cons]; omega
          · intro w hw
            obtain ⟨hw1, hw2, hw3⟩ := hmem w hw
            exact ⟨hw1, by simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hw2,
                        by simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hw3⟩
        · have hk' := known_write hk (ks' := ks) (d := d) (v := p) (fun _ h => h) (fun hz' => False.elim (hz hz'))
          by_cases hc : isH3 (qOfPoly p) ∧ qOfPoly p ∉ seen
          · obtain ⟨added, hcost, hmem⟩ := ih out (seen ++ [qOfPoly p]) ks hr hvd' hk'
            try dsimp only [p] at hcost
            refine ⟨added, ?_, hmem⟩
            simp only [show decide (isH3 (qOfPoly (polyAdd v1 v2)) ∧ qOfPoly (polyAdd v1 v2) ∉ seen) = true from decide_eq_true hc,
                       ite_true, List.length_cons]; omega
          · obtain ⟨added, hcost, hmem⟩ := ih out seen ks hr hvd' hk'
            try dsimp only [p] at hcost
            refine ⟨added, ?_, hmem⟩
            simp only [show decide (isH3 (qOfPoly (polyAdd v1 v2)) ∧ qOfPoly (polyAdd v1 v2) ∉ seen) = false from decide_eq_false hc,
                       Bool.false_eq_true, ite_false]; omega
      | sub d s t =>
        have hreads := pair_reads s t (hsrc s (by simp [instSrcs])).1 (hsrc t (by simp [instSrcs])).1
        obtain ⟨v1,v2,hm1,hm2,rfl⟩ := stepInst_sub_inv hs
        let p := polySub v1 v2
        simp only [collectEssMulWedges, buildCreations, hs0, hm1, hm2, memGet_memSet_eq,
          sumList_cons, show countGt 0 (instSrcs (.sub d s t)) = 2 from hreads]
        by_cases hz : isQZero p
        · have hn : ¬ (isH3 (qOfPoly p) ∧ qOfPoly p ∉ seen) := by
            intro hh
            exact hh.1 (by rw [show qOfPoly p = qZero from hz]; exact imDimLe_mono (by decide) imDimLe_zero)
          have hk' := known_write hk (ks' := lOfPoly p :: ks) (d := d) (v := p)
            (fun _ h => List.Mem.tail _ h) (fun _ _ => List.Mem.head _)
          obtain ⟨added, hcost, hmem⟩ := ih out seen _ hr hvd' hk'
          refine ⟨lOfPoly p :: added, ?_, ?_⟩
          · simp only [show decide (isH3 (qOfPoly (polySub v1 v2)) ∧ qOfPoly (polySub v1 v2) ∉ seen) = false from decide_eq_false hn,
                       Bool.false_eq_true, ite_false, List.length_cons]; omega
          · intro w hw
            obtain ⟨hw1, hw2, hw3⟩ := hmem w hw
            exact ⟨hw1, by simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hw2,
                        by simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hw3⟩
        · have hk' := known_write hk (ks' := ks) (d := d) (v := p) (fun _ h => h) (fun hz' => False.elim (hz hz'))
          by_cases hc : isH3 (qOfPoly p) ∧ qOfPoly p ∉ seen
          · obtain ⟨added, hcost, hmem⟩ := ih out (seen ++ [qOfPoly p]) ks hr hvd' hk'
            try dsimp only [p] at hcost
            refine ⟨added, ?_, hmem⟩
            simp only [show decide (isH3 (qOfPoly (polySub v1 v2)) ∧ qOfPoly (polySub v1 v2) ∉ seen) = true from decide_eq_true hc,
                       ite_true, List.length_cons]; omega
          · obtain ⟨added, hcost, hmem⟩ := ih out seen ks hr hvd' hk'
            try dsimp only [p] at hcost
            refine ⟨added, ?_, hmem⟩
            simp only [show decide (isH3 (qOfPoly (polySub v1 v2)) ∧ qOfPoly (polySub v1 v2) ∉ seen) = false from decide_eq_false hc,
                       Bool.false_eq_true, ite_false]; omega

/-- Thirty essential products use sixty distinct linear forms. At most 32 come from
    initial memory. Each additional form needs its own two-read addition or
    subtraction with a vanishing quadratic part. These steps are disjoint from
    essential multiplications and from high-rank creations. -/
theorem thirty_reads (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (hlen : (collectEssMulWedges (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs).length = 30) :
    2 * (30 + (buildCreations (List.zip p.inputs (symbolicInputs 4)) [] p.ops).length + 28)
      ≤ opsReadsAbove 0 p := by
  let ks := (symbolicInputs 4).map lOfPoly
  have hk : Known ks (List.zip p.inputs (symbolicInputs 4)) := by
    intro a v hm _ _
    exact List.mem_map.mpr ⟨v, memGet_zip_mem hm, rfl⟩
  obtain ⟨added,hcost,hmem⟩ := form_scan p.ops p.outputs [] ks hr
    (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1) hk
  have hnd := DistinctOperandList.valid_noDup_operands_30 p hr hc hlen (fun w hw => (hmem w hw).1)
  have hsub := DistinctOperandList.operandList_subset _ (ks ++ added) (fun w hw => (hmem w hw).2)
  have hsize := noDup_sublist_le vZero hnd hsub
  rw [DistinctOperandList.operandList_length, hlen, List.length_append] at hsize
  have hks : ks.length = 32 := rfl
  rw [hlen] at hcost
  unfold opsReadsAbove
  omega

end Matmul4x4.Proofs.FreshForms
