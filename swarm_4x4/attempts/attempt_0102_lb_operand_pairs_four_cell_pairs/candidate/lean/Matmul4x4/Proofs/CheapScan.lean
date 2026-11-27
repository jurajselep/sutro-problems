import Matmul4x4.Proofs.FreshForms
import Matmul4x4.Proofs.CleanBasis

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

/-- A nonzero linear direction with zero quadratic projection is available in
one of the first `S` cells. -/
def Available (S : Nat) (x : LinVec) (m : Mem) : Prop :=
  x ≠ vZero ∧ ∃ a v, (0 < a ∧ a ≤ S) ∧ memGet m a = some v ∧ isQZero v ∧ lOfPoly v = x

/-- Memory at instruction boundaries, including both endpoints. -/
def boundaries (m : Mem) : List Inst → List Mem
  | [] => [m]
  | i :: is => m :: match stepInst m 0 i with
    | none => []
    | some (m', _) => boundaries m' is

private def staysAbsent (S : Nat) (x : LinVec) (a b : Mem) : Prop :=
  ¬ Available S x a → ¬ Available S x b

/-- Once a direction has appeared, every subsequent absence is permanent. -/
def GapFree (S : Nat) : List Mem → Prop
  | [] => True
  | m :: ms => (∀ x, Available S x m → ms.Pairwise (staysAbsent S x)) ∧ GapFree S ms


/-- An operand obligation covers the cut when the same direction is needed
on each side, allowing either endpoint to be the cut itself. -/
def Crosses (S : Nat) (before : List Mem) (m : Mem) (after : List Mem) (x : LinVec) : Prop :=
  (∃ a ∈ before ++ [m], Available S x a) ∧ (∃ b ∈ m :: after, Available S x b)

private theorem available_of_crosses {S before m after x}
    (hg : GapFree S (before ++ m :: after)) (hx : Crosses S before m after x) :
    Available S x m := by
  induction before with
  | nil =>
    obtain ⟨a,ha,hav⟩ := hx.1
    have he : a = m := by simpa using ha
    exact he ▸ hav
  | cons a before ih =>
    obtain ⟨hhead,htail⟩ := hg
    obtain ⟨b,hb,hav⟩ := hx.1
    rcases List.mem_cons.mp hb with he | hb
    · have hs := ((List.pairwise_append.mp (hhead x (he ▸ hav))).2.1)
      by_cases hm : Available S x m
      · exact hm
      · obtain ⟨z,hz,haz⟩ := hx.2
        rcases List.mem_cons.mp hz with he | hz
        · exact False.elim (hm (he ▸ haz))
        · exact False.elim ((List.pairwise_cons.mp hs).1 z hz hm haz)
    · exact ih htail ⟨⟨b,hb,hav⟩,hx.2⟩

private theorem available_capacity {S m} {xs : List LinVec} (hnd : xs.Nodup)
    (h : ∀ x ∈ xs, Available S x m) : xs.length ≤ S := by
  let cells := (List.range S).map (fun i => lOfPoly ((memGet m (i+1)).getD []))
  have hsub : xs ⊆ cells := by
    intro x hx
    obtain ⟨_,a,v,ha,hm,_,he⟩ := h x hx
    exact List.mem_map.mpr ⟨a-1, List.mem_range.mpr (by omega), by
      rw [show a-1+1 = a by omega, hm]
      exact he⟩
  have hlen := hnd.length_le_of_subset hsub
  simpa [cells] using hlen

/-- Distinct overlapping obligations in excess of the cheap capacity force a
reappearance of at least one direction, even with recomputation allowed. -/
theorem gap_of_overlap {S before m after} {xs : List LinVec} (hnd : xs.Nodup)
    (hn : S < xs.length) (h : ∀ x ∈ xs, Crosses S before m after x) :
    ¬ GapFree S (before ++ m :: after) := by
  intro hg
  have hc := available_capacity hnd (fun x hx => available_of_crosses hg (h x hx))
  omega


private def Appeared (S : Nat) (states : List Mem) (x : LinVec) : Prop :=
  ∃ m ∈ states, Available S x m

private theorem lastFirst {S : Nat} {xs : List LinVec} (states before : List Mem)
    (hbefore : ¬ ∀ x ∈ xs, Appeared S before x)
    (hall : ∀ x ∈ xs, Appeared S (before ++ states) x) :
    ∃ pre m post x, before ++ states = pre ++ m :: post ∧ x ∈ xs ∧
      ¬ Appeared S pre x ∧ ∀ y ∈ xs, Appeared S (pre ++ [m]) y := by
  classical
  induction states generalizing before with
  | nil => exact False.elim (hbefore (by simpa using hall))
  | cons m post ih =>
    by_cases hnow : ∀ x ∈ xs, Appeared S (before ++ [m]) x
    · have h : ∃ x ∈ xs, ¬ Appeared S before x := by
        by_cases h : ∃ x ∈ xs, ¬ Appeared S before x
        · exact h
        · exact False.elim (hbefore (fun x hx => Classical.byContradiction (fun hn => h ⟨x,hx,hn⟩)))
      obtain ⟨x,hx,hn⟩ := h
      exact ⟨before,m,post,x,rfl,hx,hn,hnow⟩
    · have he : (before ++ [m]) ++ post = before ++ m :: post := by simp
      obtain ⟨pre,c,tail,x,hs,hx,hn,ha⟩ := ih (before ++ [m]) hnow (by rw [he]; exact hall)
      exact ⟨pre,c,tail,x,he.symm.trans hs,hx,hn,ha⟩

/-- If a nonempty set of directions each meets four distinct other directions
from the set in cheap cells, a five-direction overlap exists. The meeting can
be any instruction cut, including one that reads the two directions together. -/
theorem overlap_of_four_neighbors {S : Nat} {states : List Mem} {vertices : List LinVec}
    (hne : vertices ≠ [])
    (hneighbors : ∀ x ∈ vertices, ∃ ns : List LinVec, ns.Nodup ∧ 4 ≤ ns.length ∧
      x ∉ ns ∧ ns ⊆ vertices ∧ ∀ y ∈ ns,
        ∃ m ∈ states, Available S x m ∧ Available S y m) :
    ∃ (pre : List Mem) (m : Mem) (post : List Mem) (xs : List LinVec), states = pre ++ m :: post ∧ xs.Nodup ∧ 5 ≤ xs.length ∧
      ∀ x ∈ xs, Crosses S pre m post x := by
  have hall : ∀ x ∈ vertices, Appeared S states x := by
    intro x hx
    obtain ⟨ns,_,hlen,_,_,hmeet⟩ := hneighbors x hx
    cases ns with
    | nil => simp at hlen
    | cons y ys =>
      obtain ⟨m,hm,ha,_⟩ := hmeet y (List.Mem.head _)
      exact ⟨m,hm,ha⟩
  have hbefore : ¬ ∀ x ∈ vertices, Appeared S [] x := by
    intro contradiction
    cases vertices with
    | nil => exact hne rfl
    | cons x xs => simpa [Appeared] using contradiction x (List.Mem.head _)
  obtain ⟨pre,m,post,x,hs,hx,hfirst,hseen⟩ := lastFirst states [] hbefore (by simpa using hall)
  have hsplit : states = pre ++ m :: post := by simpa using hs
  have hsecond : ∀ t ∈ states, Available S x t → t ∈ m :: post := by
    intro t ht hav
    rw [hsplit, List.mem_append] at ht
    exact ht.resolve_left (fun hp => hfirst ⟨t,hp,hav⟩)
  obtain ⟨ns,hnd,hlen,hout,hsub,hmeet⟩ := hneighbors x hx
  have crossX : Crosses S pre m post x := by
    refine ⟨hseen x hx, ?_⟩
    obtain ⟨t,ht,hav⟩ := hall x hx
    exact ⟨t,hsecond t ht hav,hav⟩
  refine ⟨pre,m,post,x :: ns,hsplit,List.nodup_cons.mpr ⟨hout,hnd⟩,by simpa using hlen,?_⟩
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact crossX
  · obtain ⟨t,ht,hav,hyv⟩ := hmeet y hy
    exact ⟨hseen y (hsub hy), ⟨t,hsecond t ht hav,hyv⟩⟩

private def IntervalClaims (S : Nat) (cheap : List LinVec) (m : Mem) (ops : List Inst) : Prop :=
  cheap.Nodup ∧ GapFree S (boundaries m ops) ∧
    ∀ x ∈ cheap, (boundaries m ops).Pairwise (staysAbsent S x)

private theorem available_known {S x m cheap}
    (hk : Known (fun a => 0 < a ∧ a ≤ S) cheap m) (hx : Available S x m) : x ∈ cheap := by
  obtain ⟨hn,a,v,ha,hm,hz,rfl⟩ := hx
  exact hk a v ha hm hz hn

private theorem intervalStep {S cheap next : _} {m m' : Mem} {c : Nat} {i : Inst} {ops : List Inst}
    (hs : stepInst m 0 i = some (m',c))
    (hk : Known (fun a => 0 < a ∧ a ≤ S) cheap m)
    (hsub : cheap ⊆ next) (hnd : next.Nodup → cheap.Nodup)
    (hno : next.Nodup → ∀ x ∈ cheap, staysAbsent S x m m')
    (hh : IntervalClaims S next m' ops) : IntervalClaims S cheap m (i :: ops) := by
  obtain ⟨hnd',hgap,hstable⟩ := hh
  refine ⟨hnd hnd', ?_, ?_⟩
  · rw [boundaries, hs]
    exact ⟨fun x hx => hstable x (hsub (available_known hk hx)), hgap⟩
  · intro x hx
    rw [boundaries, hs, List.pairwise_cons]
    have htail := hstable x (hsub hx)
    refine ⟨?_, htail⟩
    intro n hn hbefore
    have hafter := hno hnd' x hx hbefore
    cases ops with
    | nil =>
      simp only [boundaries, List.mem_singleton] at hn
      subst n
      exact hafter
    | cons j js =>
      rw [boundaries, List.pairwise_cons] at htail
      simp only [boundaries, List.mem_cons] at hn
      exact hn.elim (fun he => he ▸ hafter) (fun hm => htail.1 n hm hafter)

private theorem stableUnrecorded {S d : Nat} {cheap : List LinVec} {m : Mem} {v : Poly}
    (hw : isQZero v → lOfPoly v ≠ vZero →
      0 < d ∧ d ≤ S → Available S (lOfPoly v) m) :
    ∀ x ∈ cheap, staysAbsent S x m (memSet m d v) := by
  intro x _ habs hnew
  obtain ⟨hn,a,w,ha,hm,hz,rfl⟩ := hnew
  by_cases he : a = d
  · subst a
    rw [memGet_memSet_eq] at hm
    cases Option.some.inj hm
    exact habs (hw hz hn ha)
  · rw [memGet_memSet_ne _ _ he] at hm
    exact habs ⟨hn,a,w,ha,hm,hz,rfl⟩

private theorem recordCheap_nodup {S d v cheap}
    (hnd : (recordCheap S d v cheap).Nodup) : cheap.Nodup := by
  unfold recordCheap at hnd
  split at hnd
  · exact (List.nodup_cons.mp hnd).2
  · exact hnd

private theorem stableRecorded {S cheap d m v}
    (hnd : (recordCheap S d v cheap).Nodup) :
    ∀ x ∈ cheap, staysAbsent S x m (memSet m d v) := by
  intro x hx habs hnew
  obtain ⟨hn,a,w,ha,hm,hz,heq⟩ := hnew
  by_cases he : a = d
  · subst a
    rw [memGet_memSet_eq] at hm
    cases Option.some.inj hm
    simp [recordCheap, ha, List.nodup_cons, heq, hx] at hnd
  · rw [memGet_memSet_ne _ _ he] at hm
    exact habs ⟨hn,a,w,ha,hm,hz,heq⟩

private noncomputable def distinctForms {α : Type} : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then distinctForms xs else x :: distinctForms xs

private theorem mem_distinctForms {α : Type} {x : α} (xs : List α) :
    x ∈ distinctForms xs ↔ x ∈ xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases hy : y ∈ ys <;> simp [distinctForms, hy, ih]
    exact fun he => he ▸ hy

private theorem distinctForms_length {α : Type} (xs : List α) :
    (distinctForms xs).length ≤ xs.length ∧
      (xs.Nodup ∨ (distinctForms xs).length < xs.length) := by
  induction xs with
  | nil => simp [distinctForms]
  | cons x xs ih =>
    by_cases hx : x ∈ xs
    · simp only [distinctForms, ite_eq_left hx, List.length_cons]
      exact ⟨by omega, Or.inr (by omega)⟩
    · rw [distinctForms, ite_eq_right hx]
      simp only [List.length_cons, List.nodup_cons, hx, not_false_eq_true, true_and]
      exact ⟨by omega, ih.2.imp id (by omega)⟩

private theorem hallScan (S : Nat) (ops : List Inst) :
    ∀ {m f : Mem} {c cf : Nat} (out : List Nat) (cheap : List LinVec),
      runOps m c ops = some (f,cf) →
      (∀ a v, memGet m a = some v → ValidDeg v) →
      Known (fun a => 0 < a ∧ a ≤ S) cheap m →
      ∃ cc : List LinVec, cheap ⊆ cc ∧
        (∀ w ∈ collectEssMulWedgesExact m ops out, w.1 ∈ cc ∧ w.2 ∈ cc) ∧
        2 * cc.length + traceAddSubQZero m ops ≤
          2 * (cheap.length + traceMulQZero S m ops +
            traceNonMulQZero 0 m ops + cancellationReads m ops) ∧
        (cc.Nodup → IntervalClaims S cheap m ops) := by
  induction ops with
  | nil =>
    intro m f c cf out cheap _ _ _
    exact ⟨cheap, fun _ h => h, by simp [collectEssMulWedgesExact],
      by simp [traceMulQZero, traceNonMulQZero, cancellationReads, traceAddSubQZero],
      fun hn => ⟨hn, by simp [boundaries, GapFree], by simp [boundaries]⟩⟩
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
        · obtain ⟨cc, hsub, hmem, hcost, hinterval⟩ := ih out _ hr hvd' (write_cheap (d := d) (v := v) hc)
          have hlen := recordCheap_length S d v cheap
          have hread : readPredCount isQZero 0 m (instSrcs (.copy d s)) = 1 := by
            simp [instSrcs, readPredCount, sumList, hm, hz.2.1, hpos, b2n]
          exact ⟨cc, (recordCheap_subset S d v cheap).trans hsub, hmem, by omega,
            fun hn => intervalStep hs0 hc (recordCheap_subset S d v cheap) recordCheap_nodup
              stableRecorded (hinterval hn)⟩
        · have hc' := write hc (ks' := cheap) (d := d) (v := v) (fun _ h => h) (by
            intro hq hl
            exact hc s v ⟨hpos, by exact Classical.byContradiction (fun h => hz ⟨by omega,hq,hl⟩)⟩ hm hq hl)
          obtain ⟨cc, hsub, hmem, hcost, hinterval⟩ := ih out _ hr hvd' hc'
          refine ⟨cc, hsub, hmem, by omega, fun hn =>
            intervalStep hs0 hc (fun _ h => h) id (fun _ => ?_) (hinterval hn)⟩
          apply stableUnrecorded
          intro hq hl _
          exact ⟨hl, s, v, ⟨hpos, Classical.byContradiction (fun h => hz ⟨by omega, hq, hl⟩)⟩, hm, hq, rfl⟩
      | mul d s t =>
        have hspos := (hsrc s (by simp [instSrcs])).1
        have htpos := (hsrc t (by simp [instSrcs])).1
        obtain ⟨v1, v2, p, hm1, hm2, hp, rfl⟩ := stepInst_mul_inv hs
        obtain ⟨_, hl, hq, hq0⟩ := polyMulChecked_props (hvd s v1 hm1) (hvd t v2 hm2) hp
        have hc' := write hc (ks' := cheap) (d := d) (v := p) (fun _ h => h) (fun _ hn => False.elim (hn hl))
        obtain ⟨cc, hcsub, hmem, hcost, hinterval⟩ := ih out _ hr hvd' hc'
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
          refine ⟨extra ++ cc, hcsub.trans hold, ?_, ?_, ?_⟩
          · intro w hm
            rcases List.mem_cons.mp hm with rfl | h
            · exact ⟨h1,h2⟩
            · exact ⟨hold (hmem _ h).1, hold (hmem _ h).2⟩
          · simp only [List.length_append]
            omega
          · intro hn
            exact intervalStep hs0 hc (fun _ h => h) id
              (fun _ => stableUnrecorded (fun _ hn _ => False.elim (hn hl)))
              (hinterval (List.nodup_append.mp hn).2.1)
        · exact ⟨cc, hcsub, hmem, by omega,
            fun hn => intervalStep hs0 hc (fun _ h => h) id
              (fun _ => stableUnrecorded (fun _ hn _ => False.elim (hn hl))) (hinterval hn)⟩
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
          obtain ⟨cc,hsub,hmem,hcost,hinterval⟩ := ih out _ hr hvd' (write_cheap (d := d) (v := z) hc)
          have hzq := hz.1
          dsimp only [z] at hzq hcost hlen
          rw [ite_eq_left hzq]
          exact ⟨cc,(recordCheap_subset S d z cheap).trans hsub,hmem,by omega,
            fun hn => intervalStep hs0 hc (recordCheap_subset S d z cheap) recordCheap_nodup
              stableRecorded (hinterval hn)⟩
        · have hc' := write hc (d := d) (v := z) (fun _ h => h) (fun hq hl => False.elim (hz ⟨hq,hl⟩))
          obtain ⟨cc,hsub,hmem,hcost,hinterval⟩ := ih out _ hr hvd' hc'
          exact ⟨cc,hsub,hmem,by dsimp only [z] at hcost; omega,
            fun hn => intervalStep hs0 hc (fun _ h => h) id
              (fun _ => stableUnrecorded (fun hq hl _ => False.elim (hz ⟨hq,hl⟩))) (hinterval hn)⟩

private theorem hall_cover_intervals (S : Nat) (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    ∃ cc : List LinVec, (∀ w ∈ ws, w.1 ∈ cc ∧ w.2 ∈ cc) ∧
      2 * cc.length + traceAddSubQZero m p.ops ≤
        2 * (S + traceMulQZero S m p.ops + traceNonMulQZero 0 m p.ops + cancellationReads m p.ops) ∧
      (cc.Nodup → GapFree S (boundaries m p.ops)) := by
  let m := List.zip p.inputs (symbolicInputs 4)
  let cheap := (List.range S).map (fun i => lOfPoly ((memGet m (i+1)).getD []))
  have hc : Known (fun a => 0 < a ∧ a ≤ S) cheap m := by
    intro a v ha hm _ _
    exact List.mem_map.mpr ⟨a-1, List.mem_range.mpr (by omega), by rw [show a-1+1 = a by omega, hm]; rfl⟩
  obtain ⟨cc, _, hmem, hcost, hinterval⟩ := hallScan S p.ops p.outputs cheap hr
    (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1) hc
  exact ⟨cc, hmem, by simpa only [show cheap.length = S by simp [cheap]] using hcost,
    fun hn => (hinterval hn).2.1⟩


/-- Match cheap operand arrivals while reserving a token for every zero
quadratic ADD/SUB source. -/
theorem hall_cover (S : Nat) (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    ∃ cc : List LinVec, (∀ w ∈ ws, w.1 ∈ cc ∧ w.2 ∈ cc) ∧
      2 * cc.length + traceAddSubQZero m p.ops ≤
        2 * (S + traceMulQZero S m p.ops + traceNonMulQZero 0 m p.ops + cancellationReads m p.ops) := by
  obtain ⟨cc,hm,hcost,_⟩ := hall_cover_intervals S p hr
  exact ⟨cc,hm,hcost⟩

/-- A cheap operand direction that returns after an absence duplicates an
arrival token. Slow copies and both kinds of ADD/SUB reconstruction are
charged by the same scan. -/
theorem hall_bound_intervals (p : Program) {f : Mem} {cf : Nat} (hin : p.inputs.length = 32)
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    let budget := 2 * (traceMulQZero 4 m p.ops + traceNonMulQZero 0 m p.ops +
      cancellationReads m p.ops) + 4 * ws.length
    264 ≤ budget ∧ (¬ GapFree 4 (boundaries m p.ops) → 266 ≤ budget) := by
  obtain ⟨cc,hmem,hcost,hinterval⟩ := hall_cover_intervals 4 p hr
  have hcover : ∀ w ∈ collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs,
      w.1 ∈ distinctForms cc ∧ w.2 ∈ distinctForms cc :=
    fun w hw => ⟨(mem_distinctForms cc).2 (hmem w hw).1, (mem_distinctForms cc).2 (hmem w hw).2⟩
  obtain ⟨clean,htouch,hfreq⟩ := CleanBasis.cover p hin hr hc (distinctForms cc) hcover
  obtain ⟨hlen,hstrict⟩ := distinctForms_length cc
  dsimp only at hcost htouch hfreq ⊢
  refine ⟨by omega, fun hg => ?_⟩
  exact hstrict.elim (fun hn => False.elim (hg (hinterval hn))) (by omega)

/-- The clean initial basis directions compete for the same source tokens as
cheap exact-product arrivals. -/
theorem hall_bound (p : Program) {f : Mem} {cf : Nat} (hin : p.inputs.length = 32)
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    264 ≤ 2 * (traceMulQZero 4 m p.ops + traceNonMulQZero 0 m p.ops + cancellationReads m p.ops) +
      4 * ws.length := (hall_bound_intervals p hin hr hc).1

end Matmul4x4.Proofs.CheapScan
