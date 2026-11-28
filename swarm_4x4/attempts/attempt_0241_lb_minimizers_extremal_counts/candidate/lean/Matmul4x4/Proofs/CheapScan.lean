import Init.Data.List.Sublist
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

/-- Contributions from one physical instruction. Multiplication sources
    are recorded before the write, including when they alias the destination. -/
private noncomputable def stepTokens (S : Nat) (out : List Nat) (rest : List Inst)
    (m m' : Mem) : Inst → List LinVec
  | .copy d a =>
    match memGet m a with
    | some v =>
      if S < a ∧ isQZero v ∧ lOfPoly v ≠ vZero then recordCheap S d v [] else []
    | none => []
  | .mul d a b =>
    match memGet m a, memGet m b, memGet m' d with
    | some v, some w, some z =>
      if decide (d ∈ qLiveExactBefore m' rest out ∧ qOfPoly z ≠ qZero) then
        outside S a v ++ outside S b w
      else []
    | _, _, _ => []
  | .add d .. | .sub d .. =>
    match memGet m' d with
    | some z =>
      if isQZero z ∧ lOfPoly z ≠ vZero then recordCheap S d z [] else []
    | none => []

private noncomputable def hallTokens (S : Nat) (out : List Nat) :
    Mem → List Inst → List LinVec
  | _, [] => []
  | m, i :: rest =>
    match stepInst m 0 i with
    | none => []
    | some (m', _) => stepTokens S out rest m m' i ++ hallTokens S out m' rest

private theorem reverse_recordCheap (S d : Nat) (v : Poly) (cheap : List LinVec) :
    (recordCheap S d v cheap).reverse = cheap.reverse ++ recordCheap S d v [] := by
  unfold recordCheap
  split <;> simp_all

private def initialHallTokens (S : Nat) (m : Mem) : List LinVec :=
  (List.range S).map (fun i => lOfPoly ((memGet m (i+1)).getD []))

def initialMemory (p : Program) : Mem := List.zip p.inputs (symbolicInputs 4)

/-- A single program-level ledger shared by the two Hall covers. -/
noncomputable def hallTokenLedger (S : Nat) (p : Program) : List LinVec :=
  (initialHallTokens S (initialMemory p)).reverse ++ hallTokens S p.outputs (initialMemory p) p.ops

private noncomputable def uniqueDirections : List LinVec → List LinVec
  | [] => []
  | x :: xs => if x ∈ xs then uniqueDirections xs else x :: uniqueDirections xs

private theorem mem_uniqueDirections (x : LinVec) (xs : List LinVec) :
    x ∈ uniqueDirections xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [uniqueDirections]
  | cons y ys ih =>
    by_cases h : y ∈ ys
    · rw [uniqueDirections, if_pos h, ih, List.mem_cons]
      exact ⟨Or.inr, fun h' => h'.elim (fun e => e.symm ▸ h) id⟩
    · simp [uniqueDirections, h, ih]

private theorem uniqueDirections_sublist (xs : List LinVec) : List.Sublist (uniqueDirections xs) xs := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · simpa [uniqueDirections, h] using ih.cons x
    · simpa [uniqueDirections, h] using ih.cons_cons x

/-- Redundant Hall tokens. This includes an expensive exact source after a
    previous cheap residency and a charged write that restores residency. It
    can also count repeats that cause no gap in residency. -/
noncomputable def hallTokenReuses (S : Nat) (p : Program) : Nat :=
  (hallTokenLedger S p).length - (uniqueDirections (hallTokenLedger S p)).length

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
        cc = cheap.reverse ++ hallTokens S out m ops := by
  induction ops with
  | nil =>
    intro m f c cf out cheap _ _ _
    exact ⟨cheap.reverse, fun _ h => by simpa using h, by simp [collectEssMulWedgesExact],
      by simp [traceMulQZero, traceNonMulQZero, cancellationReads, traceAddSubQZero], by simp [hallTokens]⟩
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
        · obtain ⟨cc, hsub, hmem, hcost, hledger⟩ := ih out _ hr hvd' (write_cheap (d := d) (v := v) hc)
          have hlen := recordCheap_length S d v cheap
          have hread : readPredCount isQZero 0 m (instSrcs (.copy d s)) = 1 := by
            simp [instSrcs, readPredCount, sumList, hm, hz.2.1, hpos, b2n]
          exact ⟨cc, (recordCheap_subset S d v cheap).trans hsub, hmem, by omega,
            by simpa [hallTokens, stepTokens, hs0, hm, hz, reverse_recordCheap, List.append_assoc] using hledger⟩
        · have hc' := write hc (ks' := cheap) (d := d) (v := v) (fun _ h => h) (by
            intro hq hl
            exact hc s v ⟨hpos, by exact Classical.byContradiction (fun h => hz ⟨by omega,hq,hl⟩)⟩ hm hq hl)
          obtain ⟨cc, hsub, hmem, hcost, hledger⟩ := ih out _ hr hvd' hc'
          exact ⟨cc, hsub, hmem, by omega,
            by simpa [hallTokens, stepTokens, hs0, hm, hz, reverse_recordCheap, List.append_assoc] using hledger⟩
      | mul d s t =>
        have hspos := (hsrc s (by simp [instSrcs])).1
        have htpos := (hsrc t (by simp [instSrcs])).1
        obtain ⟨v1, v2, p, hm1, hm2, hp, rfl⟩ := stepInst_mul_inv hs
        obtain ⟨_, hl, hq, hq0⟩ := polyMulChecked_props (hvd s v1 hm1) (hvd t v2 hm2) hp
        have hc' := write hc (ks' := cheap) (d := d) (v := p) (fun _ h => h) (fun _ hn => False.elim (hn hl))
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
          let past := extra.reverse ++ cheap
          have hsub : cheap ⊆ past := fun _ h => List.mem_append_right _ h
          have hnew : Known (fun a => 0 < a ∧ a ≤ S) past (memSet m d p) :=
            write hc (ks' := past) hsub (fun _ hn => False.elim (hn hl))
          obtain ⟨cc, hcsub, hmem, hcost, hledger⟩ := ih out _ hr hvd' hnew
          have h1 : lOfPoly v1 ∈ cc := by
            rcases operand_mem hc hspos hm1 hq1 hl1 with h | h
            · exact hcsub (List.mem_append_left _ (by rw [List.mem_reverse]; exact List.mem_append_left _ h))
            · exact hcsub (hsub h)
          have h2 : lOfPoly v2 ∈ cc := by
            rcases operand_mem hc htpos hm2 hq2 hl2 with h | h
            · exact hcsub (List.mem_append_left _ (by rw [List.mem_reverse]; exact List.mem_append_right _ h))
            · exact hcsub (hsub h)
          refine ⟨cc, hsub.trans hcsub, ?_, ?_, ?_⟩
          · intro w hm
            rcases List.mem_cons.mp hm with rfl | h
            · exact ⟨h1,h2⟩
            · exact hmem _ h
          · simp only [past, List.length_append, List.length_reverse] at hcost
            omega
          · simpa [past, hallTokens, stepTokens, hs0, hm1, hm2, memGet_memSet_eq, he, extra,
              List.reverse_append, List.append_assoc] using hledger
        · rename_i he
          obtain ⟨cc, hcsub, hmem, hcost, hledger⟩ := ih out _ hr hvd' hc'
          exact ⟨cc, hcsub, hmem, by omega,
            by simpa [hallTokens, stepTokens, hs0, hm1, hm2, memGet_memSet_eq, he] using hledger⟩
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
          obtain ⟨cc,hsub,hmem,hcost,hledger⟩ := ih out _ hr hvd' (write_cheap (d := d) (v := z) hc)
          have hzq := hz.1
          dsimp only [z] at hzq hcost hlen
          rw [ite_eq_left hzq]
          exact ⟨cc,(recordCheap_subset S d z cheap).trans hsub,hmem,by omega,
            by dsimp only [z] at hz hledger; simpa [hallTokens, stepTokens, hs0, memGet_memSet_eq, hz, reverse_recordCheap, List.append_assoc] using hledger⟩
        · have hc' := write hc (d := d) (v := z) (fun _ h => h) (fun hq hl => False.elim (hz ⟨hq,hl⟩))
          obtain ⟨cc,hsub,hmem,hcost,hledger⟩ := ih out _ hr hvd' hc'
          exact ⟨cc,hsub,hmem,by dsimp only [z] at hcost; omega,
            by dsimp only [z] at hz hledger; simpa [hallTokens, stepTokens, hs0, memGet_memSet_eq, hz, reverse_recordCheap, List.append_assoc] using hledger⟩

/-- Deduct all repeated contributions from the arrival budget. -/
theorem hall_cover_reuses (S : Nat) (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (initialMemory p) 0 p.ops = some (f,cf)) :
    let m := initialMemory p
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    ∃ cc : List LinVec, (∀ w ∈ ws, w.1 ∈ cc ∧ w.2 ∈ cc) ∧
      2 * cc.length + traceAddSubQZero m p.ops + 2 * hallTokenReuses S p ≤
        2 * (S + traceMulQZero S m p.ops + traceNonMulQZero 0 m p.ops + cancellationReads m p.ops) := by
  let m := initialMemory p
  let cheap := initialHallTokens S m
  have hc : Known (fun a => 0 < a ∧ a ≤ S) cheap m := by
    intro a v ha hm _ _
    exact List.mem_map.mpr ⟨a-1, List.mem_range.mpr (by omega), by rw [show a-1+1 = a by omega, hm]; rfl⟩
  obtain ⟨cc, _, hmem, hcost, hcc⟩ := hallScan S p.ops p.outputs cheap hr
    (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1) hc
  have hcLen : cheap.length = S := by simp [cheap, initialHallTokens]
  have hraw : cc = hallTokenLedger S p := hcc
  have hle := (uniqueDirections_sublist cc).length_le
  refine ⟨uniqueDirections cc, fun w hw => ⟨(mem_uniqueDirections _ _).mpr (hmem w hw).1,
    (mem_uniqueDirections _ _).mpr (hmem w hw).2⟩, ?_⟩
  rw [hallTokenReuses, ← hraw]
  omega

/-- A direction is present if some positive cheap cell has the same nonzero
linear projection and zero alternating quadratic projection. -/
def cheapPresent (S : Nat) (m : Mem) (x : LinVec) : Prop :=
  x ≠ vZero ∧ ∃ a v, 0 < a ∧ a ≤ S ∧ memGet m a = some v ∧ isQZero v ∧ lOfPoly v = x

private theorem entry_write {S d : Nat} {m : Mem} {v : Poly} {x : LinVec}
    (before : ¬ cheapPresent S m x) (after : cheapPresent S (memSet m d v) x) :
    (0 < d ∧ d ≤ S) ∧ isQZero v ∧ lOfPoly v ≠ vZero ∧ lOfPoly v = x := by
  obtain ⟨hx,a,w,ha,hs,hm,hq,he⟩ := after
  by_cases e : a = d
  · subst a
    rw [memGet_memSet_eq] at hm
    cases Option.some.inj hm
    exact ⟨⟨ha,hs⟩,hq,he ▸ hx,he⟩
  · exact False.elim (before ⟨hx,a,w,ha,hs,by simpa [memGet_memSet_ne _ _ e] using hm,hq,he⟩)

/-- Every actual re-entry records a token at its restoring write. -/
private theorem entry_token {S : Nat} {out : List Nat} {rest : List Inst} {i : Inst}
    {m next : Mem} {cost : Nat} {x : LinVec}
    (hdeg : ∀ a v, memGet m a = some v → ValidDeg v)
    (hs : stepInst m 0 i = some (next,cost))
    (before : ¬ cheapPresent S m x) (after : cheapPresent S next x) :
    x ∈ stepTokens S out rest m next i := by
  cases i with
  | copy d a =>
    have ha := (stepInst_srcs_pos hs).2 a (by simp [instSrcs])
    obtain ⟨v,hm,rfl⟩ := stepInst_copy_inv hs
    obtain ⟨hd,hq,hn,he⟩ := entry_write before after
    have high : S < a := by
      by_cases h : a ≤ S
      · exact False.elim (before ⟨he ▸ hn,a,v,ha.1,h,hm,hq,he⟩)
      · omega
    simp [stepTokens, hm, high, hq, recordCheap, hd, he, after.1]
  | mul d a b =>
    obtain ⟨v,w,z,hv,hw,hp,rfl⟩ := stepInst_mul_inv hs
    have hz := (polyMulChecked_props (hdeg _ _ hv) (hdeg _ _ hw) hp).2.1
    exact False.elim ((entry_write before after).2.2.1 hz)
  | add d a b | sub d a b =>
    obtain ⟨v,w,hv,hw,rfl⟩ := by first | exact stepInst_add_inv hs | exact stepInst_sub_inv hs
    obtain ⟨hd,hq,hn,he⟩ := entry_write before after
    simp [stepTokens, memGet_memSet_eq, hq, recordCheap, hd, he, after.1]

/-- An exact product read while the direction is absent contributes a token
at its actual source slot. -/
private theorem absent_exact_token {S a b d : Nat} {out : List Nat} {rest : List Inst}
    {m next : Mem} {v w z : Poly} {x : LinVec}
    (absent : ¬cheapPresent S m x) (nonzero : x ≠ vZero) (ha : 0 < a)
    (hv : memGet m a = some v) (hw : memGet m b = some w)
    (hz : memGet next d = some z) (hl : lOfPoly v = x) (hq : isQZero v)
    (exactProduct : d ∈ qLiveExactBefore next rest out ∧ qOfPoly z ≠ qZero) :
    x ∈ stepTokens S out rest m next (.mul d a b) := by
  have high : S < a := by
    by_cases h : a ≤ S
    · exact False.elim (absent ⟨nonzero,a,v,ha,h,hv,hq,hl⟩)
    · omega
  simp [stepTokens, hv, hw, hz, exactProduct, outside, high, hl]

private def required (m : Mem) (ops : List Inst) (out : List Nat) (x : LinVec) : Prop :=
  ∃ w ∈ collectEssMulWedgesExact m ops out, w.1 = x ∨ w.2 = x

/-- One occurrence per direction per instruction can discharge a pending loss. -/
private noncomputable def keepBatch (pay : LinVec → Prop) : List LinVec → List LinVec
  | [] => []
  | x :: xs =>
    if pay x then keepBatch (fun y => pay y ∧ y ≠ x) xs
    else x :: keepBatch pay xs

private theorem keepBatch_le (pay : LinVec → Prop) (xs : List LinVec) :
    (keepBatch pay xs).length ≤ xs.length := by
  induction xs generalizing pay with
  | nil => simp [keepBatch]
  | cons x xs ih =>
    by_cases h : pay x <;> simp [keepBatch, h]
    · exact Nat.le_trans (ih _) (Nat.le_succ _)
    · exact ih _

private theorem keepBatch_covers (past : List LinVec) (pay : LinVec → Prop)
    (xs : List LinVec) (hp : ∀ x, pay x → x ∈ past) :
    ∀ x ∈ xs, x ∈ past ∨ x ∈ keepBatch pay xs := by
  induction xs generalizing pay with
  | nil => simp
  | cons a xs ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · by_cases h : pay x
      · exact Or.inl (hp _ h)
      · exact Or.inr (by simp [keepBatch, h])
    · by_cases h : pay a
      · simpa [keepBatch, h] using ih (fun y => pay y ∧ y ≠ a) (fun y hy => hp y hy.1) x hx
      · rcases ih pay hp x hx with hx | hx
        · exact Or.inl hx
        · exact Or.inr (by simp [keepBatch, h, hx])

/-- For an open loss, a payment is either a recorded exact source read while
absent or a recorded restoring write with a later exact demand. -/
private def payment (S : Nat) (out : List Nat) (rest : List Inst) (m next : Mem)
    (i : Inst) (past : List LinVec) (pending : LinVec → Prop) (x : LinVec) : Prop :=
  x ∈ past ∧ pending x ∧ ¬ cheapPresent S m x ∧
    ((isMulInst i = true) ∨ (cheapPresent S next x ∧ required next rest out x))

private theorem keepBatch_lt (pay : LinVec → Prop) (xs : List LinVec)
    (x : LinVec) (hx : x ∈ xs) (hpay : pay x) :
    (keepBatch pay xs).length < xs.length := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    by_cases h : pay y
    · simp [keepBatch, h]
      exact Nat.lt_succ_of_le (keepBatch_le _ _)
    · have hy : x ∈ ys := (List.mem_cons.mp hx).resolve_left (fun e => h (e ▸ hpay))
      simpa [keepBatch, h] using ih hy

/-- The charged batch strictly shrinks when a pending exact-product
direction is restored and required by the suffix. -/
theorem reentry_payment {S : Nat} {out : List Nat} {rest : List Inst} {i : Inst}
    {m next : Mem} {cost : Nat} {past : List LinVec} {pending : LinVec → Prop} {x : LinVec}
    (hdeg : ∀ a v, memGet m a = some v → ValidDeg v)
    (hs : stepInst m 0 i = some (next,cost))
    (prior : x ∈ past) (loss : pending x)
    (before : ¬cheapPresent S m x) (after : cheapPresent S next x)
    (demand : required next rest out x) :
    (keepBatch (payment S out rest m next i past pending) (stepTokens S out rest m next i)).length <
      (stepTokens S out rest m next i).length :=
  keepBatch_lt _ _ _ (entry_token hdeg hs before after) ⟨prior,loss,before,Or.inr ⟨after,demand⟩⟩

/-- The charged batch strictly shrinks when a pending direction is read
from an expensive source of an exact product. -/
theorem exact_read_payment {S a b d : Nat} {out : List Nat} {rest : List Inst}
    {m next : Mem} {v w z : Poly} {past : List LinVec} {pending : LinVec → Prop} {x : LinVec}
    (prior : x ∈ past) (loss : pending x)
    (absent : ¬cheapPresent S m x) (nonzero : x ≠ vZero) (ha : 0 < a)
    (hv : memGet m a = some v) (hw : memGet m b = some w)
    (hz : memGet next d = some z) (hl : lOfPoly v = x) (hq : isQZero v)
    (exactProduct : d ∈ qLiveExactBefore next rest out ∧ qOfPoly z ≠ qZero) :
    (keepBatch (payment S out rest m next (.mul d a b) past pending)
      (stepTokens S out rest m next (.mul d a b))).length <
      (stepTokens S out rest m next (.mul d a b)).length :=
  keepBatch_lt _ _ _ (absent_exact_token absent nonzero ha hv hw hz hl hq exactProduct)
    ⟨prior,loss,absent,Or.inl rfl⟩

-- A resident operand always has a surviving entry at the next boundary.
private theorem retained_present {S : Nat} {out : List Nat} {rest : List Inst} {i : Inst}
    {m next : Mem} {cost : Nat} {past : List LinVec} {pending : LinVec → Prop} {x : LinVec}
    (hdeg : ∀ a v, memGet m a = some v → ValidDeg v)
    (hs : stepInst m 0 i = some (next,cost))
    (known : cheapPresent S m x → x ∈ past)
    (after : cheapPresent S next x) :
    x ∈ past ++ keepBatch (payment S out rest m next i past pending)
      (stepTokens S out rest m next i) := by
  by_cases h : cheapPresent S m x
  · exact List.mem_append_left _ (known h)
  · apply List.mem_append.mpr
    exact keepBatch_covers past _ _ (fun _ hp => hp.1) x (entry_token hdeg hs h after)

private noncomputable def retained (S : Nat) (out : List Nat) :
    Mem → List Inst → List LinVec → (LinVec → Prop) → List LinVec
  | _, [], past, _ => past
  | m, i :: rest, past, pending =>
    match stepInst m 0 i with
    | none => past
    | some (next, _) =>
      let tokens := stepTokens S out rest m next i
      let pay := payment S out rest m next i past pending
      let keep := keepBatch pay tokens
      let pending' := fun x =>
        (cheapPresent S m x ∧ ¬cheapPresent S next x) ∨
          (pending x ∧ ¬cheapPresent S next x ∧ ¬(x ∈ tokens ∧ pay x))
      retained S out next rest (past ++ keep) pending'

private theorem retained_budget (S : Nat) (out : List Nat) (ops : List Inst) :
    ∀ m past pending, let result := retained S out m ops past pending
      let ledger := past ++ hallTokens S out m ops
      result.length ≤ ledger.length ∧ ledger ⊆ result := by
  induction ops with
  | nil => simp [retained, hallTokens]
  | cons i rest ih =>
    intro m past pending
    cases h : stepInst m 0 i with
    | none => simp [retained, hallTokens, h]
    | some mc =>
      rcases mc with ⟨next, cost⟩
      let tokens := stepTokens S out rest m next i
      let pay := payment S out rest m next i past pending
      let keep := keepBatch pay tokens
      let pending' := fun x =>
        (cheapPresent S m x ∧ ¬cheapPresent S next x) ∨
          (pending x ∧ ¬cheapPresent S next x ∧ ¬(x ∈ tokens ∧ pay x))
      have aux := ih next (past ++ keep) pending'
      dsimp only at aux
      simp only [retained, hallTokens, h]
      change (retained S out next rest (past ++ keep) pending').length ≤
          (past ++ (tokens ++ hallTokens S out next rest)).length ∧
        past ++ (tokens ++ hallTokens S out next rest) ⊆ retained S out next rest (past ++ keep) pending'
      constructor
      · have hlen := keepBatch_le pay tokens
        change keep.length ≤ tokens.length at hlen
        simp only [List.length_append] at aux ⊢
        omega
      · intro x hx
        apply aux.2
        simp only [List.mem_append] at hx ⊢
        rcases hx with hx | hx | hx
        · exact Or.inl (Or.inl hx)
        · rcases keepBatch_covers past pay tokens (fun _ h => h.1) x hx with hx | hx
          · exact Or.inl (Or.inl hx)
          · exact Or.inl (Or.inr hx)
        · exact Or.inr hx

private noncomputable def retainedLedger (S : Nat) (p : Program) : List LinVec :=
  retained S p.outputs (initialMemory p) p.ops
    (initialHallTokens S (initialMemory p)).reverse (fun _ => False)

/-- The potential debits the first recorded payment for each last-copy loss
that is followed by an exact product demand. -/
noncomputable def lossCharges (S : Nat) (p : Program) : Nat :=
  (hallTokenLedger S p).length - (retainedLedger S p).length

private theorem uniqueDirections_nodup (xs : List LinVec) : (uniqueDirections xs).Nodup := by
  induction xs with
  | nil => simp [uniqueDirections]
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · simpa [uniqueDirections, h] using ih
    · simpa [uniqueDirections, h, List.nodup_cons, mem_uniqueDirections] using ih

/-- Each discharged last-copy obligation consumes a redundant Hall entry. -/
theorem lossCharges_le_reuses (S : Nat) (p : Program) :
    lossCharges S p ≤ hallTokenReuses S p := by
  have h := retained_budget S p.outputs p.ops (initialMemory p)
    (initialHallTokens S (initialMemory p)).reverse (fun _ => False)
  have hsub : uniqueDirections (hallTokenLedger S p) ⊆ retainedLedger S p :=
    fun _ hx => h.2 ((mem_uniqueDirections _ _).mp hx)
  have hlen := List.Nodup.length_le_of_subset (uniqueDirections_nodup _) hsub
  unfold lossCharges hallTokenReuses
  omega

/-- A single cover pays for the operand directions, ADD/SUB source ports,
and the charged last-copy losses. -/
theorem hall_cover_loss (S : Nat) (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (initialMemory p) 0 p.ops = some (f,cf)) :
    let m := initialMemory p
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    ∃ cc : List LinVec, (∀ w ∈ ws, w.1 ∈ cc ∧ w.2 ∈ cc) ∧
      2 * cc.length + traceAddSubQZero m p.ops + 2 * lossCharges S p ≤
        2 * (S + traceMulQZero S m p.ops + traceNonMulQZero 0 m p.ops + cancellationReads m p.ops) := by
  obtain ⟨cc, hmem, hcost⟩ := hall_cover_reuses S p hr
  have h := lossCharges_le_reuses S p
  exact ⟨cc, hmem, by omega⟩

/-- Match first cheap operand directions to arrivals while reserving one token
    for every quadratic-zero ADD/SUB source occurrence. -/
theorem hall_cover (S : Nat) (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    ∃ cc : List LinVec, (∀ w ∈ ws, w.1 ∈ cc ∧ w.2 ∈ cc) ∧
      2 * cc.length + traceAddSubQZero m p.ops ≤
        2 * (S + traceMulQZero S m p.ops + traceNonMulQZero 0 m p.ops + cancellationReads m p.ops) := by
  obtain ⟨cc,hmem,hcost⟩ := hall_cover_reuses S p hr
  dsimp only [initialMemory] at hcost
  exact ⟨cc, hmem, by omega⟩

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
