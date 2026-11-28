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

/-- A nonzero direction with zero quadratic projection resident at tier `S`. -/
def OperandAvailable (S : Nat) (m : Mem) (x : LinVec) : Prop :=
  ∃ a v, (0 < a ∧ a ≤ S) ∧ memGet m a = some v ∧ isQZero v ∧
    lOfPoly v ≠ vZero ∧ lOfPoly v = x

private def PastAvailable (S : Nat) (past : List Mem) (x : LinVec) : Prop :=
  ∃ m ∈ past, OperandAvailable S m x

/-- Charge one episode when a previously available operand direction enters
the cheap tier after an absence. A single write can return at most one direction. -/
noncomputable def returnAt (S : Nat) (past : List Mem) (m next : Mem) : Nat :=
  if ∃ x, PastAvailable S past x ∧ ¬ OperandAvailable S m x ∧ OperandAvailable S next x
  then 1 else 0

noncomputable def operandReturns (S : Nat) (past : List Mem) (m : Mem) : List Inst → Nat
  | [] => 0
  | i :: is => match stepInst m 0 i with
    | none => 0
    | some (next, _) => returnAt S past m next + operandReturns S (m :: past) next is

private def CoversPast (S : Nat) (past : List Mem) (cheap : List LinVec) : Prop :=
  ∀ x, PastAvailable S past x → x ∈ cheap

private theorem advancePast {S past cheap next} {m : Mem}
    (hp : CoversPast S past cheap) (hk : Known (fun a => 0 < a ∧ a ≤ S) cheap m)
    (hsub : cheap ⊆ next) : CoversPast S (m :: past) next := by
  intro x hx
  obtain ⟨n, hn, ha⟩ := hx
  rcases List.mem_cons.mp hn with rfl | hn
  · obtain ⟨a,v,ha,hm,hz,hl,rfl⟩ := ha
    exact hsub (hk a v ha hm hz hl)
  · exact hsub (hp _ ⟨n,hn,ha⟩)

private theorem arrives_of_write {S m d v x} (h₁ : ¬ OperandAvailable S m x)
    (h₂ : OperandAvailable S (memSet m d v) x) :
    (0 < d ∧ d ≤ S) ∧ isQZero v ∧ lOfPoly v ≠ vZero ∧ lOfPoly v = x := by
  obtain ⟨a,w,ha,hm,hz,hl,he⟩ := h₂
  by_cases hd : a = d
  · subst a
    rw [memGet_memSet_eq] at hm
    cases Option.some.inj hm
    exact ⟨ha,hz,hl,he⟩
  · rw [memGet_memSet_ne _ _ hd] at hm
    exact False.elim (h₁ ⟨a,w,ha,hm,hz,hl,he⟩)

private theorem noReturn {S past m d v}
    (h : (0 < d ∧ d ≤ S) → isQZero v → lOfPoly v ≠ vZero →
      OperandAvailable S m (lOfPoly v)) :
    returnAt S past m (memSet m d v) = 0 := by
  unfold returnAt
  split
  · rename_i he
    obtain ⟨x,_,h₁,h₂⟩ := he
    obtain ⟨ha,hq,hl,rfl⟩ := arrives_of_write h₁ h₂
    exact False.elim (h₁ (h ha hq hl))
  · rfl

private noncomputable def recordFresh (S d : Nat) (v : Poly) (cheap : List LinVec) :=
  if 0 < d ∧ d ≤ S ∧ lOfPoly v ∉ cheap then lOfPoly v :: cheap else cheap

private theorem recordFresh_subset (S d : Nat) (v : Poly) (cheap : List LinVec) :
    cheap ⊆ recordFresh S d v cheap := by
  intro x hx
  unfold recordFresh
  split
  · exact List.Mem.tail _ hx
  · exact hx

private theorem writeFresh {S d : Nat} {m : Mem} {v : Poly} {cheap : List LinVec}
    (hk : Known (fun a => 0 < a ∧ a ≤ S) cheap m) :
    Known (fun a => 0 < a ∧ a ≤ S) (recordFresh S d v cheap) (memSet m d v) := by
  intro a w ha hm hz hl
  by_cases he : a = d
  · subst a
    rw [memGet_memSet_eq] at hm
    cases Option.some.inj hm
    by_cases h : lOfPoly v ∈ cheap <;> simp [recordFresh, ha.1, ha.2, h]
  · rw [memGet_memSet_ne _ _ he] at hm
    exact recordFresh_subset S d v cheap (hk a w ha hm hz hl)

private theorem recordFresh_payment {S past m d v cheap} (hp : CoversPast S past cheap) :
    (recordFresh S d v cheap).length + returnAt S past m (memSet m d v) ≤ cheap.length + 1 := by
  unfold returnAt
  split
  · rename_i hr
    obtain ⟨x,hseen,h₁,h₂⟩ := hr
    obtain ⟨_,_,_,rfl⟩ := arrives_of_write h₁ h₂
    simp [recordFresh, hp _ hseen]
  · unfold recordFresh
    split <;> simp

private theorem hallScan (S : Nat) (ops : List Inst) :
    ∀ {m f : Mem} {c cf : Nat} (out : List Nat) (cheap : List LinVec) (past : List Mem),
      runOps m c ops = some (f,cf) →
      (∀ a v, memGet m a = some v → ValidDeg v) →
      Known (fun a => 0 < a ∧ a ≤ S) cheap m → CoversPast S past cheap →
      ∃ cc : List LinVec, cheap ⊆ cc ∧
        (∀ w ∈ collectEssMulWedgesExact m ops out, w.1 ∈ cc ∧ w.2 ∈ cc) ∧
        2 * (cc.length + operandReturns S past m ops) + traceAddSubQZero m ops ≤
          2 * (cheap.length + traceMulQZero S m ops +
            traceNonMulQZero 0 m ops + cancellationReads m ops) := by
  induction ops with
  | nil =>
    intro m f c cf out cheap past _ _ _ _
    exact ⟨cheap, fun _ h => h, by simp [collectEssMulWedgesExact],
      by simp [traceMulQZero, traceNonMulQZero, cancellationReads, traceAddSubQZero, operandReturns]⟩
  | cons inst rest ih =>
    intro m f c cf out cheap past hr hvd hc hPast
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
        simp only [operandReturns, collectEssMulWedgesExact, traceMulQZero, traceNonMulQZero, cancellationReads, traceAddSubQZero, isAddSub,
          isMulInst, hs0, Bool.false_eq_true, ite_false, Nat.zero_add]
        by_cases hz : S < s ∧ isQZero v ∧ lOfPoly v ≠ vZero
        · obtain ⟨cc, hsub, hmem, hcost⟩ := ih out _ (m :: past) hr hvd' (writeFresh (d := d) (v := v) hc)
            (advancePast hPast hc (recordFresh_subset S d v cheap))
          have hlen := recordFresh_payment (m := m) (d := d) (v := v) hPast
          have hread : readPredCount isQZero 0 m (instSrcs (.copy d s)) = 1 := by
            simp [instSrcs, readPredCount, sumList, hm, hz.2.1, hpos, b2n]
          exact ⟨cc, (recordFresh_subset S d v cheap).trans hsub, hmem, by omega⟩
        · have hc' := write hc (ks' := cheap) (d := d) (v := v) (fun _ h => h) (by
            intro hq hl
            exact hc s v ⟨hpos, by exact Classical.byContradiction (fun h => hz ⟨by omega,hq,hl⟩)⟩ hm hq hl)
          obtain ⟨cc, hsub, hmem, hcost⟩ := ih out _ (m :: past) hr hvd' hc' (advancePast hPast hc (fun _ h => h))
          have hzero := noReturn (S := S) (past := past) (d := d) (v := v) (m := m)
            (fun _ hq hl => ⟨s,v,⟨hpos, Nat.le_of_not_gt (fun h => hz ⟨h,hq,hl⟩)⟩,hm,hq,hl,rfl⟩)
          exact ⟨cc, hsub, hmem, by rw [hzero]; omega⟩
      | mul d s t =>
        have hspos := (hsrc s (by simp [instSrcs])).1
        have htpos := (hsrc t (by simp [instSrcs])).1
        obtain ⟨v1, v2, p, hm1, hm2, hp, rfl⟩ := stepInst_mul_inv hs
        obtain ⟨_, hl, hq, hq0⟩ := polyMulChecked_props (hvd s v1 hm1) (hvd t v2 hm2) hp
        have hc' := write hc (ks' := cheap) (d := d) (v := p) (fun _ h => h) (fun _ hn => False.elim (hn hl))
        obtain ⟨cc, hcsub, hmem, hcost⟩ := ih out _ (m :: past) hr hvd' hc' (advancePast hPast hc (fun _ h => h))
        simp only [operandReturns, collectEssMulWedgesExact, traceMulQZero, traceNonMulQZero, cancellationReads, traceAddSubQZero, isAddSub,
          isMulInst, Bool.false_eq_true, ite_false, hs0, hm1, hm2, memGet_memSet_eq, ite_true, Nat.zero_add]
        have hzero := noReturn (S := S) (past := past) (d := d) (v := p) (m := m)
          (fun _ _ hn => False.elim (hn hl))
        rw [hzero]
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
        simp only [operandReturns, collectEssMulWedgesExact, traceMulQZero, traceNonMulQZero, cancellationReads,
          traceAddSubQZero, isAddSub, isMulInst, hs0, instSrcs, memGet_memSet_eq,
          Option.map_some, Option.getD_some, Bool.false_eq_true, ite_false, ite_true,
          Nat.zero_add, decide_eq_true_eq]
        by_cases hz : isQZero z ∧ lOfPoly z ≠ vZero
        · have hlen := recordFresh_payment (m := m) (d := d) (v := z) hPast
          have hpay := pairPayment hp ht hu hv hq hl hz.1 hz.2
          obtain ⟨cc,hsub,hmem,hcost⟩ := ih out _ (m :: past) hr hvd' (writeFresh (d := d) (v := z) hc)
            (advancePast hPast hc (recordFresh_subset S d z cheap))
          have hzq := hz.1
          dsimp only [z] at hzq hcost hlen
          rw [ite_eq_left hzq]
          exact ⟨cc,(recordFresh_subset S d z cheap).trans hsub,hmem,by omega⟩
        · have hc' := write hc (d := d) (v := z) (fun _ h => h) (fun hq hl => False.elim (hz ⟨hq,hl⟩))
          obtain ⟨cc,hsub,hmem,hcost⟩ := ih out _ (m :: past) hr hvd' hc' (advancePast hPast hc (fun _ h => h))
          have hzero := noReturn (S := S) (past := past) (d := d) (v := z) (m := m)
            (fun _ hq hl => False.elim (hz ⟨hq,hl⟩))
          exact ⟨cc,hsub,hmem,by dsimp only [z] at hcost hzero; rw [hzero]; omega⟩

/-- Match first cheap operand directions to arrivals while reserving one token
    for every quadratic-zero ADD/SUB source occurrence. -/
theorem hall_cover_returns (S : Nat) (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    ∃ cc : List LinVec, (∀ w ∈ ws, w.1 ∈ cc ∧ w.2 ∈ cc) ∧
      2 * (cc.length + operandReturns S [] m p.ops) + traceAddSubQZero m p.ops ≤
        2 * (S + traceMulQZero S m p.ops + traceNonMulQZero 0 m p.ops + cancellationReads m p.ops) := by
  let m := List.zip p.inputs (symbolicInputs 4)
  let cheap := (List.range S).map (fun i => lOfPoly ((memGet m (i+1)).getD []))
  have hc : Known (fun a => 0 < a ∧ a ≤ S) cheap m := by
    intro a v ha hm _ _
    exact List.mem_map.mpr ⟨a-1, List.mem_range.mpr (by omega), by rw [show a-1+1 = a by omega, hm]; rfl⟩
  obtain ⟨cc, _, hmem, hcost⟩ := hallScan S p.ops p.outputs cheap [] hr
    (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1) hc (by simp [CoversPast, PastAvailable])
  exact ⟨cc, hmem, by simpa only [show cheap.length = S by simp [cheap]] using hcost⟩

/-- Match first cheap operand directions to arrivals while reserving one token
    for every quadratic-zero ADD/SUB source occurrence. -/
theorem hall_cover (S : Nat) (p : Program) {f : Mem} {cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    ∃ cc : List LinVec, (∀ w ∈ ws, w.1 ∈ cc ∧ w.2 ∈ cc) ∧
      2 * cc.length + traceAddSubQZero m p.ops ≤
        2 * (S + traceMulQZero S m p.ops + traceNonMulQZero 0 m p.ops + cancellationReads m p.ops) := by
  obtain ⟨cc, hmem, hcost⟩ := hall_cover_returns S p hr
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

/-- Include both the initial and final boundaries of a successful trace. -/
def operandBoundaries (m : Mem) : List Inst → List Mem
  | [] => [m]
  | i :: is => m :: match stepInst m 0 i with
    | none => []
    | some (next, _) => operandBoundaries next is

/-- The boundaries strictly before the end of a successful segment. -/
def operandHistory (past : List Mem) (m : Mem) : List Inst → List Mem
  | [] => past
  | i :: is => match stepInst m 0 i with
    | none => past
    | some (next, _) => operandHistory (m :: past) next is

theorem operandReturns_append (S : Nat) (past : List Mem) (pre tail : List Inst)
    {m cut : Mem} {c cc : Nat} (hr : runOps m c pre = some (cut,cc)) :
    operandReturns S past m (pre ++ tail) =
      operandReturns S past m pre + operandReturns S (operandHistory past m pre) cut tail := by
  induction pre generalizing m cut c cc past with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    have he := hr.1
    subst cut
    simp [operandReturns, operandHistory]
  | cons i is ih =>
    unfold runOps at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some mc =>
      rcases mc with ⟨next, cn⟩
      rw [hs] at hr
      obtain ⟨_,hs0⟩ := stepInst_zero_of_some hs
      simp only [List.cons_append, operandReturns, operandHistory, hs0]
      rw [ih (m :: past) hr, Nat.add_assoc]

theorem operandHistory_contains (past : List Mem) (pre : List Inst)
    {m cut : Mem} {c cc : Nat} (hr : runOps m c pre = some (cut,cc)) :
    past ⊆ operandHistory past m pre ∧
      ∀ b ∈ operandBoundaries m pre, b = cut ∨ b ∈ operandHistory past m pre := by
  induction pre generalizing m cut c cc past with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    have he := hr.1
    subst cut
    simp [operandHistory, operandBoundaries]
  | cons i is ih =>
    unfold runOps at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some mc =>
      rcases mc with ⟨next, cn⟩
      rw [hs] at hr
      obtain ⟨_,hs0⟩ := stepInst_zero_of_some hs
      simp only [operandHistory, operandBoundaries, hs0]
      obtain ⟨hp, hb⟩ := ih (m :: past) hr
      exact ⟨fun _ h => hp (List.mem_cons_of_mem _ h), fun b h =>
        (List.mem_cons.mp h).elim (fun e => Or.inr (hp (e ▸ List.mem_cons_self)))
          (hb b)⟩

private theorem step_writes_one {m next : Mem} {c : Nat} {i : Inst}
    (hs : stepInst m 0 i = some (next,c)) : ∃ d v, next = memSet m d v := by
  cases i with
  | copy d s => obtain ⟨v,_,h⟩ := stepInst_copy_inv hs; exact ⟨d,v,h⟩
  | add d s t => obtain ⟨u,v,_,_,h⟩ := stepInst_add_inv hs; exact ⟨d,polyAdd u v,h⟩
  | sub d s t => obtain ⟨u,v,_,_,h⟩ := stepInst_sub_inv hs; exact ⟨d,polySub u v,h⟩
  | mul d s t => obtain ⟨_,_,v,_,_,_,h⟩ := stepInst_mul_inv hs; exact ⟨d,v,h⟩

private theorem missing_le_returns (S : Nat) (tail : List Inst) :
    ∀ (past : List Mem) (m : Mem) (xs : List LinVec),
      xs.Nodup →
      (∀ x ∈ xs, PastAvailable S past x ∧ ¬ OperandAvailable S m x ∧
        ∃ b ∈ operandBoundaries m tail, OperandAvailable S b x) →
      xs.length ≤ operandReturns S past m tail := by
  induction tail with
  | nil =>
    intro past m xs _ h
    cases xs with
    | nil => simp
    | cons x xs =>
      obtain ⟨_,hn,b,hb,he⟩ := h x (by simp)
      simp [operandBoundaries] at hb
      exact False.elim (hn (hb ▸ he))
  | cons i tail ih =>
    intro past m xs hnd h
    cases hs : stepInst m 0 i with
    | none =>
      cases xs with
      | nil => simp
      | cons x xs =>
        obtain ⟨_,hn,b,hb,he⟩ := h x (by simp)
        simp [operandBoundaries, hs] at hb
        exact False.elim (hn (hb ▸ he))
    | some mc =>
      rcases mc with ⟨next,c⟩
      let missing := xs.filter (fun x => decide (¬ OperandAvailable S next x))
      have hm : ∀ x, x ∈ missing ↔ x ∈ xs ∧ ¬ OperandAvailable S next x := by
        intro x
        simp [missing]
      have hrest := ih (m :: past) next missing (hnd.filter _) (by
        intro x hx
        obtain ⟨hx,hnext⟩ := (hm x).mp hx
        obtain ⟨⟨old, ho, hav⟩,habs,b,hb,hba⟩ := h x hx
        refine ⟨⟨old,List.mem_cons_of_mem _ ho,hav⟩,hnext,b,?_,hba⟩
        simp only [operandBoundaries, hs, List.mem_cons] at hb
        exact hb.elim (fun e => False.elim (habs (e ▸ hba))) id)
      simp only [operandReturns, hs]
      by_cases he : ∃ x ∈ xs, OperandAvailable S next x
      · obtain ⟨x,hx,ha⟩ := he
        have hret : returnAt S past m next = 1 := by
          obtain ⟨hp,hn,_⟩ := h x hx
          unfold returnAt
          rw [if_pos ⟨x,hp,hn,ha⟩]
        obtain ⟨d,v,rfl⟩ := step_writes_one hs
        have hvx := (arrives_of_write (h x hx).2.1 ha).2.2.2
        have hsub : xs ⊆ x :: missing := by
          intro y hy
          by_cases hva : OperandAvailable S (memSet m d v) y
          · have hvy := (arrives_of_write (h y hy).2.1 hva).2.2.2
            exact List.mem_cons.mpr (Or.inl (hvy.symm.trans hvx))
          · exact List.mem_cons_of_mem _ ((hm y).2 ⟨hy,hva⟩)
        have hlen := hnd.length_le_of_subset hsub
        simp only [List.length_cons] at hlen
        omega
      · have hsub : xs ⊆ missing := fun x hx => (hm x).2 ⟨hx, fun hv => he ⟨x,hx,hv⟩⟩
        have hlen := hnd.length_le_of_subset hsub
        omega

/-- Occupied cells cannot hold an operand at the cut. Every crossing direction
    missing there must enter again, whether loaded or recomputed. -/
theorem overlap_with_occupied_le_returns (S : Nat) (past : List Mem) (cut : Mem)
    (tail : List Inst) (xs : List LinVec) (hnd : xs.Nodup)
    (occupied : List Nat) (hocc : occupied.Nodup)
    (haddr : ∀ a ∈ occupied, 0 < a ∧ a ≤ S)
    (hblocked : ∀ a ∈ occupied, ∀ v, memGet cut a = some v →
      isQZero v → lOfPoly v = vZero)
    (hx : ∀ x ∈ xs,
      (∃ b ∈ cut :: past, OperandAvailable S b x) ∧
      (∃ b ∈ operandBoundaries cut tail, OperandAvailable S b x)) :
    xs.length + occupied.length ≤ S + operandReturns S past cut tail := by
  let missing := xs.filter (fun x => decide (¬ OperandAvailable S cut x))
  have hm := missing_le_returns S tail past cut missing (hnd.filter _) (by
    intro x hxm
    have ⟨hmem,habs⟩ : x ∈ xs ∧ ¬ OperandAvailable S cut x := by simpa [missing] using hxm
    obtain ⟨⟨b,hb,hba⟩,hf⟩ := hx x hmem
    refine ⟨⟨b,?_,hba⟩,habs,hf⟩
    exact (List.mem_cons.mp hb).elim (fun e => False.elim (habs (e ▸ hba))) id)
  let slots := (List.range S).map (· + 1)
  have hslot (a : Nat) (ha : 0 < a ∧ a ≤ S) : a ∈ slots :=
    List.mem_map.mpr ⟨a-1,List.mem_range.mpr (by omega),by omega⟩
  let free := slots.filter (fun a => decide (a ∉ occupied))
  let cells := free.map (fun a => lOfPoly ((memGet cut a).getD []))
  have hsub : xs ⊆ cells ++ missing := by
    intro x hmem
    by_cases ha : OperandAvailable S cut x
    · obtain ⟨a,v,ha,hget,hq,hn,hval⟩ := ha
      have ho : a ∉ occupied := fun h => hn (hblocked a h v hget hq)
      apply List.mem_append_left
      apply List.mem_map.mpr
      exact ⟨a, List.mem_filter.mpr ⟨hslot a ha, decide_eq_true ho⟩, by rw [hget]; exact hval⟩
    · exact List.mem_append_right _ (by simp [missing,hmem,ha])
  have hlen := hnd.length_le_of_subset hsub
  have hoccLen : occupied.length ≤ (slots.filter (fun a => decide (a ∈ occupied))).length :=
    hocc.length_le_of_subset (fun a ha =>
      List.mem_filter.mpr ⟨hslot a (haddr a ha), decide_eq_true ha⟩)
  have hsum := filter_partition_length
    (fun a : Nat => decide (a ∉ occupied)) (fun a => decide (a ∈ occupied)) slots
    (by intro a _; by_cases haa : a ∈ occupied <;> simp [haa])
  simp only [List.length_append, cells, List.length_map] at hlen
  change slots.length = free.length + _ at hsum
  have hslots : slots.length = S := by simp [slots]
  omega

/-- A nonzero quadratic in a cheap cell is a fifth obligation when four distinct
    operand intervals cross the post-write cut. -/
theorem occupied_product_return (S : Nat) (past : List Mem) (cut : Mem)
    (tail : List Inst) (xs : List LinVec) (hnd : xs.Nodup) (hfull : S ≤ xs.length)
    {d : Nat} {v : Poly} (hd : 0 < d ∧ d ≤ S) (hm : memGet cut d = some v)
    (hq : isQNonZero v)
    (hx : ∀ x ∈ xs,
      (∃ b ∈ cut :: past, OperandAvailable S b x) ∧
      (∃ b ∈ operandBoundaries cut tail, OperandAvailable S b x)) :
    1 ≤ operandReturns S past cut tail := by
  have h := overlap_with_occupied_le_returns S past cut tail xs hnd [d] (by simp)
    (by intro a ha; simpa using (show a = d → 0 < a ∧ a ≤ S from fun e => e ▸ hd) (by simpa using ha))
    (by
      intro a ha w hw hz
      have he : a = d := by simpa using ha
      subst a
      rw [hm] at hw
      cases Option.some.inj hw
      exact False.elim (hq hz)) hx
  simp only [List.length_cons, List.length_nil] at h
  omega

/-- At a cut, all but at most `S` crossing directions must return in the
following segment. An earlier sighting may be at the cut itself. -/
theorem overlap_le_returns (S : Nat) (past : List Mem) (cut : Mem) (tail : List Inst)
    (xs : List LinVec) (hnd : xs.Nodup)
    (hx : ∀ x ∈ xs,
      (∃ b ∈ cut :: past, OperandAvailable S b x) ∧
      (∃ b ∈ operandBoundaries cut tail, OperandAvailable S b x)) :
    xs.length ≤ S + operandReturns S past cut tail := by
  simpa using overlap_with_occupied_le_returns S past cut tail xs hnd [] (by simp)
    (by simp) (by simp) hx

/-- A partition into windows whose cut is crossed by a list of distinct
operand directions. Each window contributes its excess over (S). -/
inductive OperandWindows (S : Nat) : List Mem → Mem → Nat → List Inst → Nat → Prop
  | done (past : List Mem) (m : Mem) (c : Nat) (rest : List Inst) :
      OperandWindows S past m c rest 0
  | more {past : List Mem} {m cut exit : Mem} {c cc ec : Nat}
      {before after rest : List Inst} {xs : List LinVec} {deficit : Nat}
      (hbefore : runOps m c before = some (cut,cc))
      (hafter : runOps cut cc after = some (exit,ec))
      (distinct : xs.Nodup)
      {occupied : List Nat} (occupiedDistinct : occupied.Nodup)
      (occupiedAddr : ∀ a ∈ occupied, 0 < a ∧ a ≤ S)
      (occupiedValue : ∀ a ∈ occupied, ∀ v, memGet cut a = some v →
        isQZero v → lOfPoly v = vZero)
      (crossing : ∀ x ∈ xs,
        (∃ b ∈ operandBoundaries m before, OperandAvailable S b x) ∧
        (∃ b ∈ operandBoundaries cut after, OperandAvailable S b x))
      (next : OperandWindows S
        (operandHistory (operandHistory past m before) cut after) exit ec rest deficit) :
      OperandWindows S past m c (before ++ (after ++ rest)) ((xs.length + occupied.length - S) + deficit)

/-- The two return charges from disjoint windows cannot use the same
instruction. The same direction may help witness both charges. -/
theorem OperandWindows.le_returns {S : Nat} {past : List Mem} {m : Mem} {c : Nat}
    {ops : List Inst} {deficit : Nat} (h : OperandWindows S past m c ops deficit) :
    deficit ≤ operandReturns S past m ops := by
  induction h with
  | done => exact Nat.zero_le _
  | @more past m cut exit c cc ec before after rest xs deficit hbefore hafter hnd occupied hocc haddr hblocked hx _ ih =>
    rw [operandReturns_append S past before _ hbefore,
      operandReturns_append S (operandHistory past m before) after rest hafter]
    have hhist := (operandHistory_contains past before hbefore).2
    have hcut := overlap_with_occupied_le_returns S (operandHistory past m before) cut after xs hnd
      occupied hocc haddr hblocked (by
      intro x hmem
      obtain ⟨⟨b,hb,hba⟩,hf⟩ := hx x hmem
      refine ⟨⟨b,List.mem_cons.mpr (hhist b hb),hba⟩,hf⟩)
    omega

end Matmul4x4.Proofs.CheapScan
