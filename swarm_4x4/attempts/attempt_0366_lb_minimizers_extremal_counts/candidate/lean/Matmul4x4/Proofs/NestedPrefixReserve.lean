import Matmul4x4.Proofs.NestedKernel
import Matmul4x4.Proofs.NestedPivotResidency

namespace Matmul4x4.Proofs.NestedPrefixReserve

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.DependencyPaths
open Matmul4x4.Proofs.RankLossPivots Matmul4x4.Proofs.RankLossBoundary
open Matmul4x4.Proofs.SuffixTrace Matmul4x4.Proofs.FourUse
open Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.LoomisWhitney
open Matmul4x4.Proofs.CutwidthM1 Matmul4x4.Proofs.NestedKernel

private def project (dual : QuadForm → Bool) (v : Poly) (j : Nat) : Bool :=
  if hj : j < 32 then lOfPoly v ⟨j,hj⟩ else if j = 32 then dual (qOfPoly v) else false

private theorem project_add {dual : QuadForm → Bool}
    (add : ∀ x y, dual (qAdd x y) = bxor (dual x) (dual y))
    (x y : Poly) : project dual (polyAdd x y) = portSpace.add (project dual x) (project dual y) := by
  funext j
  by_cases hj : j < 32 <;> by_cases hk : j = 32 <;>
    simp [project, hj, hk, portSpace, lOfPoly_polyAdd, qOfPoly_polyAdd, vAdd, add, bxor]

private theorem project_sub {dual : QuadForm → Bool}
    (add : ∀ x y, dual (qAdd x y) = bxor (dual x) (dual y))
    (x y : Poly) : project dual (polySub x y) = portSpace.add (project dual x) (project dual y) := by
  funext j
  by_cases hj : j < 32 <;> by_cases hk : j = 32 <;>
    simp [project, hj, hk, portSpace, lOfPoly_polySub, qOfPoly_polySub, vAdd, add, bxor]

private theorem project_linear (dual : QuadForm → Bool) (v : Poly) :
    linearPart (project dual v) = linearPorts (lOfPoly v) := by
  funext j
  by_cases hj : j < 32 <;> simp [linearPart, project, linearPorts, hj]

private theorem project_zero (dual : QuadForm → Bool) (v : Poly)
    (hl : lOfPoly v = vZero) (hq : dual (qOfPoly v) = false) :
    project dual v = portSpace.zero := by
  funext j
  by_cases hj : j < 32 <;> simp [project, hj, hl, hq, vZero, portSpace]

private theorem project_unit (dual : QuadForm → Bool) (v : Poly)
    (hl : lOfPoly v = vZero) (hq : dual (qOfPoly v) = true) :
    project dual v = unitPort 32 := by
  funext j
  by_cases hj : j < 32
  · simp [project, hj, hl, vZero, unitPort, beq_false_of_ne' (show 32 ≠ j by omega)]
  · by_cases hk : j = 32
    · subst j; simp [project, hq, unitPort]
    · simp [project, hj, hk, unitPort, beq_false_of_ne' (Ne.symm hk)]

private theorem linear_add (x y : LinVec) :
    linearPorts (vAdd x y) = portSpace.add (linearPorts x) (linearPorts y) := by
  funext j
  by_cases hj : j < 32 <;> simp [linearPorts, portSpace, vAdd, hj] <;> rfl

private theorem unit_eq (i : Fin 32) : linearPorts (unitVec i) = unitPort i := by
  funext j
  by_cases hj : j < 32
  · change (if h : j < 32 then ((⟨j,h⟩ : Fin 32) == i) else false) = (i.val == j)
    rw [dite_eq_left hj]
    exact BEq.comm
  · simp [linearPorts, unitPort, hj, beq_false_of_ne' (show i.val ≠ j by omega)]

private theorem run_join (a b : List Inst) {m n f : Mem} {c d cf : Nat}
    (ha : runOps m c a = some (n,d)) (hb : runOps n d b = some (f,cf)) :
    runOps m c (a ++ b) = some (f,cf) := by
  induction a generalizing m c with
  | nil => simp [runOps] at ha; obtain ⟨rfl,rfl⟩ := ha; exact hb
  | cons i ops ih =>
    simp only [runOps] at ha
    cases hs : stepInst m c i with
    | none => simp [hs] at ha
    | some state =>
      obtain ⟨next, cn⟩ := state
      simpa only [List.cons_append, runOps, hs] using ih (by simpa [hs] using ha)

/-- All linear suffix reads are supported by the starting registers,
regardless of subsequent multiplications. -/
private theorem full_linear (gs : List (Nat → Bool)) {m n f : Mem} {c d cf : Nat}
    (back post : List Inst) (hback : runOps m c back = some (n,d))
    (hpost : runOps n d post = some (f,cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hstart : ∀ a ∈ allSrcs (back ++ post), ∀ v, memGet m a = some v →
      InSpan portSpace gs (linearPorts (lOfPoly v)))
    (hspan : ∀ u, InSpan linXorMod (pureReads n post) (unitVec u)) :
    ∀ i, i < 32 → InSpan portSpace gs (unitPort i) := by
  obtain ⟨_, reads⟩ := replay_ports (fun v => linearPorts (lOfPoly v))
    (fun x y => by simp only [lOfPoly_polyAdd, linear_add])
    (fun x y => by simp only [lOfPoly_polySub, linear_add])
    [] gs (by simp) (back ++ post) [] (run_join back post hback hpost) (by
      intro pre i rest m₁ m₂ c₁ c₂ _ hpre hstep hm v hv
      have hvd := runOps_preserves_validDeg pre hpre hd
      cases i with
      | copy | add | sub => contradiction
      | mul a b e =>
        obtain ⟨x,y,w,hx,hy,hw,rfl⟩ := stepInst_mul_inv hstep
        simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
        subst v
        change InSpan portSpace [] (linearPorts (lOfPoly w))
        rw [(polyMulChecked_props (hvd _ _ hx) (hvd _ _ hy) hw).2.1]
        have hz : linearPorts vZero = portSpace.zero := by
          funext j; simp [linearPorts, vZero, portSpace]
        rw [hz]
        exact inSpan_zero portSpace []) (by
      intro a ha v hv
      apply hstart _ _ _ hv
      simpa using liveAt_sub_allSrcs_append_outs (back ++ post) [] ha)
  intro i hi
  rw [← unit_eq ⟨i,hi⟩]
  obtain ⟨mask,_,he⟩ := hspan ⟨i,hi⟩
  rw [← he]
  apply linearPorts_comb_span
  intro v hv
  obtain ⟨pre,j,rest,m₀,c₀,a,w,hs,hp,ha,hw,_,rfl⟩ := reads_source hpost hv
  have hs' : back ++ post = (back ++ pre) ++ j :: rest := by rw [hs, List.append_assoc]
  exact reads _ _ _ _ _ _ _ hs' (run_join back pre hback hp) ha hw

/-- If no multiplication writes a readable register in this segment,
all its readable register projections stay in the starting span. -/
private theorem prefix_span (dual : QuadForm → Bool)
    (add : ∀ x y, dual (qAdd x y) = bxor (dual x) (dual y))
    (regs : List Nat) (gs : List (Nat → Bool)) (ops : List Inst)
    {m f : Mem} {c cf : Nat} (run : runOps m c ops = some (f,cf))
    (src : ∀ a ∈ allSrcs ops, a ∈ regs)
    (dst : ∀ i ∈ ops, isMulInst i = true → instDst i ∉ regs)
    (initial : ∀ a ∈ regs, ∀ v, memGet m a = some v → InSpan portSpace gs (project dual v)) :
    ∀ a ∈ regs, ∀ v, memGet f a = some v → InSpan portSpace gs (project dual v) := by
  induction ops generalizing m c with
  | nil =>
    simp [runOps] at run
    obtain ⟨rfl,_⟩ := run
    exact initial
  | cons i tail ih =>
    simp only [runOps] at run
    cases hs : stepInst m c i with
    | none => simp [hs] at run
    | some state =>
      obtain ⟨n,cn⟩ := state
      rw [hs] at run
      apply ih run (fun a ha => src a (List.mem_append_right _ ha))
        (fun j hj => dst j (List.Mem.tail _ hj))
      intro a ha v hv
      by_cases he : a = instDst i
      · subst a
        exact step_project (project dual) (project_add add) (project_sub add)
          [] gs (by simp) hs
          (fun hm => False.elim (dst i (List.Mem.head _) hm ha))
          (fun b w hb hw => initial b (src b (List.mem_append_left _ hb)) w hw) hv
      · exact initial a ha v (by rwa [stepInst_other_eq hs he] at hv)

private theorem split_last {α : Type} (xs : List α) (keep : α → Prop) :
    (∀ x ∈ xs, ¬ keep x) ∨
      ∃ pre x tail, xs = pre ++ x :: tail ∧ keep x ∧ ∀ y ∈ tail, ¬ keep y := by
  induction xs with
  | nil => exact Or.inl (by simp)
  | cons x xs ih =>
    rcases ih with h | ⟨pre,y,tail,he,hy,ht⟩
    · by_cases hx : keep x
      · exact Or.inr ⟨[],x,xs,rfl,hx,h⟩
      · exact Or.inl (by simpa [hx] using h)
    · exact Or.inr ⟨x :: pre,y,tail,by simp [he],hy,ht⟩


private theorem separate_quad (q target : QuadForm) (nz : target ≠ qZero) (ne : target ≠ q) :
    ∃ dual : QuadForm → Bool, dual qZero = false ∧ dual q = false ∧ dual target = true ∧
      ∀ x y, dual (qAdd x y) = bxor (dual x) (dual y) := by
  classical
  obtain ⟨r,s,hrs⟩ : ∃ r s, target r s = true := by
    apply Classical.byContradiction
    intro h
    apply nz
    funext r s
    cases hb : target r s
    · rfl
    · exact False.elim (h ⟨r,s,hb⟩)
  by_cases hq : q r s = false
  · exact ⟨fun x => x r s, rfl, hq, hrs, fun _ _ => rfl⟩
  have hqt : q r s = true := by cases h : q r s <;> simp_all
  obtain ⟨u,v,huv⟩ : ∃ u v, target u v ≠ q u v := by
    apply Classical.byContradiction
    intro h
    apply ne
    funext u v
    apply Classical.byContradiction
    intro hne
    exact h ⟨u,v,hne⟩
  by_cases hq' : q u v = false
  · have ht : target u v = true := by cases h : target u v <;> simp_all
    exact ⟨fun x => x u v, rfl, hq', ht, fun _ _ => rfl⟩
  · have hqt' : q u v = true := by cases h : q u v <;> simp_all
    have ht : target u v = false := by cases h : target u v <;> simp_all
    refine ⟨fun x => bxor (x r s) (x u v), rfl, ?_, ?_, ?_⟩
    · dsimp only; rw [hqt, hqt']; rfl
    · dsimp only; rw [hrs, ht]; rfl
    · intro x y
      simp only [qAdd]
      cases x r s <;> cases x u v <;> cases y r s <;> cases y u v <;> rfl

private theorem mul_value {i : Inst} {m n : Mem} {c d : Nat}
    (step : stepInst m c i = some (n,d)) (hm : isMulInst i = true)
    (deg : ∀ a v, memGet m a = some v → ValidDeg v) :
    ∃ v, memGet n (instDst i) = some v ∧ lOfPoly v = vZero ∧ ImDimLe (qOfPoly v) 2 := by
  cases i with
  | copy | add | sub => contradiction
  | mul dest x y =>
    obtain ⟨u,v,w,hu,hv,hw,rfl⟩ := stepInst_mul_inv step
    have props := polyMulChecked_props (deg _ _ hu) (deg _ _ hv) hw
    refine ⟨w, by simp [instDst, memGet_memSet_eq], props.2.1, ?_⟩
    rw [props.2.2.1]
    exact imDimLe_wedge _ _

private theorem output_after_prefix (inputs regs : List Nat) (before after post : List Inst)
    {m n f : Mem} {c d cf : Nat} {i : Inst} {a : Nat} {target : Poly}
    (runBefore : runOps (List.zip inputs (symbolicInputs 4)) 0 before = some (m,c))
    (write : stepInst m c i = some (n,d))
    (writer : instDst i = a)
    (hvalue : memGet n a = some target)
    (runAfter : runOps n d after = some (f,cf))
    (runPost : ∃ fin cost, runOps f cf post = some (fin,cost))
    (hspan : ∀ u, InSpan linXorMod (pureReads f post) (unitVec u))
    (src : ∀ b ∈ allSrcs (before ++ i :: (after ++ post)), b ∈ regs)
    (hsize : regs.length ≤ 33)
    (hlin : lOfPoly target = vZero) (hrank : ¬ ImDimLe (qOfPoly target) 2) : False := by
  have iniDeg : ∀ b v, memGet (List.zip inputs (symbolicInputs 4)) b = some v → ValidDeg v :=
    fun b v hb => (initMem_validDeg_and_qZero inputs b v hb).1
  have nz : qOfPoly target ≠ qZero := fun h => hrank (h ▸ imDimLe_mono (by decide) imDimLe_zero)
  have nMul : isMulInst i ≠ true := by
    intro hm
    obtain ⟨v,hv,_,hvr⟩ := mul_value write hm (runOps_preserves_validDeg before runBefore iniDeg)
    rw [writer,hvalue,Option.some.injEq] at hv
    exact hrank (hv.symm ▸ hvr)
  have outputIn (dual : QuadForm → Bool)
      (add : ∀ x y, dual (qAdd x y) = bxor (dual x) (dual y)) (gs : List (Nat → Bool))
      (hgs : ∀ b ∈ regs, ∀ v, memGet m b = some v → InSpan portSpace gs (project dual v)) :
      InSpan portSpace gs (project dual target) := by
    rw [← writer] at hvalue
    exact step_project (project dual) (project_add add) (project_sub add) [] gs (by simp)
      write (fun h => False.elim (nMul h))
      (fun b v hb hv => hgs b (src b (by
        rw [allSrcs_append]
        exact List.mem_append_right _ (List.mem_append_left _ hb))) v hv) hvalue
  rcases split_last before (fun j => isMulInst j = true ∧ instDst j ∈ regs) with
    noMul | ⟨front,j,tail,split,hj,noMul⟩
  · obtain ⟨dual,hz,_,ht,add⟩ := separate_quad qZero (qOfPoly target) nz nz
    let gs := regs.map (fun b => project dual
      ((memGet (List.zip inputs (symbolicInputs 4)) b).getD []))
    have hs := prefix_span dual add regs gs before runBefore
      (fun b hb => src b (by rw [allSrcs_append]; exact List.mem_append_left _ hb))
      (fun j hj hm hreg => noMul j hj ⟨hm,hreg⟩)
      (by
        intro b hb v hv
        exact inSpan_mem portSpace gs (List.mem_map.mpr ⟨b,hb,by simp [hv]⟩))
    have hq := outputIn dual add gs hs
    rw [project_unit dual target hlin ht] at hq
    obtain ⟨mask,_,hmask⟩ := hq
    have hzero : ∀ g ∈ gs, g 32 = false := by
      intro g hg
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hg
      cases he : memGet (List.zip inputs (symbolicInputs 4)) b with
      | none =>
        simp only [Option.getD_none, project, show ¬ 32 < 32 by decide, dite_false, ite_true]
        have emp : qOfPoly [] = qZero := by
          funext x y
          unfold qOfPoly qZero
          split
          · rfl
          · split <;> rfl
        rw [emp,hz]
      | some v =>
        have hinit := (initMem_validDeg_and_qZero inputs b v he).2
        simp [project,hinit,hz]
    have hc := eval_comb_false_of_all_false portSpace gs (fun g => g 32)
      rfl (fun _ _ => rfl) hzero mask
    have contradictionAt := congrFun hmask 32
    rw [hc] at contradictionAt
    contradiction
  · rw [split] at runBefore
    obtain ⟨m₀,c₀,hfront,hrest⟩ := runOps_append front (j :: tail) runBefore
    cases hs : stepInst m₀ c₀ j with
    | none => simp [runOps,hs] at hrest
    | some state =>
      obtain ⟨m₁,c₁⟩ := state
      have htail : runOps m₁ c₁ tail = some (m,c) := by simpa [runOps,hs] using hrest
      obtain ⟨prod,hprod,lprod,qprod⟩ := mul_value hs hj.1
        (runOps_preserves_validDeg front hfront iniDeg)
      have ne : qOfPoly target ≠ qOfPoly prod := fun h => hrank (h ▸ qprod)
      obtain ⟨dual,_,hp,ht,add⟩ := separate_quad _ _ nz ne
      let gs := (regs.erase (instDst j)).map (fun b => project dual ((memGet m₁ b).getD []))
      have initSpan (b : Nat) (hb : b ∈ regs) (v : Poly) (hv : memGet m₁ b = some v) :
          InSpan portSpace gs (project dual v) := by
        by_cases he : b = instDst j
        · subst b
          rw [hprod, Option.some.injEq] at hv
          subst v
          rw [project_zero dual prod lprod hp]
          exact inSpan_zero portSpace gs
        · exact inSpan_mem portSpace gs
            (List.mem_map.mpr ⟨b,(List.mem_erase_of_ne he).mpr hb,by simp [hv]⟩)
      have remainingSrc (b : Nat) (hb : b ∈ allSrcs (tail ++ i :: (after ++ post))) : b ∈ regs := by
        apply src b
        rw [split, List.append_assoc, allSrcs_append]
        exact List.mem_append_right _ (List.mem_append_right _ hb)
      have qspan := outputIn dual add gs (prefix_span dual add regs gs tail htail
        (fun b hb => remainingSrc b (by rw [allSrcs_append]; exact List.mem_append_left _ hb))
        (fun k hk hm hreg => noMul k hk ⟨hm,hreg⟩) initSpan)
      rw [project_unit dual target hlin ht] at qspan
      obtain ⟨fin,cost,hpost⟩ := runPost
      have hback := run_join tail (i :: after) htail (by simpa [runOps,write] using runAfter)
      have lin := full_linear (gs.map linearPart) (tail ++ i :: after) post hback hpost
        (stepInst_preserves_validDeg (runOps_preserves_validDeg front hfront iniDeg) hs)
        (by
          intro b hb v hv
          have hsub : b ∈ allSrcs (tail ++ i :: (after ++ post)) := by
            simpa only [List.append_assoc,List.cons_append] using hb
          obtain ⟨mask,hm,he⟩ := initSpan b (remainingSrc b hsub) v hv
          refine ⟨mask,by simpa only [List.length_map] using hm,?_⟩
          rw [linearPart_comb, he, project_linear]) hspan
      have gBound : ∀ g ∈ gs, ∀ b, 32 < b → g b = false := by
        intro g hg b hb
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hg
        simp [project, show ¬ b < 32 by omega, show b ≠ 32 by omega]
      have count := linear_and_quadratic_slots gs gBound lin qspan
      simp only [gs,List.length_map,List.length_erase_of_mem hj.2] at count
      omega


/-- Two exits beyond cell 25 leave at most 33 readable registers. After
the last prefix multiplication into those registers, its value vanishes
under a projection that still sees the chosen high output. The remaining
32 registers cannot support that output port and the 32 linear ports. -/
theorem high_exit_reserve (p : Program) (hv : ValidMatmul4x4 p)
    (budget : opsReadsAbove 25 p + exitReadsAbove 25 p ≤ 10) :
    exitReadsAbove 25 p ≤ 1 := by
  classical
  apply Classical.byContradiction
  intro hn
  obtain ⟨_,_,_,f,cf,hr,hc⟩ := unpack_valid p hv
  obtain ⟨pre,i,tail,m,c,n,cn,f',cf',hops,hpre,hi,ht,hfull,_,_,_,_,_,_,_,_,hnd,hlive,_⟩ :=
    EvictionCharge.tight_boundary p hv 25 (by decide) budget
  let regs := dedupNat (allSrcs p.ops)
  have hsize := countGt_ge_sub 25 regs
    (fun a ha => allSrcs_pos_of_runOps p.ops hr a ((mem_dedupNat _).mp ha))
    (noDup_dedupNat _)
  have hcnt := countGt_dedupNat_le 25 (allSrcs p.ops)
  have hcount : opsReadsAbove 25 p = countGt 25 (allSrcs p.ops) :=
    sumList_ops_eq_countGt_allSrcs _ _
  have hs33 : regs.length ≤ 33 := by change countGt 25 regs ≤ _ at hcnt; omega
  have hpost : runOps m c (i :: tail) = some (f',cf') := by simpa [runOps,hi] using ht
  have hrun := run_join pre (i :: tail) hpre hpost
  rw [← hops] at hrun
  rw [hr, Option.some.injEq, Prod.mk.injEq] at hrun
  obtain ⟨rfl,rfl⟩ := hrun
  have existsOut : ∃ a ∈ p.outputs, 25 < a := by
    have hh := filter_gt_len_eq_countGt 25 p.outputs
    unfold exitReadsAbove at hn
    have positive : 0 < countGt 25 p.outputs := by omega
    have hpos : 0 < (p.outputs.filter (fun a => decide (25 < a))).length := hh.symm ▸ positive
    cases he : p.outputs.filter (fun a => decide (25 < a)) with
    | nil => simp [he] at hpos
    | cons a rest =>
      have member : a ∈ p.outputs.filter (fun a => decide (25 < a)) := he ▸ List.Mem.head rest
      exact ⟨a, (List.mem_filter.mp member).1, of_decide_eq_true (List.mem_filter.mp member).2⟩
  obtain ⟨a,ha,hgt⟩ := existsOut
  have hnoRead : a ∉ allSrcs (i :: tail) := by
    rw [List.filter_append,List.nodup_append] at hnd
    intro hsrc
    exact hnd.2.2 a (List.mem_filter.mpr ⟨hsrc,decide_eq_true hgt⟩)
      a (List.mem_filter.mpr ⟨ha,decide_eq_true hgt⟩) rfl
  have hperm : a ∉ (i :: tail).map instDst := by
    rcases List.mem_append.mp (hlive a hgt (List.mem_append_right _ ha)) with h | h
    · exact False.elim (hnoRead (readBeforeWrite_sub_allSrcs _ h))
    · exact of_decide_eq_true (List.mem_filter.mp h).2
  obtain ⟨j,hj,haddr⟩ := exists_nthDef_of_mem 0 p.outputs ha
  obtain ⟨hlen,_,hget⟩ := collectOutputs_props p.outputs hc
  rw [expectedMatmulOutputs4_len] at hlen
  let target := nthDef [] (expectedMatmulOutputs 4) j
  have hfin : memGet m a = some target := by
    have h := hget j hj
    rw [haddr,runOps_not_dst_eq (i :: tail) hpost hperm] at h
    exact h
  let row : Fin 4 := ⟨j / 4, by omega⟩
  let col : Fin 4 := ⟨j % 4, by omega⟩
  let idx : Fin 16 := ⟨j, by omega⟩
  have hej : 4 * row.val + col.val = j := by dsimp [row,col]; omega
  have heq : qOfPoly target = cOutIdx idx := by
    change _ = cOut row col
    simpa only [target,hej] using qOfPoly_expected row col
  have hl : lOfPoly target = vZero := by
    funext x
    simpa only [target,hej,vZero] using expected_linear_zero row col x
  have hq : ¬ ImDimLe (qOfPoly target) 2 := by
    rw [heq]
    exact fun h => cOutIdx_not_imDimLe_7 idx (imDimLe_mono (by decide) h)
  exfalso
  rcases split_last pre (fun j => instDst j = a) with absent | ⟨front,k,back,hs,hk,absent⟩
  · have notDst : a ∉ pre.map instDst := by
      intro h
      obtain ⟨k,hk,he⟩ := List.mem_map.mp h
      exact absent k hk he
    rw [runOps_not_dst_eq pre hpre notDst] at hfin
    have q0 := (initMem_validDeg_and_qZero p.inputs a target hfin).2
    exact hq (q0 ▸ imDimLe_mono (by decide) imDimLe_zero)
  · rw [hs] at hpre
    obtain ⟨m₀,c₀,hr₀,hr₁⟩ := runOps_append front (k :: back) hpre
    cases write : stepInst m₀ c₀ k with
    | none => simp [runOps,write] at hr₁
    | some state =>
      obtain ⟨m₁,c₁⟩ := state
      have after : runOps m₁ c₁ back = some (m,c) := by simpa [runOps,write] using hr₁
      have notDst : a ∉ back.map instDst := by
        intro h
        obtain ⟨k,hk,he⟩ := List.mem_map.mp h
        exact absent k hk he
      rw [runOps_not_dst_eq back after notDst] at hfin
      refine output_after_prefix p.inputs regs front back (i :: tail) hr₀ write hk hfin
        after ⟨_,_,hpost⟩ hfull ?_ hs33 hl hq
      intro b hb
      apply (mem_dedupNat _).mpr
      simpa only [hops,hs,List.append_assoc,List.cons_append] using hb

end Matmul4x4.Proofs.NestedPrefixReserve
