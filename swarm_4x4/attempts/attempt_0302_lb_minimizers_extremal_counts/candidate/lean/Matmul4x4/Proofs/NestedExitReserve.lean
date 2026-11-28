import Matmul4x4.Proofs.NestedInputReserve

namespace Matmul4x4.Proofs.NestedExitReserve

open Matmul4x4.Spec Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime
open Matmul4x4.Proofs.FourUse Matmul4x4.Proofs.LoomisWhitney
open Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.CutwidthM1 Matmul4x4.Proofs.DependencyPaths
open Matmul4x4.Proofs.SuffixTrace Matmul4x4.Proofs.RankLossPivots

private theorem linear_add (x y : LinVec) :
    linearPorts (vAdd x y) = portSpace.add (linearPorts x) (linearPorts y) := by
  funext j
  by_cases hj : j < 32 <;> simp [linearPorts, portSpace, vAdd, hj] <;> rfl

private def unitPort (i : Fin 32) : Nat → Bool := fun j => i.val == j

private theorem unit_port_eq (i : Fin 32) : linearPorts (unitVec i) = unitPort i := by
  funext j
  by_cases hj : j < 32
  · change (if h : j < 32 then ((⟨j,h⟩ : Fin 32) == i) else false) = (i.val == j)
    rw [dite_eq_left hj]
    exact BEq.comm
  · simp [linearPorts, unitPort, hj, show i.val ≠ j by omega]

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

/-- All suffix reads derive from the linear values in its read-address set.
    A full-span tail cannot follow a zero-linear overwrite in a set of size 32. -/
private theorem short_register_set (regs : List Nat) (d : Nat) (hdreg : d ∈ regs)
    (hsize : regs.length ≤ 32)
    (m f : Mem) (c cf : Nat) (back post : List Inst)
    (run : runOps m c (back ++ post) = some (f,cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hzero : ∀ v, memGet m d = some v → lOfPoly v = vZero)
    (hregs : ∀ a ∈ allSrcs (back ++ post), a ∈ regs)
    (m' : Mem) (c' : Nat) (hback : runOps m c back = some (m',c'))
    (hspan : ∀ u, InSpan linXorMod (pureReads m' post) (unitVec u)) : False := by
  let proj := fun v => linearPorts (lOfPoly v)
  let gs := (regs.erase d).map (fun a => proj ((memGet m a).getD []))
  have z : linearPorts vZero = portSpace.zero := by
    funext j
    simp [linearPorts, vZero, portSpace]
  obtain ⟨_, reads⟩ := replay_ports proj
    (fun x y => by simp only [proj, lOfPoly_polyAdd, linear_add])
    (fun x y => by simp only [proj, lOfPoly_polySub, linear_add])
    [] gs (by simp) (back ++ post) [] run (by
      intro pre i tail m₁ m₂ c₁ c₂ _ hpre hstep hm v hv
      have hvd := runOps_preserves_validDeg pre hpre hd
      cases i with
      | copy | add | sub => contradiction
      | mul a b e =>
        obtain ⟨x,y,w,hx,hy,hw,rfl⟩ := stepInst_mul_inv hstep
        simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
        subst v
        rw [show proj w = portSpace.zero by
          change linearPorts (lOfPoly w) = portSpace.zero
          rw [show lOfPoly w = vZero from (polyMulChecked_props (hvd _ _ hx) (hvd _ _ hy) hw).2.1, z]]
        exact inSpan_zero portSpace []) (by
      intro a ha v hv
      have hin : a ∈ regs := hregs _ (by
        have h := liveAt_sub_allSrcs_append_outs (back ++ post) [] ha
        simpa using h)
      by_cases he : a = d
      · subst a
        rw [show proj v = portSpace.zero by simp only [proj, hzero v hv, z]]
        exact inSpan_zero portSpace gs
      · exact inSpan_mem portSpace gs (List.mem_map.mpr
          ⟨a, (List.mem_erase_of_ne he).mpr hin, by simp [hv]⟩))
  obtain ⟨m'', c'', hfront, hpost⟩ := runOps_append back post run
  rw [hback] at hfront
  cases hfront
  have hpure (v : LinVec) (hv : v ∈ pureReads m' post) : InSpan portSpace gs (linearPorts v) := by
    obtain ⟨pre,i,rest,m₀,c₀,a,w,hs,hp,ha,hw,_,rfl⟩ := reads_source hpost hv
    have hs' : back ++ post = (back ++ pre) ++ i :: rest := by rw [hs, List.append_assoc]
    have hp' : runOps m c (back ++ pre) = some (m₀,c₀) := run_join back pre hback hp
    exact reads _ _ _ _ _ _ _ hs' hp' ha hw
  let ws := (finList 32).map unitPort
  have dim := pivots_le_length portSpace gs ws (fun j x => x j) (fun _ => rfl)
    (fun _ _ _ => rfl) (by
      intro i j hi _
      have hi' : i < 32 := by simpa [ws, length_finList] using hi
      rw [show nthDef portSpace.zero ws i = unitPort ⟨i,hi'⟩ from
        nthDef_finList_map portSpace.zero unitPort ⟨i,hi'⟩]
      rfl) (by
      intro v hv
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
      rw [← unit_port_eq]
      obtain ⟨mask, _, he⟩ := hspan u
      rw [← he]
      exact linearPorts_comb_span gs _ hpure mask)
  simp only [ws, gs, List.length_map, length_finList, List.length_erase_of_mem hdreg] at dim
  omega


private theorem prefix_quads (regs : List Nat) (ops : List Inst) {m f : Mem} {c cf : Nat}
    (run : runOps m c ops = some (f,cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (src : ∀ a ∈ allSrcs ops, a ∈ regs)
    (dst : ∀ i ∈ ops, isMulInst i = true → instDst i ∉ regs)
    (zero : ∀ a ∈ regs, ∀ v, memGet m a = some v → qOfPoly v = qZero)
    (rank : ∀ a v, memGet m a = some v → ImDimLe (qOfPoly v) 2) :
    (∀ a ∈ regs, ∀ v, memGet f a = some v → qOfPoly v = qZero) ∧
    (∀ a v, memGet f a = some v → ImDimLe (qOfPoly v) 2) := by
  induction ops generalizing m c with
  | nil =>
    simp [runOps] at run
    obtain ⟨rfl,_⟩ := run
    exact ⟨zero,rank⟩
  | cons i rest ih =>
    simp only [runOps] at run
    cases hs : stepInst m c i with
    | none => simp [hs] at run
    | some state =>
      obtain ⟨n,cn⟩ := state
      rw [hs] at run
      have hsrc (a : Nat) (ha : a ∈ instSrcs i) (v : Poly) (hv : memGet m a = some v) :
          qOfPoly v = qZero := zero a (src a (List.mem_append_left _ ha)) v hv
      have fresh (v : Poly) (hv : memGet n (instDst i) = some v) :
          ImDimLe (qOfPoly v) 2 ∧ (instDst i ∈ regs → qOfPoly v = qZero) := by
        cases i with
        | copy d s =>
          obtain ⟨x,hx,rfl⟩ := stepInst_copy_inv hs
          simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
          subst v
          rw [hsrc s (by simp [instSrcs]) x hx]
          exact ⟨imDimLe_mono (by decide) imDimLe_zero, fun _ => rfl⟩
        | add d s t | sub d s t =>
          obtain ⟨x,y,hx,hy,rfl⟩ := by first | exact stepInst_add_inv hs | exact stepInst_sub_inv hs
          simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
          subst v
          first | rw [qOfPoly_polyAdd] | rw [qOfPoly_polySub]
          rw [hsrc s (by simp [instSrcs]) x hx, hsrc t (by simp [instSrcs]) y hy]
          have zz : qAdd qZero qZero = qZero := rfl
          rw [zz]
          exact ⟨imDimLe_mono (by decide) imDimLe_zero, fun _ => rfl⟩
        | mul d s t =>
          obtain ⟨x,y,w,hx,hy,hw,rfl⟩ := stepInst_mul_inv hs
          simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
          subst v
          refine ⟨?_, fun h => False.elim (dst _ (by simp) rfl h)⟩
          rw [(polyMulChecked_props (hd _ _ hx) (hd _ _ hy) hw).2.2.1]
          exact imDimLe_wedge _ _
      apply ih run (stepInst_preserves_validDeg hd hs)
        (fun a ha => src a (List.mem_append_right _ ha))
        (fun j hj => dst j (List.Mem.tail _ hj))
      · intro a ha v hv
        by_cases h : a = instDst i
        · subst a; exact (fresh v hv).2 ha
        · exact zero a ha v (by rwa [stepInst_other_eq hs h] at hv)
      · intro a v hv
        by_cases h : a = instDst i
        · subst a; exact (fresh v hv).1
        · exact rank a v (by rwa [stepInst_other_eq hs h] at hv)

theorem exit_reserve (p : Program) (hv : ValidMatmul4x4 p)
    (budget : opsReadsAbove 25 p + exitReadsAbove 25 p ≤ 10) :
    exitReadsAbove 25 p ≤ 2 := by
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
  have hs32 : regs.length ≤ 32 := by change countGt 25 regs ≤ _ at hcnt; omega
  have regSub (a : Nat) (ha : a ∈ allSrcs p.ops) : a ∈ regs := (mem_dedupNat _).mpr ha
  let init := List.zip p.inputs (symbolicInputs 4)
  have initDeg (a : Nat) (v : Poly) (h : memGet init a = some v) : ValidDeg v :=
    (initMem_validDeg_and_qZero p.inputs a v h).1
  have hpost : runOps m c (i :: tail) = some (f',cf') := by simpa [runOps,hi] using ht
  have hrun := run_join pre (i :: tail) hpre hpost
  rw [← hops] at hrun
  rw [hr, Option.some.injEq, Prod.mk.injEq] at hrun
  obtain ⟨rfl,rfl⟩ := hrun
  have noMul (j : Inst) (hj : j ∈ pre) (hm : isMulInst j = true) : instDst j ∉ regs := by
    intro hdst
    obtain ⟨front,back,hsp⟩ := List.mem_iff_append.mp hj
    rw [hsp] at hpre
    obtain ⟨m₀,c₀,hfront,hjback⟩ := runOps_append front (j :: back) hpre
    cases j with
    | copy | add | sub => contradiction
    | mul d s t =>
      cases hstep : stepInst m₀ c₀ (.mul d s t) with
      | none => simp [runOps, hstep] at hjback
      | some state =>
        obtain ⟨m₁,c₁⟩ := state
        simp only [runOps,hstep] at hjback
        have deg₀ := runOps_preserves_validDeg front hfront initDeg
        have deg₁ := stepInst_preserves_validDeg deg₀ hstep
        apply short_register_set regs d hdst hs32 m₁ f c₁ cf back (i :: tail)
          (run_join back (i :: tail) hjback hpost) deg₁ _ _ m c hjback hfull
        · intro v hv'
          obtain ⟨x,y,w,hx,hy,hw,rfl⟩ := stepInst_mul_inv hstep
          simp only [memGet_memSet_eq, Option.some.injEq] at hv'
          subst v
          exact (polyMulChecked_props (deg₀ _ _ hx) (deg₀ _ _ hy) hw).2.1
        · intro a ha
          apply regSub
          rw [hops,hsp,List.append_assoc,allSrcs_append]
          exact List.mem_append_right _ (List.mem_append_right _ ha)
  obtain ⟨_, ranks⟩ := prefix_quads regs pre hpre initDeg
    (fun a ha => regSub a (by rw [hops,allSrcs_append]; exact List.mem_append_left _ ha))
    noMul
    (fun a _ v h => (initMem_validDeg_and_qZero p.inputs a v h).2)
    (fun a v h => by rw [(initMem_validDeg_and_qZero p.inputs a v h).2]; exact imDimLe_mono (by decide) imDimLe_zero)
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
  have hfin := hget j hj
  rw [haddr,runOps_not_dst_eq (i :: tail) hpost hperm] at hfin
  have hq := ranks a _ hfin
  let row : Fin 4 := ⟨j / 4, by omega⟩
  let col : Fin 4 := ⟨j % 4, by omega⟩
  let idx : Fin 16 := ⟨j, by omega⟩
  have hej : 4 * row.val + col.val = j := by dsimp [row,col]; omega
  have heq : qOfPoly (nthDef [] (expectedMatmulOutputs 4) j) = cOutIdx idx := by
    change _ = cOut row col
    simpa only [hej] using qOfPoly_expected row col
  rw [heq] at hq
  exact cOutIdx_not_imDimLe_7 idx (imDimLe_mono (by decide) hq)

end Matmul4x4.Proofs.NestedExitReserve
