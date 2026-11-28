import Matmul4x4.Proofs.NestedPrefixReserve
import Matmul4x4.Proofs.CheapSuffixQuotient

namespace Matmul4x4.Proofs.NestedBarrierReserve

open Spec Pigeonhole TierDecomp CutwidthM1 DependencyPaths SpaceTime
open CheapSuffixQuotient LoomisWhitney FourUse Algebra Classical

private theorem no_original_hit (a : Nat) (ops : List Inst) (m : Mem) (written : List Nat)
    (h : a ∈ written ∨ a ∉ readBeforeWrite ops) :
    traceUnwNonMulHits a m written ops = 0 ∧ traceUnwMulHits a m written ops = 0 := by
  induction ops generalizing m written with
  | nil => simp [traceUnwNonMulHits, traceUnwMulHits]
  | cons i tail ih =>
    have hhead : ∀ s ∈ instSrcs i, ¬ (s = a ∧ a ∉ written) := by
      intro s hs he
      obtain ⟨he, hw⟩ := he
      subst s
      exact h.elim hw (fun hn => hn (List.mem_append_left _ hs))
    have hz : unwAddrHits a written (instSrcs i) = 0 := by
      unfold unwAddrHits
      generalize instSrcs i = xs at hhead ⊢
      induction xs with
      | nil => rfl
      | cons s rest ihs =>
        simpa only [sumList_cons, b2n_decide_neg (hhead s (List.mem_cons_self ..)),
          Nat.zero_add] using ihs (fun x hx => hhead x (List.mem_cons_of_mem _ hx))
    have htail : a ∈ instDst i :: written ∨ a ∉ readBeforeWrite tail := by
      by_cases he : a = instDst i
      · exact Or.inl (List.mem_cons.mpr (Or.inl he))
      · rcases h with hw | hw
        · exact Or.inl (List.mem_cons_of_mem _ hw)
        · exact Or.inr (fun ha => hw (List.mem_append_right _ (List.mem_filter.mpr
            ⟨ha, decide_eq_true he⟩)))
    cases hs : stepInst m 0 i with
    | none => simp [traceUnwNonMulHits, traceUnwMulHits, hz, hs]
    | some state =>
      obtain ⟨next, cn⟩ := state
      obtain ⟨hn, hm⟩ := ih next (instDst i :: written) htail
      simp [traceUnwNonMulHits, traceUnwMulHits, hz, hs, hn, hm]

private theorem original_before_write (p : Program) (hv : ValidMatmul4x4 p)
    (a : Nat) (ha : a ∈ p.inputs) : a ∈ readBeforeWrite p.ops := by
  obtain ⟨hlen, _, _, f, cf, hr, hc⟩ := unpack_valid p hv
  obtain ⟨k, hk, he⟩ := exists_nthDef_of_mem 0 p.inputs ha
  let u : Fin 32 := ⟨k, by omega⟩
  apply Classical.byContradiction
  intro hn
  obtain ⟨hz, h'z⟩ := no_original_hit a p.ops (List.zip p.inputs (symbolicInputs 4)) [] (Or.inr hn)
  have h := unw_input_4read p hlen hr hc u
  dsimp [u] at h
  rw [he, hz, h'z] at h
  omega

private theorem unread_prefix_excludes_write (a : Nat) (pre post : List Inst)
    (noneRead : a ∉ allSrcs pre) (read : a ∈ readBeforeWrite (pre ++ post)) :
    a ∉ pre.map instDst ∧ a ∈ readBeforeWrite post := by
  induction pre with
  | nil => exact ⟨by simp, read⟩
  | cons i tail ih =>
    have hs : a ∉ instSrcs i := fun h => noneRead (List.mem_append_left _ h)
    have ht : a ∉ allSrcs tail := fun h => noneRead (List.mem_append_right _ h)
    simp only [List.cons_append, readBeforeWrite, List.mem_append] at read
    obtain ⟨later, hne⟩ := List.mem_filter.mp (read.resolve_left hs)
    obtain ⟨nw, read⟩ := ih ht later
    exact ⟨by simp [of_decide_eq_true hne, nw], read⟩

private theorem filter_partition_length (keep : Nat → Bool) (xs : List Nat) :
    (xs.filter keep).length + (xs.filter fun a => !keep a).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    cases h : keep a <;> simp [h] <;> omega

private theorem quadratic_generators (p : Program) (hv : ValidMatmul4x4 p)
    (pre post : List Inst) (hops : p.ops = pre ++ post)
    {m : Mem} {c : Nat}
    (hpre : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c))
    (h25 : countGt 25 (allSrcs pre) = 0)
    (budget : opsReadsAbove 25 p + exitReadsAbove 25 p ≤ 10)
    (project : Poly → Nat → Bool)
    (hzero : ∀ v, qOfPoly v = qZero → project v = portSpace.zero) :
    ∃ gs : List (Nat → Bool), gs.length ≤ 3 ∧
      ∀ a, 25 < a → a ∈ allSrcs post ++ p.outputs →
        InSpan portSpace gs (project ((memGet m a).getD [])) := by
  obtain ⟨hlen, hpos, hnd, _, _, _, _⟩ := unpack_valid p hv
  let high := (allSrcs post ++ p.outputs).filter fun a => decide (25 < a)
  let original := fun a : Nat => decide (a ∈ p.inputs)
  let kept := high.filter fun a => !original a
  let gs := kept.map fun a => project ((memGet m a).getD [])
  have hcount : high.length ≤ 10 := by
    dsimp [high]
    rw [filter_gt_len_eq_countGt, countGt_append]
    unfold opsReadsAbove exitReadsAbove at budget
    rw [hops, sumList_append, sumList_ops_eq_countGt_allSrcs,
      sumList_ops_eq_countGt_allSrcs] at budget
    omega
  have hsurvives (a : Nat) (ha : a ∈ p.inputs) (hg : 25 < a) :
      a ∈ allSrcs post ∧
      memGet m a = memGet (p.inputs.zip (symbolicInputs 4)) a := by
    have hn : a ∉ allSrcs pre := by
      intro h
      have hmem : a ∈ (allSrcs pre).filter (fun b => decide (25 < b)) :=
        List.mem_filter.mpr ⟨h, decide_eq_true hg⟩
      have hp := List.length_pos_of_mem hmem
      rw [filter_gt_len_eq_countGt, h25] at hp
      omega
    have hb := original_before_write p hv a ha
    rw [hops] at hb
    obtain ⟨nw, read⟩ := unread_prefix_excludes_write a pre post hn hb
    exact ⟨readBeforeWrite_sub_allSrcs post read, runOps_not_dst_eq pre hpre nw⟩
  have horiginal : 7 ≤ (high.filter original).length := by
    have hb := countGt_ge_sub 25 p.inputs hpos hnd
    have hs := noDup_sublist_le 0 (noDup_filter (fun a => decide (25 < a)) hnd)
      (ys := high.filter original) (by
        intro a ha
        obtain ⟨hi, hg⟩ := List.mem_filter.mp ha
        exact List.mem_filter.mpr ⟨List.mem_filter.mpr
          ⟨List.mem_append_left _ (hsurvives a hi (of_decide_eq_true hg)).1, hg⟩,
          decide_eq_true hi⟩)
    rw [filter_gt_len_eq_countGt] at hs
    omega
  have hpartition := filter_partition_length original high
  refine ⟨gs, ?_, ?_⟩
  · simp only [gs, List.length_map]
    change (high.filter original).length + kept.length = high.length at hpartition
    omega
  · intro a hg ha
    by_cases horig : a ∈ p.inputs
    · obtain ⟨v, hv⟩ := memGet_zip_of_mem_keys
        (show p.inputs.length = (symbolicInputs 4).length by rw [hlen]; decide) horig
      rw [(hsurvives a horig hg).2, hv, Option.getD_some,
        hzero v (initMem_validDeg_and_qZero p.inputs a v hv).2]
      exact inSpan_zero portSpace gs
    · apply inSpan_mem portSpace
      exact List.mem_map.mpr ⟨a, List.mem_filter.mpr
        ⟨List.mem_filter.mpr ⟨ha, decide_eq_true hg⟩, by simp [original, horig]⟩, rfl⟩

/-- A barrier certificate at the tight rank-loss boundary. The prefix, cut
memory and suffix are shared across thresholds and the pivot charge. -/
theorem tight_barrier (p : Program) (hv : ValidMatmul4x4 p)
    (budget : opsReadsAbove 25 p + exitReadsAbove 25 p ≤ 10) :
    exitReadsAbove 25 p ≤ 1 ∧
    ∃ pre i tail m c f cf,
      p.ops = pre ++ i :: tail ∧
      runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m, c) ∧
      runOps m c (i :: tail) = some (f, cf) ∧
      (liveTau (i :: tail) p.outputs).length = 35 ∧
      countGt 25 (allSrcs pre) = 0 ∧
      instDst i ≤ 25 ∧
      ((allSrcs (i :: tail) ++ p.outputs).filter (fun a => decide (25 < a))).Nodup ∧
      (∀ a, 25 < a → a ∈ allSrcs (i :: tail) ++ p.outputs →
        a ∈ liveAt (i :: tail) p.outputs) ∧
      (∀ (project : Poly → Nat → Bool),
        (∀ x y, project (polyAdd x y) = portSpace.add (project x) (project y)) →
        (∀ x y, project (polySub x y) = portSpace.add (project x) (project y)) →
        ∀ shadow : Shadow,
          (∀ a ≤ 25, residualAt 25 project m shadow a = portSpace.zero) →
          ∀ w ∈ barrierTrace 25 project p.outputs m c shadow (i :: tail),
            InSpan portSpace (readPorts 25 project m (allSrcs (i :: tail) ++ p.outputs)) w) ∧
      (∀ (project : Poly → Nat → Bool),
        (∀ x y, project (polyAdd x y) = portSpace.add (project x) (project y)) →
        (∀ x y, project (polySub x y) = portSpace.add (project x) (project y)) →
        (∀ v, qOfPoly v = qZero → project v = portSpace.zero) →
        ∀ shadow : Shadow,
          (∀ a ≤ 25, residualAt 25 project m shadow a = portSpace.zero) →
          ∃ gs : List (Nat → Bool), gs.length ≤ 3 ∧
            ∀ w ∈ barrierTrace 25 project p.outputs m c shadow (i :: tail),
              InSpan portSpace gs w) ∧
      ∀ (S : Nat) (project : Poly → Nat → Bool),
        (∀ x y, project (polyAdd x y) = portSpace.add (project x) (project y)) →
        (∀ x y, project (polySub x y) = portSpace.add (project x) (project y)) →
        ∀ (shadow : Shadow),
          (∀ a ≤ S, residualAt S project m shadow a = portSpace.zero) →
          ∀ ws : List (Nat → Bool),
            (∀ j k, j < ws.length → k < ws.length →
              nthDef portSpace.zero ws j k = (j == k)) →
            (∀ w ∈ ws, InSpan portSpace (barrierTrace S project p.outputs m c shadow (i :: tail)) w) →
            countGt S (allSrcs pre) +
              max ws.length ((if S < instDst i then 36 else 35) - S) ≤
                opsReadsAbove S p + exitReadsAbove S p := by
  obtain ⟨pre,i,tail,m,c,next,cn,f,cf,hops,hpre,hi,ht,_,_,hlen,h25,_,_,hdst,_,_,hnd,hlive,hrank⟩ :=
    EvictionCharge.tight_boundary p hv 25 (by decide) budget
  have hpost : runOps m c (i :: tail) = some (f, cf) := by
    simpa only [runOps, hi] using ht
  refine ⟨NestedPrefixReserve.high_exit_reserve p hv budget,
    pre,i,tail,m,c,f,cf,hops,hpre,hpost,hlen,h25,hdst,hnd,hlive,?_,?_,?_⟩
  · intro project hadd hsub shadow hcheap
    apply barrier_live_paid_span 25 project hadd hsub _ _ hpost shadow
    · intro a ha
      rw [hcheap a ha]
      exact inSpan_zero portSpace _
    · exact hnd
    · exact hlive
    · intro a high ha
      apply inSpan_mem portSpace
      exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, decide_eq_true high⟩, rfl⟩
  · intro project hadd hsub hzero shadow hcheap
    obtain ⟨gs, hlen, hpaid⟩ :=
      quadratic_generators p hv pre (i :: tail) hops hpre h25 budget project hzero
    refine ⟨gs, hlen, barrier_live_paid_span 25 project hadd hsub _ _ hpost shadow gs ?_ hnd hlive hpaid⟩
    intro a ha
    rw [hcheap a ha]
    exact inSpan_zero portSpace gs
  intro S project hadd hsub shadow hcheap ws hpiv hw
  have hbarrier := barrier_program_reads p S project hadd hsub pre (i :: tail)
    hops hpost shadow hcheap ws hpiv hw
  have hboundary := hrank S
  omega

end Matmul4x4.Proofs.NestedBarrierReserve
