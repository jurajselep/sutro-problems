import Matmul4x4.Proofs.RankLossResult

namespace Matmul4x4.Proofs.PivotReadBands

open Matmul4x4.Spec Pigeonhole TierDecomp Algebra SpaceTime FourUse CutwidthM1 LoomisWhitney

def bandCount (band : Nat → Bool) (xs : List Nat) : Nat :=
  (xs.filter band).length

private theorem count_append (band : Nat → Bool) (xs ys : List Nat) :
    bandCount band (xs ++ ys) = bandCount band xs + bandCount band ys := by
  simp [bandCount, List.filter_append]

private theorem dedup_sublist (xs : List Nat) : (dedupNat xs).Sublist xs := by
  induction xs with
  | nil => exact List.Sublist.refl _
  | cons a xs ih =>
    unfold dedupNat
    split
    · exact ih.cons a
    · exact ih.cons_cons a

private theorem before_sublist (ops : List Inst) :
    (readBeforeWrite ops).Sublist (allSrcs ops) := by
  induction ops with
  | nil => exact List.Sublist.refl _
  | cons i ops ih =>
    exact (List.filter_sublist.trans ih).append_left (instSrcs i)

private theorem live_sublist (ops : List Inst) (outs : List Nat) :
    (liveAt ops outs).Sublist (allSrcs ops ++ outs) :=
  (before_sublist ops).append List.filter_sublist

private theorem live_cons (i : Inst) (tail : List Inst) (outs : List Nat) :
    liveAt (i :: tail) outs =
      instSrcs i ++ (liveAt tail outs).filter (fun a => decide (a ≠ instDst i)) := by
  simp only [liveAt, readBeforeWrite, List.map_cons, List.filter_append, List.append_assoc]
  congr 1
  rw [List.filter_filter]
  apply congrArg (fun ys => ((readBeforeWrite tail).filter (fun a => decide (a ≠ instDst i))) ++ ys)
  apply congrArg (fun f => outs.filter f)
  funext a
  by_cases hd : a = instDst i <;> simp [hd]

private theorem extra_occurrence (band : Nat → Bool) (a : Nat) (xs : List Nat)
    (used : a ∈ xs) :
    bandCount band (xs.filter (fun x => decide (x ≠ a))) +
      (if band a then 1 else 0) ≤ bandCount band xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.mem_cons] at used
    by_cases hx : x = a
    · subst x
      have le := (List.Sublist.filter band
        (List.filter_sublist (l := xs) (p := fun x => decide (x ≠ a)))).length_le
      cases hb : band a <;> simp [bandCount, hb] at * <;> omega
    · have ht := ih (used.resolve_left (fun e => hx e.symm))
      cases hb : band x <;> simp [bandCount, hx, hb] at * <;> omega

/-- The paid result of the head uses an occurrence in its own band in
addition to the incoming live versions and all reads in the prefix. -/
theorem band_charge (pre tail : List Inst) (i : Inst) (outs : List Nat)
    (used : instDst i ∈ liveAt tail outs) (band : Nat → Bool) :
    bandCount band (allSrcs pre) + bandCount band (liveTau (i :: tail) outs) +
      (if band (instDst i) then 1 else 0) ≤
      bandCount band (allSrcs (pre ++ i :: tail) ++ outs) := by
  have hdedup : bandCount band (liveTau (i :: tail) outs) ≤
      bandCount band (liveAt (i :: tail) outs) :=
    ((dedup_sublist _).filter band).length_le
  have htail : bandCount band (liveAt tail outs) ≤ bandCount band (allSrcs tail ++ outs) :=
    ((live_sublist tail outs).filter band).length_le
  have hextra := extra_occurrence band (instDst i) _ used
  rw [live_cons, count_append] at hdedup
  simp only [allSrcs_append, allSrcs, List.append_assoc, count_append] at htail ⊢
  omega

private theorem band_gt (s : Nat) (xs : List Nat) :
    bandCount (fun a => decide (s < a)) xs = countGt s xs := by
  exact filter_gt_len_eq_countGt s xs

/-- When ten high reads exhaust the rank-loss reserve, the used pivot
must overwrite a source and reread its destination below address 26. -/
theorem pivot_at_tight_high_band (p : Program) (hv : ValidMatmul4x4 p)
    (budget : opsReadsAbove 25 p + exitReadsAbove 25 p ≤ 10) :
    ∃ pre tail d a b,
      p.ops = pre ++ .mul d a b :: tail ∧ a ≠ b ∧ (d = a ∨ d = b) ∧ d ≤ 25 ∧
      (liveTau (.mul d a b :: tail) p.outputs).length = 35 ∧
      d ∈ readBeforeWrite tail ∧
      ∀ band : Nat → Bool,
        bandCount band (allSrcs pre) + bandCount band (liveTau (.mul d a b :: tail) p.outputs) +
          (if band d then 1 else 0) ≤ bandCount band (allSrcs p.ops ++ p.outputs) := by
  classical
  obtain ⟨pre,i,tail,m,c,next,c',f,cf,hops,hpre,hs,ht,_,_,width⟩ :=
    RankLossResult.rank_loss_live_with_used_pivot p hv
  obtain ⟨_,_,_,ff,cc,run,col⟩ := unpack_valid p hv
  have hout := (collectOutputs_props p.outputs col).2.1
  have splitRun := run
  rw [hops] at splitRun
  obtain ⟨mid,k,initial,remainder⟩ := runOps_append pre (i :: tail) splitRun
  rw [hpre, Option.some.injEq, Prod.mk.injEq] at initial
  obtain ⟨rfl,rfl⟩ := initial
  simp only [runOps, hs] at remainder
  rw [ht, Option.some.injEq, Prod.mk.injEq] at remainder
  obtain ⟨rfl,rfl⟩ := remainder
  let stream := allSrcs p.ops ++ p.outputs
  let pool := dedupNat stream
  have hpool : pool.length ≤ 35 := by
    have pos (x) (hx : x ∈ pool) : 1 ≤ x := by
      obtain hx|hx := List.mem_append.mp ((mem_dedupNat stream).mp hx)
      · exact allSrcs_pos_of_runOps p.ops run x hx
      · exact hout x hx
    have ge := countGt_ge_sub 25 pool pos (noDup_dedupNat stream)
    have le := countGt_dedupNat_le 25 stream
    have total : countGt 25 stream ≤ 10 := by
      simpa only [stream, countGt_append, ← sumList_ops_eq_countGt_allSrcs, opsReadsAbove, exitReadsAbove] using budget
    change countGt 25 pool ≤ countGt 25 stream at le
    omega
  let live := liveTau (i :: tail) p.outputs
  have contained (x) (hx : x ∈ live) : x ∈ pool := by
    apply (mem_dedupNat stream).mpr
    have hit := liveAt_sub_allSrcs_append_outs _ _ ((mem_dedupNat _).mp hx)
    simpa only [stream, hops, allSrcs_append, List.append_assoc] using
      (List.mem_append_right (allSrcs pre) hit)
  have nd : NoDup live := noDup_dedupNat _
  have lt := noDup_sublist_le 0 nd contained
  have good : isMulInst i = true ∧ instDst i ∈ liveAt tail p.outputs ∧
      qOfPoly ((memGet next (instDst i)).getD []) ≠ qZero := by
    change 36 ≤ live.length + _ at width
    split at width
    · assumption
    · omega
  rw [ite_eq_left good] at width
  have exactWidth : live.length = 35 := by
    change 36 ≤ live.length + 1 at width
    omega
  have din : instDst i ∈ live := by
    apply Classical.byContradiction
    intro miss
    have use := (mem_dedupNat stream).mpr (show instDst i ∈ stream by
      have hit := liveAt_sub_allSrcs_append_outs _ _ good.2.1
      change instDst i ∈ allSrcs p.ops ++ p.outputs
      rw [hops, allSrcs_append, allSrcs, List.append_assoc, List.append_assoc]
      exact List.mem_append_right _ (List.mem_append_right _ hit))
    have more := noDup_sublist_le 0 (show NoDup (instDst i :: live) from ⟨miss, nd⟩)
      (ys := pool) (fun x hx => by
        rcases List.mem_cons.mp hx with e | h
        · exact e ▸ use
        · exact contained x h)
    simp only [List.length_cons, exactWidth] at more
    omega
  have inPorts : instDst i ∈ instSrcs i := by
    have h := (mem_dedupNat _).mp din
    rw [live_cons] at h
    rcases List.mem_append.mp h with h|h
    · exact h
    · exact False.elim ((of_decide_eq_true (List.mem_filter.mp h).2) rfl)
  have charge (band : Nat → Bool) := hops ▸ band_charge pre tail i p.outputs good.2.1 band
  have high := charge (fun a => decide (25 < a))
  have outLivePos (x) (hx : x ∈ live) : 1 ≤ x := by
    have src := (mem_dedupNat stream).mp (contained x hx)
    rcases List.mem_append.mp src with h|h
    · exact allSrcs_pos_of_runOps p.ops run x h
    · exact hout x h
  have highLive := countGt_ge_sub 25 live outLivePos nd
  have dstLo : instDst i ≤ 25 := by
    apply Classical.byContradiction
    intro notLow
    have greater : 25 < instDst i := by omega
    simp only [band_gt, decide_eq_true greater, ite_true, countGt_append,
      ← sumList_ops_eq_countGt_allSrcs] at high
    unfold opsReadsAbove exitReadsAbove at budget
    change countGt 25 (liveTau (i :: tail) p.outputs) ≥ live.length - 25 at highLive
    omega
  cases i with
  | copy | add | sub => cases good.1
  | mul d a b =>
    obtain ⟨x,y,z,hx,hy,hxy,hnext⟩ := stepInst_mul_inv hs
    have qnz : qOfPoly z ≠ qZero := by
      simpa only [instDst, hnext, memGet_memSet_eq, Option.getD_some] using good.2.2
    have hd := runOps_preserves_validDeg pre hpre
      (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1)
    have ne : a ≠ b := by
      intro eq
      subst b
      rw [hx, Option.some.injEq] at hy
      subst y
      have wedge := (polyMulChecked_props (hd _ _ hx) (hd _ _ hx) hxy).2.2.1
      apply qnz
      rw [wedge]
      funext j k
      simp [Algebra.wedge, qZero, Bool.and_comm, bxor_self]
    have readResult : d ∈ readBeforeWrite tail := by
      have hmem := good.2.1
      change d ∈ readBeforeWrite tail ++ p.outputs.filter (fun a => decide (a ∉ tail.map instDst)) at hmem
      rcases List.mem_append.mp hmem with reader | exit
      · exact reader
      · obtain ⟨out, notWritten⟩ := List.mem_filter.mp exit
        obtain ⟨j, hj, he⟩ := exists_nthDef_of_mem 0 p.outputs out
        obtain ⟨hlen, _, hvals⟩ := collectOutputs_props p.outputs col
        rw [expectedMatmulOutputs4_len] at hlen
        let idx : Fin 16 := ⟨j, by omega⟩
        have hz := hvals j hj
        rw [he, runOps_not_dst_eq tail ht (of_decide_eq_true notWritten), hnext,
          memGet_memSet_eq, Option.some.injEq] at hz
        have hw := (polyMulChecked_props (hd _ _ hx) (hd _ _ hy) hxy).2.2.1
        have high : qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val) = cOutIdx idx :=
          by
            have eq : idx.val = 4 * (idx.val / 4) + idx.val % 4 := by omega
            conv => lhs; rw [eq]
            exact qOfPoly_expected ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩
        rw [hz, high] at hw
        exact False.elim (cOutIdx_not_imDimLe_7 idx
          (hw ▸ imDimLe_mono (by decide) (imDimLe_wedge _ _)))
    exact ⟨pre,tail,d,a,b,hops,ne,by simpa [instSrcs, instDst] using inPorts,
      dstLo,exactWidth,readResult,charge⟩

#print axioms band_charge
#print axioms pivot_at_tight_high_band

end Matmul4x4.Proofs.PivotReadBands
