import Matmul4x4.Proofs.RankLossResult

namespace Matmul4x4.Proofs.PivotTailRank

open Spec Algebra Pigeonhole SpaceTime TierDecomp CutwidthM1 LoomisWhitney
open DependencyPaths SuffixTrace RankLossPivots RankLossGates

/-- A strict tail can replace one missing pure direction with a single formal
linear generator. Its actual multiplication gates introduce no projected seed. -/
theorem strict_tail_reads (p : Program) (S : Nat) (dual : LinVec → Bool)
    (hz : dual vZero = false)
    (ha : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    (hne : ∃ k, dual (unitVec k) = true)
    (extra : LinVec)
    {pre tail : List Inst} {i : Inst} {m next f : Mem} {c cn cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c))
    (hs : stepInst m c i = some (next,cn))
    (ht : runOps next cn tail = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (hfull : ∀ k, InSpan linXorMod (pureReads m (i :: tail)) (unitVec k))
    (hcover : ∀ u ∈ stepPure m i, u = extra ∨ u ∈ pureReads next tail)
    (hkill : ∀ u ∈ pureReads next tail, dual u = false) :
    35 - S ≤ countGt S (allSrcs tail) + exitReadsAbove S p := by
  obtain ⟨row,col,coord,hcols⟩ := four_contracted_outputs dual hz hne
  have hd := runOps_preserves_validDeg pre hr
    (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1)
  let proj := rankLossProjection dual coord
  let seeds := [linearPorts extra]
  have gate : ∀ before j after mb ma cb ca, tail = before ++ j :: after →
      runOps next cn before = some (mb,cb) → stepInst mb cb j = some (ma,ca) →
      MulPorts proj seeds j mb ma := by
    intro before j after mb ma cb ca he hb hj hm v hv
    have hvd := runOps_preserves_validDeg before hb (stepInst_preserves_validDeg hd hs)
    cases j with
    | mul d s t =>
      have zero := product_projects_zero dual coord hz ha hvd hj
        (fun a w hsrc hmem hq => hkill _ (he ▸ read_mem before after hb hj hsrc hmem hq)) hv
      change InSpan portSpace seeds (rankLossProjection dual coord v)
      rw [zero]
      exact inSpan_zero portSpace seeds
    | add | sub | copy => contradiction
  -- Use the existing distinct live-address certificate with a formal
  -- generator which is carried by the replay but never created by a gate.
  let gs := (liveTau tail p.outputs).map (fun a => proj ((memGet next a).getD [])) ++ seeds
  obtain ⟨hfinal,hreads⟩ := replay_ports proj (rankLossProjection_add dual coord ha)
    (rankLossProjection_sub dual coord ha) seeds gs
    (fun _ h => List.mem_append_right _ h) tail p.outputs ht gate (by
      intro a h v hv
      apply inSpan_mem portSpace gs
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨a, (mem_dedupNat _).mpr h, by simp [hv]⟩)
  have tailPorts : ∀ u ∈ pureReads next tail, InSpan portSpace gs (linearPorts u) := by
    intro u hu
    obtain ⟨before,j,after,mb,cb,a,v,he,hb,ha',hv,hq,rfl⟩ := reads_source ht hu
    have h := hreads before j after mb cb a v he hb ha' hv
    have eq : proj v = linearPorts (lOfPoly v) := by
      funext k
      by_cases hk : k < 32
      · simp [proj, rankLossProjection, linearPorts, hk]
      · simp only [proj, rankLossProjection, linearPorts, dite_eq_right hk, hq]
        split
        · exact hz
        · rfl
    rwa [eq] at h
  have allPorts : ∀ u ∈ pureReads m (i :: tail), InSpan portSpace gs (linearPorts u) := by
    intro u hu
    rw [pureReads_cons hs, List.mem_append] at hu
    rcases hu with head | later
    · rcases hcover u head with rfl | later
      · apply inSpan_mem portSpace gs
        exact List.mem_append_right _ (by simp [seeds])
      · exact tailPorts u later
    · exact tailPorts u later
  have hw := witnesses_span p hc dual coord row col hcols _ hfull gs allPorts hfinal
  have hdim := pivots_le_length portSpace gs witnesses (fun j v => v j)
    (fun _ => rfl) (fun _ _ _ => rfl)
    (by simpa only [witnesses_len] using witnesses_pivot) hw
  have hcharge := suffix_exit_reads_ge S p tail ht (collectOutputs_props p.outputs hc).2.1
  simp only [witnesses_len, gs, seeds, List.length_append, List.length_map,
    List.length_cons, List.length_nil, Nat.zero_add] at hdim
  omega

-- Both source orders use the same characterization of a pure pivot port.
private theorem pivot_port_cases {m : Mem} {d s t : Nat} {x y : Poly}
    (hx : memGet m s = some x) (hy : memGet m t = some y) :
    ∀ u ∈ stepPure m (.mul d s t), u = lOfPoly x ∨ u = lOfPoly y := by
  intro u hu
  obtain ⟨a,v,src,mem,_,rfl⟩ := stepPure_iff.mp hu
  simp [instSrcs] at src
  rcases src with rfl | rfl
  · exact Or.inl (congrArg lOfPoly (Option.some.inj (mem.symm.trans hx)))
  · exact Or.inr (congrArg lOfPoly (Option.some.inj (mem.symm.trans hy)))

-- The first-read recurrence below reuses the four-use argument from attempt 573.
private theorem unread_hit_zero (a : Nat) (written ss : List Nat) (quiet : a ∉ ss) :
    unwAddrHits a written ss = 0 := by
  induction ss with
  | nil => rfl
  | cons s rest ih =>
    have ne : s ≠ a := fun eq => quiet (by simp [eq])
    have restQuiet : a ∉ rest := fun h => quiet (List.Mem.tail _ h)
    simp [unwAddrHits, sumList, b2n, ne] at ih ⊢
    exact ih restQuiet

private theorem unread_prefix_hits (a : Nat) (past tail : List Inst)
    {initial m : Mem} {c cm : Nat} (run : runOps initial c past = some (m,cm))
    (quiet : a ∉ allSrcs past) (written : List Nat) :
    ∃ seen,
      traceUnwNonMulHits a initial written (past ++ tail) =
        traceUnwNonMulHits a m seen tail ∧
      traceUnwMulHits a initial written (past ++ tail) =
        traceUnwMulHits a m seen tail := by
  induction past generalizing initial c written with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    exact ⟨written, rfl, rfl⟩
  | cons i rest ih =>
    simp only [allSrcs, List.mem_append, not_or] at quiet
    simp only [runOps] at run
    cases hs : stepInst initial c i with
    | none => simp [hs] at run
    | some result =>
      obtain ⟨next, cost⟩ := result
      rw [hs] at run
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      obtain ⟨seen, nonmul, mul⟩ := ih run quiet.2 (instDst i :: written)
      refine ⟨seen, ?_, ?_⟩
      · simpa only [List.cons_append, traceUnwNonMulHits, hs0,
          unread_hit_zero a written (instSrcs i) quiet.1, ite_self, Nat.zero_add] using nonmul
      · simpa only [List.cons_append, traceUnwMulHits, hs0,
          unread_hit_zero a written (instSrcs i) quiet.1, ite_self, Nat.zero_add] using mul

open FourUse

/-- A first original read in the multiplication is followed by a pure read of
that original before its first overwrite. The pivot alone offers only two
multiplication ports, whereas the original needs four or a nonmul use. -/
private theorem first_mul_later_pure (p : Program) (hv : ValidMatmul4x4 p) (u : Fin 32)
    {past tail : List Inst} {d s t : Nat} {m next f : Mem} {c cn cf : Nat}
    (split : p.ops = past ++ .mul d s t :: tail)
    (run : runOps (p.inputs.zip (symbolicInputs 4)) 0 past = some (m,c))
    (step : stepInst m c (.mul d s t) = some (next,cn))
    (finish : runOps next cn tail = some (f,cf))
    (collect : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (quiet : nthDef 0 p.inputs u.val ∉ allSrcs past) :
    (∃ v, memGet m (nthDef 0 p.inputs u.val) = some v ∧ lOfPoly v = unitVec u) ∧
      unitVec u ∈ pureReads next tail := by
  classical
  obtain ⟨len, _, nodup, _, _, total, collectTotal⟩ := unpack_valid p hv
  let a := nthDef 0 p.inputs u.val
  let initial := p.inputs.zip (symbolicInputs 4)
  have after : runOps m c (.mul d s t :: tail) = some (f,cf) := by
    simpa only [runOps, step] using finish
  have ulen : u.val < p.inputs.length := by rw [len]; exact u.isLt
  have elen : p.inputs.length = (symbolicInputs 4).length := by rw [len]; rfl
  obtain ⟨v, original⟩ := memGet_zip_of_mem_keys (vs := symbolicInputs 4) elen
    (nthDef_mem 0 p.inputs u.val ulen)
  obtain ⟨j,hj,haddr,hval⟩ := memGet_zip_index elen original
  have eq := nthDef_inj_of_noDup 0 p.inputs nodup j u.val hj ulen haddr
  subst j
  have lin : lOfPoly v = unitVec u := by
    funext k
    rw [← hval, lOfPoly_symbolicInputs4 u.isLt k]
    change (u.val == k.val) = (k.val == u.val)
    exact BEq.comm
  have unread : u ∈ unreadIdxs p.inputs past := by simp [unreadIdxs, mem_finList, quiet]
  obtain ⟨unwritten, _, _⟩ := unread_isolation_at_tau p past (.mul d s t :: tail)
    len run after collect unread
  have atCut : memGet m a = some v := (runOps_not_dst_eq past run unwritten).trans original
  refine ⟨⟨v, atCut, lin⟩, ?_⟩
  obtain ⟨seen, nonmul, mul⟩ :=
    unread_prefix_hits a past (.mul d s t :: tail) run quiet []
  have four := unw_input_4read p len total collectTotal u
  change 4 ≤ 4 * traceUnwNonMulHits a initial [] p.ops +
    traceUnwMulHits a initial [] p.ops at four
  rw [split, nonmul, mul] at four
  obtain ⟨_, step0⟩ := stepInst_zero_of_some step
  simp only [traceUnwNonMulHits, traceUnwMulHits, step0, isMulInst, ite_true, Nat.zero_add] at four
  have atMostTwo : unwAddrHits a seen [s,t] ≤ 2 := by
    unfold unwAddrHits
    simp only [sumList]
    unfold b2n
    split <;> split <;> omega
  rw [← lin]
  apply RankLossBoundary.pure_mem_of_unwritten a v
    (initMem_validDeg_and_qZero p.inputs _ _ original).2 tail (d :: seen) finish
  · intro fresh
    have ne : a ≠ d := fun eq => fresh (by simp [eq])
    exact (stepInst_other_eq step ne).trans atCut
  · change 0 < traceUnwNonMulHits a next (d :: seen) tail +
      traceUnwMulHits a next (d :: seen) tail
    change 4 ≤ 4 * traceUnwNonMulHits a next (d :: seen) tail +
      (unwAddrHits a seen [s,t] + traceUnwMulHits a next (d :: seen) tail) at four
    omega


/-- A first original read at the rank-loss multiplication charges both pivot
ports outside the strict-tail requirement. -/
theorem first_arrival_tail_reads (p : Program) (hv : ValidMatmul4x4 p) (S : Nat)
    (dual : LinVec → Bool) (hz : dual vZero = false)
    (ha : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    (hne : ∃ k, dual (unitVec k) = true) (u : Fin 32)
    {pre tail : List Inst} {d s t : Nat} {m next f : Mem} {c cn cf : Nat}
    (split : p.ops = pre ++ .mul d s t :: tail)
    (hr : runOps (p.inputs.zip (symbolicInputs 4)) 0 pre = some (m,c))
    (hs : stepInst m c (.mul d s t) = some (next,cn))
    (ht : runOps next cn tail = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (hfull : ∀ k, InSpan linXorMod (pureReads m (.mul d s t :: tail)) (unitVec k))
    (hkill : ∀ v ∈ pureReads next tail, dual v = false)
    (quiet : nthDef 0 p.inputs u.val ∉ allSrcs pre)
    (reads : nthDef 0 p.inputs u.val ∈ instSrcs (.mul d s t)) :
    countGt S (allSrcs pre) + countGt S (instSrcs (.mul d s t)) + (35 - S) ≤
      opsReadsAbove S p + exitReadsAbove S p := by
  obtain ⟨⟨v, atCut, lin⟩, later⟩ := first_mul_later_pure p hv u split hr hs ht hc quiet
  obtain ⟨x,y,z,hx,hy,_,_⟩ := stepInst_mul_inv hs
  have cover : ∃ extra, ∀ w ∈ stepPure m (.mul d s t),
      w = extra ∨ w ∈ pureReads next tail := by
    simp [instSrcs] at reads
    rcases reads with home | home
    · rw [home, hx, Option.some.injEq] at atCut
      subst v
      refine ⟨lOfPoly y, fun w hw => ?_⟩
      rcases pivot_port_cases hx hy w hw with eq | eq
      · exact Or.inr (eq.symm ▸ lin ▸ later)
      · exact Or.inl eq
    · rw [home, hy, Option.some.injEq] at atCut
      subst v
      refine ⟨lOfPoly x, fun w hw => ?_⟩
      rcases pivot_port_cases hx hy w hw with eq | eq
      · exact Or.inl eq
      · exact Or.inr (eq.symm ▸ lin ▸ later)
  obtain ⟨extra, hcover⟩ := cover
  have bound := strict_tail_reads p S dual hz ha hne extra hr hs ht hc hfull hcover hkill
  have counts : opsReadsAbove S p = countGt S (allSrcs pre) +
      (countGt S (instSrcs (.mul d s t)) + countGt S (allSrcs tail)) := by
    unfold opsReadsAbove
    rw [split, sumList_ops_eq_countGt_allSrcs, allSrcs_append, countGt_append]
    change _ + countGt S (instSrcs (.mul d s t) ++ allSrcs tail) = _
    rw [countGt_append]
  omega

end Matmul4x4.Proofs.PivotTailRank
