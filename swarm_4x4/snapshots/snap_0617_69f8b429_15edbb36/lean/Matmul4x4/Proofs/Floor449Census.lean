import Matmul4x4.Proofs.Floor449Tiers

namespace Matmul4x4.Proofs.Floor449Census
open Classical Matmul4x4.Spec Pigeonhole TierDecomp Algebra SpaceTime FourUse Cap448FamilyProgram Floor449Tiers

/-- Exact premises of the tier and mixed-arrival projection. Each counter
in the program theorem below belongs to the same physical read trace. -/
structure Counts (limit c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ r₉ d H G vertices clean mix : Nat) : Prop where
  hc1 : 31 ≤ c + n₁
  hc4 : 28 ≤ c + n₄
  hcut3 : 93 ≤ 3*n₄ + m₄ + 3*q₄
  he : 12 ≤ e₄
  hspill : 13 ≤ q₄ + e₄
  hr9 : 34 ≤ r₉
  hreserve0 : n₀ + 3*prod + d + 32 ≤ t₀
  hreserve1 : prod + 2*d + 32 ≤ 2*q₁
  hhall : 264 ≤ 2*n₀ + 2*m₄ + 4*prod + 2*d
  hhall9 : 316 ≤ 2*c + 2*n₀ + 4*prod + 2*r₉ + 2*d
  hcap : n₁ + n₄ + m₄ + q₄ + t₀ + prod + q₁ + e₄ + r₉ ≤ limit
  hgl : c ≤ 4*G
  hgu : 4*G ≤ c + 3
  hI : c + G + 120 ≤ H
  hf4 : H ≤ n₁ + m₄ + 2*prod + d + 4
  hf9 : H + 22 ≤ c + n₁ + 2*prod + r₉ + d
  hm4 : 2*H ≤ n₀ + m₄ + 4*prod + 2*d + 36
  hm9 : 2*H ≤ c + n₀ + 4*prod + r₉ + 2*d + 10
  hl4 : 2*H + 24 ≤ c + 2*n₀ + 2*m₄ + 4*prod + 2*d
  hl9 : 2*H + 76 ≤ 3*c + 2*n₀ + 4*prod + 2*r₉ + 2*d
  hcopyR4 : 2*H + 88 ≤ c + n₀ + 2*m₄ + t₀ + 2*prod
  hcopyR9 : 2*H + 140 ≤ 3*c + n₀ + t₀ + 2*prod + 2*r₉
  hphys : H ≤ 2*prod + vertices
  hv4 : vertices ≤ n₁ + m₄ + d + 4
  hv9 : vertices + 22 ≤ c + n₁ + r₉ + d
  hvc4 : 2*vertices ≤ n₀ + m₄ + 2*d + 36
  hvc9 : 2*vertices ≤ c + n₀ + r₉ + 2*d + 10
  overlap : q₄ ≤ 2 → 96 ≤ 3*n₄+m₄+q₄+2*(q₄-1)
  finals : q₄ ≤ 2 → TwoFinalCuts.loss q₄ ≤ n₄+m₄
  alt1 : ((40 ≤ prod)) ∨ ((121 ≤ H))
  alt2 : ((2*H + 29 ≤ m₄ + t₀ + 2*prod)) ∨ ((2*H ≤ n₀ + m₄ + 4*prod + 36))
  alt3 : ((2*H + 55 ≤ c + t₀ + 2*prod + r₉)) ∨ ((2*H ≤ c + n₀ + 4*prod + r₉ + 10))
  alt4 : ((3*c + G + 152 ≤ 4*prod) ∧ (39 ≤ prod)) ∨ ((5*c + 485 ≤ 4*H))
  clean_floor : 480+5*clean ≤ 4*vertices+8*prod
  clean_strong : (prod≤38 ∨ 4*prod < 152+3*clean+(clean+3)/4) → 485+5*clean≤4*vertices+8*prod
  mask : 32+2*vertices+mix ≤ clean+2*(4+m₄+n₀+(2^mix-1))
  raw : 32+2*vertices+mix ≤ clean+2*(4+m₄+n₀+d)

theorem program_counts (p : Program) (hv : ValidMatmul4x4 p) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let ws := collectEssMulWedgesExact m p.ops p.outputs
    ∃ freq : List LinVec, freq.Nodup ∧
      (∀ e∈freq, 4≤(ws.filter (fun w : LinVec × LinVec => decide (w.1=e ∨ w.2=e))).length) ∧
      ∃ clean, Counts (shallow p) freq.length (traceNonMulQZero 0 m p.ops)
        (traceNonMulQZero 1 m p.ops) (traceNonMulQZero 4 m p.ops)
        (traceMulQZero 4 m p.ops) (traceCount isQNonZero 4 m p.ops)
        (opsReadsAbove 0 p) ws.length (traceCount isQNonZero 1 m p.ops)
        (exitReadsAbove 4 p) (opsReadsAbove 9 p + exitReadsAbove 9 p)
        (cancellationReads m p.ops) (SmallProductTierCovers.incidence freq.length ws.length)
        ((freq.length+3)/4) (SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd)
        clean (MixedSupply.mixed m p.ops) := by
  dsimp only
  obtain ⟨hlen_in, hpos_in, hnd_in, finalMem, opsCost, hrun, hcol⟩ := unpack_valid p hv
  let initMem := List.zip p.inputs (symbolicInputs 4)
  have hops_pos := runOps_srcs_pos p.ops hrun
  obtain ⟨hlen_out_nd, hout_pos, hnd_out⟩ := noDup_outputs_of_valid hcol
  have htier := cost_ge_tier_sum p hops_pos hout_pos
  have hexit0 : exitReadsAbove 0 p ≥ 16 := by
    have h := countGt_ge_sub 0 p.outputs hout_pos hnd_out
    unfold exitReadsAbove; omega
  have hexit1 : exitReadsAbove 1 p ≥ 15 := by
    have h := countGt_ge_sub 1 p.outputs hout_pos hnd_out
    unfold exitReadsAbove; omega
  have hexit4 : exitReadsAbove 4 p ≥ 12 := by
    have h := countGt_ge_sub 4 p.outputs hout_pos hnd_out
    unfold exitReadsAbove; omega
  have hcw9 := Matmul4x4.Proofs.CutwidthM1.cutwidth_tier9_ge_34 p hlen_in hnd_in hrun hcol
  have hcw16 := Matmul4x4.Proofs.CutwidthM1.cutwidth_tier16_ge_20 p hlen_in hnd_in hrun hcol
  have hsplit0 := opsReadsAbove_0_eq_three_split p.ops hrun
  have hsplit1 := opsReadsAbove_eq_two_split 1 p.ops hrun
  have hsplit4 := opsReadsAbove_eq_two_split 4 p.ops hrun
  have hqz_sp0 := traceQZero_eq_nonMul_add_mul 0 p.ops initMem
  have hqz_sp1 := traceQZero_eq_nonMul_add_mul 1 p.ops initMem
  have hqz_sp4 := traceQZero_eq_nonMul_add_mul 4 p.ops initMem
  obtain ⟨hm0, hm1⟩ := traceMulQZero_0_and_1_ge_ess p.ops initMem finalMem 0 opsCost p.outputs hrun
    (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1)
  have hspill25 : 10 ≤ opsReadsAbove 25 p + exitReadsAbove 25 p :=
    RankLossResult.rank_loss_reads p hv 25
  have hvd0 : ∀ a v, memGet initMem a = some v → ValidDeg v :=
    fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1
  have hseen0 : ∀ a v, memGet initMem a = some v → isH3 (qOfPoly v) → qOfPoly v ∈ ([] : List QuadForm) :=
    fun a v hm hh3 => False.elim (hh3 (by
      rw [(initMem_validDeg_and_qZero p.inputs a v hm).2]
      exact imDimLe_mono (show 0 ≤ 2 by omega) imDimLe_zero))
  obtain ⟨hvlog, hfin_seen, hqnz1_ge, hhi0_ge⟩ :=
    buildCreations_props p.ops initMem finalMem 0 opsCost [] hrun hvd0 hseen0
  have hlow0_ge := Matmul4x4.Proofs.CreationCluster.buildCreations_lowCost_bound
    p.ops initMem finalMem 0 opsCost [] hrun hvd0 hseen0
  simp only [List.nil_append] at hfin_seen
  obtain ⟨hlen_out, _, hnth_out⟩ := collectOutputs_props p.outputs hcol
  rw [expectedMatmulOutputs4_len] at hlen_out
  have hcout_in_recs : ∀ q ∈ cOutList, q ∈ (buildCreations initMem [] p.ops).map CreationRec.q := by
    intro q hq
    simp only [cOutList, List.mem_map] at hq
    obtain ⟨idx, _, rfl⟩ := hq
    have hidx : idx.val < p.outputs.length := by rw [hlen_out]; exact idx.isLt
    have hm := hnth_out idx.val hidx
    have hq_eq : qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val) = cOutIdx idx := by
      have : idx.val = 4 * (idx.val / 4) + idx.val % 4 := by omega
      conv => lhs; rw [this]
      exact qOfPoly_expected ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩
    have hh3 : isH3 (qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val)) := by
      intro hd2; rw [hq_eq] at hd2
      exact cOutIdx_not_imDimLe_7 idx (imDimLe_mono (show 2 ≤ 7 by omega) hd2)
    rw [← hq_eq]
    exact hfin_seen _ _ hm hh3
  obtain ⟨hrecs_32, hcost_2n⟩ :=
    Matmul4x4.Proofs.CreationCluster.creation_cluster_bounds (buildCreations initMem [] p.ops) hvlog hcout_in_recs
  obtain ⟨frequent, hnd, htouched, hfreq⟩ :=
    UntouchedRank.missed_directions_exact p hlen_in hpos_in hnd_in hrun hcol
  let prod := (collectEssMulWedgesExact initMem p.ops p.outputs).length
  have hsub := (ExactProducts.sublist p.ops initMem p.outputs).length_le
  have hreserve := joint_quadratic_reads_reserved p hrun hcol
  have hspill := ResidentCut.exit_or_spill p hrun hcol
  have hoverlap := ResidentCut.overlap_small p hlen_in hpos_in hnd_in hrun hcol
  -- The nine-cell tier has at least 23 − c nonmultiplication reads and
  -- seven exit reads, leaving only its remaining budget for product operands.
  have hspill9 := ResidentCut.exit_or_spill_at 9 (by decide) p hrun hcol
  have hsplit9 := opsReadsAbove_eq_two_split 9 p.ops hrun
  have hqz_sp9 := traceQZero_eq_nonMul_add_mul 9 p.ops initMem
  have hbudget9 : 31 + traceMulQZero 9 initMem p.ops ≤
      frequent.length + (opsReadsAbove 9 p + exitReadsAbove 9 p) := by
    have htouch9 := htouched 9
    unfold opsReadsAbove
    dsimp only [initMem] at *
    omega
  let r₉ := opsReadsAbove 9 p + exitReadsAbove 9 p
  let cancels := cancellationReads initMem p.ops
  have hreserve0 := QuadraticReserve.reserve p hrun hcol
  have hsplit0two := opsReadsAbove_eq_two_split 0 p.ops hrun
  have hqreserve : traceNonMulQZero 0 initMem p.ops + 3 * prod + 32 + cancels ≤
      opsReadsAbove 0 p := by
    unfold opsReadsAbove
    dsimp only [prod, initMem, cancels] at *
    omega
  have htwo (hq : traceCount isQNonZero 4 initMem p.ops ≤ 2) :
      TwoFinalCuts.loss (traceCount isQNonZero 4 initMem p.ops) ≤
        traceNonMulQZero 4 initMem p.ops + traceMulQZero 4 initMem p.ops := by
    have h := TwoFinalCuts.small_quadratic_budget p hlen_in hnd_in hrun hcol hq
    exact hqz_sp4 ▸ h

  have hcap : opsReadsAbove 0 p +
      (traceNonMulQZero 1 initMem p.ops + prod + traceCount isQNonZero 1 initMem p.ops) +
      (traceNonMulQZero 4 initMem p.ops + traceMulQZero 4 initMem p.ops +
       traceCount isQNonZero 4 initMem p.ops + exitReadsAbove 4 p) + r₉ ≤ shallow p := by
    dsimp only [prod, initMem, r₉] at *
    unfold shallow
    unfold opsReadsAbove at hcw9 hcw16 hspill25 htier ⊢
    omega
  let H := SmallProductTierCovers.incidence frequent.length prod
  let G := (frequent.length + 3) / 4
  have hI : frequent.length + G + 120 ≤ H := by
    dsimp only [H, G, SmallProductTierCovers.incidence, StrictTierCovers.incidence]
    omega
  have hP : 40 ≤ prod ∨ 121 ≤ H := by
    by_cases hx : prod < 40
    · apply Or.inr
      change 121 ≤ SmallProductTierCovers.incidence frequent.length prod
      unfold SmallProductTierCovers.incidence StrictTierCovers.incidence
      rw [ite_eq_left hx]
      exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    · exact Or.inl (by omega)
  obtain ⟨hcombined4, hpaired4, hhall4⟩ :=
    SmallProductTierCovers.at_tier 4 (by decide) p hlen_in hrun hcol frequent hnd hfreq
  obtain ⟨hcombined9, hpairS9, hhallS9⟩ :=
    SmallProductTierCovers.at_tier 9 (by decide) p hlen_in hrun hcol frequent hnd hfreq
  have hcreate4 := (SmallProductTierCovers.creation_reserve 4 p hlen_in hrun hcol frequent hnd hfreq).2.2
  have hcreate9 := (SmallProductTierCovers.creation_reserve 9 p hlen_in hrun hcol frequent hnd hfreq).2.2
  let ws := collectEssMulWedgesExact initMem p.ops p.outputs
  let vertices := SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd
  have vmin (ys : List LinVec) (cov : ∀ w ∈ ws, w.1∈ys ∧ w.2∈ys) : vertices ≤ ys.length :=
    SaturatedLeafRows.distinct_le_cover ws Prod.fst Prod.snd ys cov
  obtain ⟨ks,hks,hcov⟩ := SaturatedLeafRows.distinct_cover ws Prod.fst Prod.snd
  have hphys := SmallProductTierCovers.cover_incidence SmallProductTierCovers.stronger ws ks frequent
    (ExactProducts.spans_outputs p hrun hcol) hcov hnd hfreq
  obtain ⟨k4,cover4,bound4⟩ := CopyCharge.paired_cover 4 (by decide) p hrun
  obtain ⟨k9,cover9,bound9⟩ := CopyCharge.paired_cover 9 (by decide) p hrun
  obtain ⟨full,cheap,hfull,hcheap,both⟩ := CheapScan.combined_cover 9 p hrun
  have dv4 := vmin k4 cover4
  have dv9 := vmin k9 cover9
  have dvf := vmin full hfull
  have dvc := vmin cheap hcheap
  have hcut3 := LoomisWhitney.lw_tier4_a3_ge_93 p hlen_in hpos_in hnd_in hrun hcol
  obtain ⟨full4,cheap4,hfull4,hcheap4,both4⟩ := CheapScan.combined_cover 4 p hrun
  have df4 := vmin full4 hfull4
  have dc4 := vmin cheap4 hcheap4
  have hcopyR9 := (SmallProductTierCovers.creation_reserve 9 p hlen_in hrun hcol frequent hnd hfreq).1
  have hcopyR4 := (SmallProductTierCovers.creation_reserve 4 p hlen_in hrun hcol frequent hnd hfreq).1
  obtain ⟨clean,cl,vis,mask,raw⟩ := MixedSupply.program_budget 4 p hv
  refine ⟨frequent,hnd,hfreq,clean,?_⟩
  change Counts (shallow p) frequent.length (traceNonMulQZero 0 initMem p.ops)
      (traceNonMulQZero 1 initMem p.ops) (traceNonMulQZero 4 initMem p.ops)
      (traceMulQZero 4 initMem p.ops) (traceCount isQNonZero 4 initMem p.ops) (opsReadsAbove 0 p)
      prod (traceCount isQNonZero 1 initMem p.ops) (exitReadsAbove 4 p) r₉ cancels H G vertices clean (MixedSupply.mixed initMem p.ops)
  constructor
  · exact htouched 1
  · exact htouched 4
  · exact hcut3
  · exact hexit4
  · dsimp only [initMem] at *; omega
  · exact hcw9
  · omega
  · dsimp only [prod, cancels, initMem] at hreserve ⊢; omega
  · dsimp only [prod,cancels,initMem,H,G] at hhall4 hI ⊢; omega
  · dsimp only [prod,cancels,initMem,H,G,r₉] at hhallS9 hI hbudget9 ⊢; omega
  · omega
  · dsimp only [G]; omega
  · dsimp only [G]; omega
  · exact hI
  · dsimp only [prod, cancels, initMem, H] at hpaired4 ⊢; omega
  · dsimp only [prod, cancels, initMem, H, r₉] at hpairS9 hbudget9 ⊢; omega
  · dsimp only [prod, cancels, initMem, H] at hcombined4 ⊢; omega
  · dsimp only [prod, cancels, initMem, H, r₉] at hcombined9 hbudget9 ⊢; omega
  · dsimp only [prod, cancels, initMem, H] at hhall4 ⊢; omega
  · dsimp only [prod, cancels, initMem, H, r₉] at hhallS9 hbudget9 ⊢; omega
  · dsimp only [prod, initMem, H] at hcopyR4 hrecs_32 ⊢; omega
  · dsimp only [prod, initMem, H,r₉] at hcopyR9 hrecs_32 hbudget9 ⊢; omega
  · dsimp only [vertices,H,ws,prod] at hphys hks ⊢; omega
  · dsimp only [initMem,cancels] at bound4 ⊢; omega
  · dsimp only [initMem,cancels,r₉] at hbudget9 bound9 ⊢; omega
  · dsimp only [initMem,cancels] at both4 ⊢; omega
  · dsimp only [initMem,cancels,r₉] at hbudget9 both ⊢; omega
  · exact hoverlap
  · exact htwo
  · exact hP
  · dsimp only [prod, initMem, H] at hcreate4 hrecs_32 ⊢
    rcases hcreate4 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · dsimp only [prod, initMem, H, r₉] at hcreate9 hrecs_32 hbudget9 ⊢
    rcases hcreate9 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

  · by_cases vis : prod ≤ 38 ∨ 4*prod < 152+3*frequent.length+(frequent.length+3)/4
    · apply Or.inr
      have hl : 122+frequent.length+frequent.length/4 ≤ H := by
        unfold H SmallProductTierCovers.incidence
        rw [ite_eq_left vis]
        exact Nat.le_max_right _ _
      omega
    · exact Or.inl ⟨by dsimp only [G]; omega, by omega⟩
  · exact cl
  · exact vis
  · exact mask
  · exact raw

end Matmul4x4.Proofs.Floor449Census
