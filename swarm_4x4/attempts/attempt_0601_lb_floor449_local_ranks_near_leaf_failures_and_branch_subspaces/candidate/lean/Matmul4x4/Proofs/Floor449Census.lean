import Matmul4x4.Proofs.Floor449Tiers

namespace Matmul4x4.Proofs.Floor449Census
open Classical Matmul4x4.Spec Pigeonhole TierDecomp Algebra SpaceTime FourUse Cap448FamilyProgram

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

open CharacterRows CharacterIntersection TaggedAdjacency
/-- The cap-448 profiles are impossible at any cost for any exact tagged
graph with a covering list of used endpoint directions. -/
theorem exclude_old (rs : List Row) (ks : List LinVec) (c : Nat) (nd : ks.Nodup)
    (forms : ∀ f, selected f rs=omegaMat4 (f16Mat f))
    (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (used : ∀ k∈ks,0<ContractedEndpointBudget.degree rs k) :
    (rs.length,c,ks.length,ContractedEndpointBudget.B rs ks,ContractedEndpointBudget.Z rs ks,
      (AllLeafFailures.high rs ks).length,(AllLeafFailures.near rs ks).length) ∉ Cap448Physical.joinedProfiles := by
  intro hm
  obtain ⟨n,vs,ad⟩ := PhysicalEndpointCensus.of_profile rs ks c nd forms cover used hm
  obtain ⟨rfl,len,nh,nn⟩ := FourMaskOutcome.only_five n vs ad
  exact FiveOccupancyParity.no_five vs ad len nh nn

set_option maxHeartbeats 4000000 in
theorem split_ranges {c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ r₉ d H G vertices clean mix : Nat}
    (h : Counts 388 c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ r₉ d H G vertices clean mix) :
    26 ≤ prod ∧ prod ≤ 42 ∧ 40 ≤ vertices ∧ vertices ≤ 70 ∧ c ≤ 6 := by
  have qsplit : (q₄≤0 ∧ 0≤q₄ ∧ 96≤3*n₄+m₄ ∧ 43≤n₄+m₄) ∨
      (q₄≤1 ∧ 1≤q₄ ∧ 95≤3*n₄+m₄ ∧ 42≤n₄+m₄) ∨
      (q₄≤2 ∧ 2≤q₄ ∧ 92≤3*n₄+m₄ ∧ 39≤n₄+m₄) ∨ 3≤q₄ := by
    by_cases many : 3≤q₄
    · exact Or.inr (Or.inr (Or.inr many))
    have ov := h.overlap (by omega)
    have fin := h.finals (by omega)
    have cases : q₄=0 ∨ q₄=1 ∨ q₄=2 := by omega
    rcases cases with rfl|rfl|rfl <;> simp [TwoFinalCuts.loss] at fin <;> omega
  rcases qsplit with ⟨hqa,hqb,hqov,hqfinal⟩ | ⟨hqa,hqb,hqov,hqfinal⟩ | ⟨hqa,hqb,hqov,hqfinal⟩ | hqa
  all_goals rcases h.alt1 with hp0|hp1
  all_goals rcases h.alt4 with ⟨outside,large⟩|surplus
  · have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hspill) (Nat.mul_le_mul_left 26 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hcap) (Nat.mul_le_mul_left 9 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hl9) (Nat.mul_le_mul_left 26 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 26 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 25 hp0) (Nat.mul_le_mul_left 10 outside)))))
    omega
  · have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 h.hc1) (Nat.mul_le_mul_left 14 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 14 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 7 h.hreserve1) (Nat.mul_le_mul_left 14 h.hcap)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 14 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 15 hp0) (Nat.mul_le_mul_left 6 surplus)))))
    omega
  · have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hspill) (Nat.mul_le_mul_left 26 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hcap) (Nat.mul_le_mul_left 9 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hl9) (Nat.mul_le_mul_left 26 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 26 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 10 outside) (Nat.mul_le_mul_left 25 large)))))
    omega
  · refine ⟨?_,?_,?_,?_,?_⟩
    · apply Classical.byContradiction
      intro hn
      have bad : prod ≤ 25 := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hc4) (Nat.mul_le_mul_left 12 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hreserve1) (Nat.mul_le_mul_left 12 h.hcap)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hf4) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hm9) (Nat.mul_le_mul_left 4 h.hcopyR9))) (Nat.add_le_add (Nat.mul_le_mul_left 7 (Nat.zero_le c)) (Nat.add_le_add (Nat.mul_le_mul_left 7 surplus) (Nat.mul_le_mul_left 6 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : 43 ≤ prod := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 18 h.hspill) (Nat.mul_le_mul_left 18 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 18 h.hcap) (Nat.mul_le_mul_left 10 h.hf4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9 h.hl9) (Nat.add_le_add (Nat.mul_le_mul_left 8 (Nat.zero_le d)) (Nat.mul_le_mul_left 5 hqov))) (Nat.add_le_add (Nat.mul_le_mul_left 3 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 7 surplus) (Nat.mul_le_mul_left 25 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : vertices ≤ 39 := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hspill) (Nat.mul_le_mul_left 4 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hcap) (Nat.mul_le_mul_left 2 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) (Nat.mul_le_mul_left 4 hqfinal))) (Nat.add_le_add hp1 (Nat.add_le_add (Nat.mul_le_mul_left 2 surplus) (Nat.mul_le_mul_left 5 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : 71 ≤ vertices := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 48 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 48 h.hspill) (Nat.mul_le_mul_left 32 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 48 h.hcap) (Nat.mul_le_mul_left 36 h.hf4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hcopyR9) (Nat.mul_le_mul_left 12 h.hv4))) (Nat.add_le_add (Nat.mul_le_mul_left 13 (Nat.zero_le c)) (Nat.add_le_add (Nat.mul_le_mul_left 25 surplus) (Nat.mul_le_mul_left 12 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : 7 ≤ c := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hspill) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hcap) (Nat.mul_le_mul_left 16 h.hf4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.mul_le_mul_left 4 h.hcopyR9))) (Nat.add_le_add (Nat.mul_le_mul_left 8 hqov) (Nat.add_le_add (Nat.mul_le_mul_left 13 surplus) (Nat.mul_le_mul_left 27 bad)))))
      omega
  · have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hspill) (Nat.mul_le_mul_left 26 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hcap) (Nat.mul_le_mul_left 9 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hl9) (Nat.mul_le_mul_left 26 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 26 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 25 hp0) (Nat.mul_le_mul_left 10 outside)))))
    omega
  · have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 h.hc1) (Nat.mul_le_mul_left 14 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 14 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 7 h.hreserve1) (Nat.mul_le_mul_left 14 h.hcap)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 14 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 15 hp0) (Nat.mul_le_mul_left 6 surplus)))))
    omega
  · refine ⟨?_,?_,?_,?_,?_⟩
    · apply Classical.byContradiction
      intro hn
      have bad : prod ≤ 25 := by omega
      have sum := (Nat.add_le_add large bad)
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : 43 ≤ prod := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hspill) (Nat.mul_le_mul_left 26 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hcap) (Nat.mul_le_mul_left 9 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hl9) (Nat.mul_le_mul_left 26 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 26 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 10 outside) (Nat.mul_le_mul_left 25 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : vertices ≤ 39 := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hspill) (Nat.mul_le_mul_left 4 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hcap) (Nat.mul_le_mul_left 2 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.mul_le_mul_left 5 h.hphys))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) (Nat.mul_le_mul_left 4 hqfinal)) (Nat.add_le_add hp1 (Nat.mul_le_mul_left 5 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : 71 ≤ vertices := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hc1) (Nat.mul_le_mul_left 26 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hreserve1) (Nat.mul_le_mul_left 26 h.hcap)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hgl) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hvc9) (Nat.mul_le_mul_left 26 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 16 outside) (Nat.add_le_add (Nat.mul_le_mul_left 53 large) (Nat.mul_le_mul_left 52 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : 7 ≤ c := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hspill) (Nat.mul_le_mul_left 32 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hcap) (Nat.mul_le_mul_left 13 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hl9) (Nat.mul_le_mul_left 32 (Nat.zero_le d)))) (Nat.add_le_add (Nat.mul_le_mul_left 32 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 20 outside) (Nat.mul_le_mul_left 25 bad)))))
      omega
  · refine ⟨?_,?_,?_,?_,?_⟩
    · apply Classical.byContradiction
      intro hn
      have bad : prod ≤ 25 := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hc4) (Nat.mul_le_mul_left 12 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hreserve1) (Nat.mul_le_mul_left 12 h.hcap)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hf4) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hm9) (Nat.mul_le_mul_left 4 h.hcopyR9))) (Nat.add_le_add (Nat.mul_le_mul_left 7 (Nat.zero_le c)) (Nat.add_le_add (Nat.mul_le_mul_left 7 surplus) (Nat.mul_le_mul_left 6 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : 43 ≤ prod := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 18 h.hspill) (Nat.mul_le_mul_left 18 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 18 h.hcap) (Nat.mul_le_mul_left 10 h.hf4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9 h.hl9) (Nat.add_le_add (Nat.mul_le_mul_left 8 (Nat.zero_le d)) (Nat.mul_le_mul_left 5 hqov))) (Nat.add_le_add (Nat.mul_le_mul_left 3 hqfinal) (Nat.add_le_add (Nat.mul_le_mul_left 7 surplus) (Nat.mul_le_mul_left 25 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : vertices ≤ 39 := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hspill) (Nat.mul_le_mul_left 4 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hcap) (Nat.mul_le_mul_left 2 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) (Nat.mul_le_mul_left 4 hqfinal))) (Nat.add_le_add hp1 (Nat.add_le_add (Nat.mul_le_mul_left 2 surplus) (Nat.mul_le_mul_left 5 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : 71 ≤ vertices := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 48 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 48 h.hspill) (Nat.mul_le_mul_left 32 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 48 h.hcap) (Nat.mul_le_mul_left 48 h.hf4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hcopyR9) (Nat.mul_le_mul_left 6 h.hvc9))) (Nat.add_le_add (Nat.mul_le_mul_left 13 (Nat.zero_le c)) (Nat.add_le_add (Nat.mul_le_mul_left 25 surplus) (Nat.mul_le_mul_left 12 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : 7 ≤ c := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hspill) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hcap) (Nat.mul_le_mul_left 16 h.hf4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.mul_le_mul_left 4 h.hcopyR9))) (Nat.add_le_add (Nat.mul_le_mul_left 8 hqov) (Nat.add_le_add (Nat.mul_le_mul_left 13 surplus) (Nat.mul_le_mul_left 27 bad)))))
      omega
  · refine ⟨?_,?_,?_,?_,?_⟩
    · apply Classical.byContradiction
      intro hn
      have bad : prod ≤ 25 := by omega
      have sum := (Nat.add_le_add hp0 bad)
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : 43 ≤ prod := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 78 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 78 h.he) (Nat.mul_le_mul_left 52 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 78 h.hreserve0) (Nat.mul_le_mul_left 39 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 78 h.hcap) (Nat.mul_le_mul_left 23 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 78 h.hI) (Nat.mul_le_mul_left 26 h.hl4)) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hl9) (Nat.mul_le_mul_left 78 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 78 hqb) (Nat.mul_le_mul_left 26 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 14 outside) (Nat.mul_le_mul_left 139 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : vertices ≤ 39 := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 24 h.he) (Nat.mul_le_mul_left 24 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hreserve1) (Nat.mul_le_mul_left 5 h.hhall9)) (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hcap) (Nat.mul_le_mul_left 11 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 44 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 7 h.hl9) (Nat.mul_le_mul_left 30 h.hphys))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 (Nat.zero_le d)) (Nat.mul_le_mul_left 24 hqb)) (Nat.add_le_add (Nat.mul_le_mul_left 24 hqfinal) (Nat.mul_le_mul_left 30 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : 71 ≤ vertices := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hc1) (Nat.mul_le_mul_left 26 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hreserve1) (Nat.mul_le_mul_left 26 h.hcap)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hgl) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hvc9) (Nat.mul_le_mul_left 26 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 53 hp0) (Nat.add_le_add (Nat.mul_le_mul_left 16 outside) (Nat.mul_le_mul_left 52 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : 7 ≤ c := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 96 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 96 h.he) (Nat.mul_le_mul_left 64 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 96 h.hreserve0) (Nat.mul_le_mul_left 48 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 96 h.hcap) (Nat.mul_le_mul_left 39 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 96 h.hI) (Nat.mul_le_mul_left 32 h.hl4)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hl9) (Nat.mul_le_mul_left 96 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 96 hqb) (Nat.mul_le_mul_left 32 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 60 outside) (Nat.mul_le_mul_left 139 bad)))))
      omega
  · refine ⟨?_,?_,?_,?_,?_⟩
    · apply Classical.byContradiction
      intro hn
      have bad : prod ≤ 25 := by omega
      have sum := (Nat.add_le_add hp0 bad)
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : 43 ≤ prod := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.he) (Nat.mul_le_mul_left 6 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.mul_le_mul_left 15 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hcap) (Nat.mul_le_mul_left 14 h.hf4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hl4) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hl9) (Nat.mul_le_mul_left 16 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 hqb) (Nat.mul_le_mul_left 10 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 11 surplus) (Nat.mul_le_mul_left 47 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : vertices ≤ 39 := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.he) (Nat.mul_le_mul_left 16 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hcap) (Nat.mul_le_mul_left 8 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 5 (Nat.zero_le c)) (Nat.mul_le_mul_left 16 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 hqb) (Nat.mul_le_mul_left 16 hqfinal)) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) (Nat.mul_le_mul_left 20 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : 71 ≤ vertices := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 90 h.hspill) (Nat.mul_le_mul_left 70 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 90 h.hcap) (Nat.mul_le_mul_left 60 h.hf4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hcopyR9) (Nat.mul_le_mul_left 44 h.hvc9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 hqov) (Nat.mul_le_mul_left 161 hp0)) (Nat.add_le_add (Nat.mul_le_mul_left 28 surplus) (Nat.mul_le_mul_left 88 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : 7 ≤ c := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 6 h.he) (Nat.mul_le_mul_left 6 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hcap) (Nat.mul_le_mul_left 4 h.hf4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.mul_le_mul_left 6 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hqov) (Nat.mul_le_mul_left 3 hp0)) (Nat.add_le_add (Nat.mul_le_mul_left 3 surplus) (Nat.mul_le_mul_left 5 bad)))))
      omega
  · refine ⟨?_,?_,?_,?_,?_⟩
    · apply Classical.byContradiction
      intro hn
      have bad : prod ≤ 25 := by omega
      have sum := (Nat.add_le_add large bad)
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : 43 ≤ prod := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 78 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 78 h.he) (Nat.mul_le_mul_left 52 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 78 h.hreserve0) (Nat.mul_le_mul_left 39 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 78 h.hcap) (Nat.mul_le_mul_left 23 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 78 h.hI) (Nat.mul_le_mul_left 26 h.hl4)) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hl9) (Nat.mul_le_mul_left 78 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 78 hqb) (Nat.mul_le_mul_left 26 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 14 outside) (Nat.mul_le_mul_left 139 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : vertices ≤ 39 := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.he) (Nat.mul_le_mul_left 4 h.hreserve0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 h.hcap)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hgl) (Nat.mul_le_mul_left 8 h.hI)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hphys) (Nat.mul_le_mul_left 4 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 hqb) (Nat.mul_le_mul_left 4 hqfinal)) (Nat.add_le_add hp1 (Nat.mul_le_mul_left 5 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : 71 ≤ vertices := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hc1) (Nat.mul_le_mul_left 26 h.hspill)) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hreserve1) (Nat.mul_le_mul_left 26 h.hcap)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hgl) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hvc9) (Nat.mul_le_mul_left 26 hqfinal))) (Nat.add_le_add (Nat.mul_le_mul_left 16 outside) (Nat.add_le_add (Nat.mul_le_mul_left 53 large) (Nat.mul_le_mul_left 52 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : 7 ≤ c := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 96 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 96 h.he) (Nat.mul_le_mul_left 64 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 96 h.hreserve0) (Nat.mul_le_mul_left 48 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 96 h.hcap) (Nat.mul_le_mul_left 39 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 96 h.hI) (Nat.mul_le_mul_left 32 h.hl4)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hl9) (Nat.mul_le_mul_left 96 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 96 hqb) (Nat.mul_le_mul_left 32 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 60 outside) (Nat.mul_le_mul_left 139 bad)))))
      omega
  · refine ⟨?_,?_,?_,?_,?_⟩
    · apply Classical.byContradiction
      intro hn
      have bad : prod ≤ 25 := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.he) (Nat.mul_le_mul_left 8 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hcap) (Nat.mul_le_mul_left 12 h.hf4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hcopyR9) (Nat.mul_le_mul_left 7 (Nat.zero_le c)))) (Nat.add_le_add (Nat.mul_le_mul_left 12 hqb) (Nat.add_le_add (Nat.mul_le_mul_left 7 surplus) (Nat.mul_le_mul_left 6 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : 43 ≤ prod := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.he) (Nat.mul_le_mul_left 6 h.hr9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.mul_le_mul_left 15 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hcap) (Nat.mul_le_mul_left 14 h.hf4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hl4) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hl9) (Nat.mul_le_mul_left 16 (Nat.zero_le d)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 hqb) (Nat.mul_le_mul_left 10 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 11 surplus) (Nat.mul_le_mul_left 47 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : vertices ≤ 39 := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.he) (Nat.mul_le_mul_left 4 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hcap) (Nat.mul_le_mul_left 2 h.hl9)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h.hphys) (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) (Nat.mul_le_mul_left 4 hqb))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 hqfinal) hp1) (Nat.add_le_add (Nat.mul_le_mul_left 2 surplus) (Nat.mul_le_mul_left 5 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : 71 ≤ vertices := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 48 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 48 h.he) (Nat.mul_le_mul_left 32 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 48 h.hcap) (Nat.mul_le_mul_left 48 h.hf4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hcopyR9) (Nat.mul_le_mul_left 6 h.hvc9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13 (Nat.zero_le c)) (Nat.mul_le_mul_left 48 hqb)) (Nat.add_le_add (Nat.mul_le_mul_left 25 surplus) (Nat.mul_le_mul_left 12 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : 7 ≤ c := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 24 h.he) (Nat.mul_le_mul_left 20 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hcap) (Nat.mul_le_mul_left 16 h.hf4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl9) (Nat.mul_le_mul_left 4 h.hcopyR9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 hqb) (Nat.mul_le_mul_left 8 hqov)) (Nat.add_le_add (Nat.mul_le_mul_left 13 surplus) (Nat.mul_le_mul_left 27 bad)))))
      omega
  · refine ⟨?_,?_,?_,?_,?_⟩
    · apply Classical.byContradiction
      intro hn
      have bad : prod ≤ 25 := by omega
      have sum := (Nat.add_le_add hp0 bad)
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : 43 ≤ prod := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 78 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hcut3) (Nat.mul_le_mul_left 78 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 52 h.hr9) (Nat.mul_le_mul_left 78 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 39 h.hreserve1) (Nat.mul_le_mul_left 78 h.hcap)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 23 h.hgl) (Nat.add_le_add (Nat.mul_le_mul_left 78 h.hI) (Nat.mul_le_mul_left 26 h.hl4))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hl9) (Nat.mul_le_mul_left 78 (Nat.zero_le d))) (Nat.add_le_add (Nat.mul_le_mul_left 14 outside) (Nat.mul_le_mul_left 139 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : vertices ≤ 39 := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hc4) (Nat.mul_le_mul_left 24 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hr9) (Nat.mul_le_mul_left 24 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hreserve1) (Nat.mul_le_mul_left 5 h.hhall)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hcap) (Nat.mul_le_mul_left 11 h.hgl)) (Nat.add_le_add (Nat.mul_le_mul_left 44 h.hI) (Nat.mul_le_mul_left 7 h.hl4))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hphys) (Nat.mul_le_mul_left 24 (Nat.zero_le d))) (Nat.add_le_add (Nat.mul_le_mul_left 24 hqa) (Nat.mul_le_mul_left 30 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : 71 ≤ vertices := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 78 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 78 h.hcut3) (Nat.mul_le_mul_left 234 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 182 h.hreserve0) (Nat.mul_le_mul_left 117 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 234 h.hcap) (Nat.mul_le_mul_left 44 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 104 h.hI) (Nat.add_le_add (Nat.mul_le_mul_left 52 h.hcopyR9) (Nat.mul_le_mul_left 156 h.hv4))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 130 h.hvc9) (Nat.mul_le_mul_left 505 hp0)) (Nat.add_le_add (Nat.mul_le_mul_left 72 outside) (Nat.mul_le_mul_left 416 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : 7 ≤ c := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 96 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hcut3) (Nat.mul_le_mul_left 96 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 64 h.hr9) (Nat.mul_le_mul_left 96 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 48 h.hreserve1) (Nat.mul_le_mul_left 96 h.hcap)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 39 h.hgl) (Nat.add_le_add (Nat.mul_le_mul_left 96 h.hI) (Nat.mul_le_mul_left 32 h.hl4))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hl9) (Nat.mul_le_mul_left 96 (Nat.zero_le d))) (Nat.add_le_add (Nat.mul_le_mul_left 60 outside) (Nat.mul_le_mul_left 139 bad)))))
      omega
  · refine ⟨?_,?_,?_,?_,?_⟩
    · apply Classical.byContradiction
      intro hn
      have bad : prod ≤ 25 := by omega
      have sum := (Nat.add_le_add hp0 bad)
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : 43 ≤ prod := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hcut3) (Nat.mul_le_mul_left 30 h.he))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hr9) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.mul_le_mul_left 15 h.hreserve1)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hcap) (Nat.add_le_add (Nat.mul_le_mul_left 14 h.hf4) (Nat.mul_le_mul_left 3 h.hl4))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hl9) (Nat.mul_le_mul_left 16 (Nat.zero_le d))) (Nat.add_le_add (Nat.mul_le_mul_left 11 surplus) (Nat.mul_le_mul_left 47 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : vertices ≤ 39 := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc4) (Nat.mul_le_mul_left 16 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hr9) (Nat.mul_le_mul_left 16 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hreserve1) (Nat.mul_le_mul_left 16 h.hcap)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hl4) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 (Nat.zero_le d)) (Nat.mul_le_mul_left 16 hqa)) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) (Nat.mul_le_mul_left 20 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : 71 ≤ vertices := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hcut3) (Nat.mul_le_mul_left 90 h.he))) (Nat.add_le_add (Nat.mul_le_mul_left 70 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 45 h.hreserve1) (Nat.mul_le_mul_left 90 h.hcap)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h.hf4) (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hm9) (Nat.mul_le_mul_left 20 h.hcopyR9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 44 h.hvc9) (Nat.mul_le_mul_left 161 hp0)) (Nat.add_le_add (Nat.mul_le_mul_left 28 surplus) (Nat.mul_le_mul_left 88 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : 7 ≤ c := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hcut3) (Nat.mul_le_mul_left 6 h.he))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 3 h.hreserve1) (Nat.mul_le_mul_left 6 h.hcap)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hf4) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hm9) (Nat.mul_le_mul_left 2 h.hl9))) (Nat.add_le_add (Nat.mul_le_mul_left 3 hp0) (Nat.add_le_add (Nat.mul_le_mul_left 3 surplus) (Nat.mul_le_mul_left 5 bad)))))
      omega
  · refine ⟨?_,?_,?_,?_,?_⟩
    · apply Classical.byContradiction
      intro hn
      have bad : prod ≤ 25 := by omega
      have sum := (Nat.add_le_add large bad)
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : 43 ≤ prod := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 78 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 26 h.hcut3) (Nat.mul_le_mul_left 78 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 52 h.hr9) (Nat.mul_le_mul_left 78 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 39 h.hreserve1) (Nat.mul_le_mul_left 78 h.hcap)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 23 h.hgl) (Nat.add_le_add (Nat.mul_le_mul_left 78 h.hI) (Nat.mul_le_mul_left 26 h.hl4))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13 h.hl9) (Nat.mul_le_mul_left 78 (Nat.zero_le d))) (Nat.add_le_add (Nat.mul_le_mul_left 14 outside) (Nat.mul_le_mul_left 139 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : vertices ≤ 39 := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hc4) (Nat.mul_le_mul_left 4 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hr9) (Nat.mul_le_mul_left 4 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hreserve1) (Nat.mul_le_mul_left 4 h.hcap)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hgl) (Nat.mul_le_mul_left 8 h.hI)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h.hl4) (Nat.mul_le_mul_left 5 h.hphys))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.zero_le d)) (Nat.mul_le_mul_left 4 hqa)) (Nat.add_le_add hp1 (Nat.mul_le_mul_left 5 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : 71 ≤ vertices := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 78 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 78 h.hcut3) (Nat.mul_le_mul_left 234 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 182 h.hreserve0) (Nat.mul_le_mul_left 117 h.hreserve1)) (Nat.add_le_add (Nat.mul_le_mul_left 234 h.hcap) (Nat.mul_le_mul_left 28 h.hgl)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 52 h.hcopyR9) (Nat.add_le_add (Nat.mul_le_mul_left 156 h.hv4) (Nat.mul_le_mul_left 130 h.hvc9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 104 hp1) (Nat.mul_le_mul_left 112 outside)) (Nat.add_le_add (Nat.mul_le_mul_left 345 large) (Nat.mul_le_mul_left 416 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : 7 ≤ c := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 96 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 32 h.hcut3) (Nat.mul_le_mul_left 96 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 64 h.hr9) (Nat.mul_le_mul_left 96 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 48 h.hreserve1) (Nat.mul_le_mul_left 96 h.hcap)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 39 h.hgl) (Nat.add_le_add (Nat.mul_le_mul_left 96 h.hI) (Nat.mul_le_mul_left 32 h.hl4))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hl9) (Nat.mul_le_mul_left 96 (Nat.zero_le d))) (Nat.add_le_add (Nat.mul_le_mul_left 60 outside) (Nat.mul_le_mul_left 139 bad)))))
      omega
  · refine ⟨?_,?_,?_,?_,?_⟩
    · apply Classical.byContradiction
      intro hn
      have bad : prod ≤ 25 := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.he) (Nat.mul_le_mul_left 8 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hcap) (Nat.mul_le_mul_left 12 h.hf4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hcopyR9) (Nat.mul_le_mul_left 7 (Nat.zero_le c)))) (Nat.add_le_add (Nat.mul_le_mul_left 12 hqa) (Nat.add_le_add (Nat.mul_le_mul_left 7 surplus) (Nat.mul_le_mul_left 6 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : 43 ≤ prod := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hcut3) (Nat.mul_le_mul_left 30 h.he))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h.hr9) (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hreserve0) (Nat.mul_le_mul_left 15 h.hreserve1)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h.hcap) (Nat.add_le_add (Nat.mul_le_mul_left 14 h.hf4) (Nat.mul_le_mul_left 3 h.hl4))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hl9) (Nat.mul_le_mul_left 16 (Nat.zero_le d))) (Nat.add_le_add (Nat.mul_le_mul_left 11 surplus) (Nat.mul_le_mul_left 47 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : vertices ≤ 39 := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hc4) (Nat.mul_le_mul_left 16 h.he))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hr9) (Nat.mul_le_mul_left 16 h.hreserve0)) (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hreserve1) (Nat.mul_le_mul_left 16 h.hcap)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hl4) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hphys) (Nat.mul_le_mul_left 5 (Nat.zero_le c)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 (Nat.zero_le d)) (Nat.mul_le_mul_left 16 hqa)) (Nat.add_le_add (Nat.mul_le_mul_left 9 surplus) (Nat.mul_le_mul_left 20 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : 71 ≤ vertices := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 48 h.hc4) (Nat.add_le_add (Nat.mul_le_mul_left 48 h.he) (Nat.mul_le_mul_left 32 h.hreserve0))) (Nat.add_le_add (Nat.mul_le_mul_left 24 h.hreserve1) (Nat.add_le_add (Nat.mul_le_mul_left 48 h.hcap) (Nat.mul_le_mul_left 48 h.hf4)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h.hm9) (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hcopyR9) (Nat.mul_le_mul_left 6 h.hvc9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13 (Nat.zero_le c)) (Nat.mul_le_mul_left 48 hqa)) (Nat.add_le_add (Nat.mul_le_mul_left 25 surplus) (Nat.mul_le_mul_left 12 bad)))))
      omega
    · apply Classical.byContradiction
      intro hn
      have bad : 7 ≤ c := by omega
      have sum := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hc1) (Nat.add_le_add (Nat.mul_le_mul_left 8 h.hcut3) (Nat.mul_le_mul_left 24 h.he))) (Nat.add_le_add (Nat.mul_le_mul_left 20 h.hreserve0) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hreserve1) (Nat.mul_le_mul_left 24 h.hcap)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h.hf4) (Nat.add_le_add (Nat.mul_le_mul_left 12 h.hm9) (Nat.mul_le_mul_left 2 h.hl9))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h.hcopyR9) (Nat.add_le_add (Nat.mul_le_mul_left 13 surplus) (Nat.mul_le_mul_left 27 bad)))))
      omega

/-- Bounds on the exact product list of any program at the new floor. -/
theorem program_ranges (p : Program) (hv : ValidMatmul4x4 p) (cap : p.cost≤449) :
    let ws := collectEssMulWedgesExact (p.inputs.zip (symbolicInputs 4)) p.ops p.outputs
    let vertices := SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd
    26≤ws.length ∧ ws.length≤42 ∧ 40≤vertices ∧ vertices≤70 := by
  obtain ⟨freq,_,_,clean,h⟩ := program_counts p hv
  have floor := (Floor449Tiers.at_floor p hv cap).1
  rw [floor] at h
  obtain ⟨a,b,c,d,_⟩ := split_ranges h
  exact ⟨a,b,c,d⟩

#print axioms program_ranges
#print axioms program_counts
#print axioms exclude_old
end Matmul4x4.Proofs.Floor449Census
