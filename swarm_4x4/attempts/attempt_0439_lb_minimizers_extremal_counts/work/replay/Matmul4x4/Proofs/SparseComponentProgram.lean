import Matmul4x4.Proofs.FiveFamilyProgram
import Matmul4x4.Proofs.SparseComponentCounts

namespace Matmul4x4.Proofs.SparseComponentProgram

open Classical Matmul4x4.Spec Algebra Pigeonhole TierDecomp SpaceTime FourUse

/-- Connect the component budget to the physical counters in the cost theorem. -/
theorem cost_of_component (p : Program) (hv : ValidMatmul4x4 p)
    (component :
      let init := List.zip p.inputs (symbolicInputs 4)
      let ws := collectEssMulWedgesExact init p.ops p.outputs
      1920 + 22*SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd ≤
        30*(4+traceMulQZero 4 init p.ops+traceNonMulQZero 0 init p.ops+
          cancellationReads init p.ops)+26*ws.length) : 449 ≤ p.cost := by
  by_contra impossible
  have cost : p.cost ≤ 448 := by omega
  obtain ⟨hlen, hpos, hnd, final, opsCost, run, outputs⟩ := unpack_valid p hv
  let init := List.zip p.inputs (symbolicInputs 4)
  let ws := collectEssMulWedgesExact init p.ops p.outputs
  let prod := ws.length
  let D := SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd
  let r := opsReadsAbove 9 p + exitReadsAbove 9 p
  let d := cancellationReads init p.ops
  let n₀ := traceNonMulQZero 0 init p.ops
  let n₁ := traceNonMulQZero 1 init p.ops
  let n₄ := traceNonMulQZero 4 init p.ops
  let m := traceMulQZero 4 init p.ops
  let q := traceCount isQNonZero 4 init p.ops
  let q₁ := traceCount isQNonZero 1 init p.ops
  let e := exitReadsAbove 4 p
  let t := opsReadsAbove 0 p
  obtain ⟨freq, distinct, touch, use⟩ :=
    UntouchedRank.missed_directions_exact p hlen hpos hnd run outputs
  let c := freq.length
  let H := SmallProductTierCovers.incidence c prod
  let g := (c+3)/4
  have hcost := cost_ge_tier_sum p (runOps_srcs_pos p.ops run) (noDup_outputs_of_valid outputs).2.1
  obtain ⟨_, outPos, outNodup⟩ := noDup_outputs_of_valid outputs
  have he0 : exitReadsAbove 0 p ≥ 16 := by
    have h := countGt_ge_sub 0 p.outputs outPos outNodup
    unfold exitReadsAbove; omega
  have he1 : exitReadsAbove 1 p ≥ 15 := by
    have h := countGt_ge_sub 1 p.outputs outPos outNodup
    unfold exitReadsAbove; omega
  have he4 : 12 ≤ e := by
    have h := countGt_ge_sub 4 p.outputs outPos outNodup
    unfold e exitReadsAbove; omega
  have hcw16 := CutwidthM1.cutwidth_tier16_ge_20 p hlen hnd run outputs
  have hspill25 : 10 ≤ opsReadsAbove 25 p + exitReadsAbove 25 p :=
    RankLossResult.rank_loss_reads p hv 25
  have hsplit0 := opsReadsAbove_eq_two_split 0 p.ops run
  have hsplit1 := opsReadsAbove_eq_two_split 1 p.ops run
  have hsplit4 := opsReadsAbove_eq_two_split 4 p.ops run
  have hsplit9 := opsReadsAbove_eq_two_split 9 p.ops run
  have hqz0 := traceQZero_eq_nonMul_add_mul 0 p.ops init
  have hqz1 := traceQZero_eq_nonMul_add_mul 1 p.ops init
  have hqz4 := traceQZero_eq_nonMul_add_mul 4 p.ops init
  have hqz9 := traceQZero_eq_nonMul_add_mul 9 p.ops init
  have validDegree : ∀ a v, memGet init a = some v → ValidDeg v :=
    fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1
  obtain ⟨_, hm1⟩ := traceMulQZero_0_and_1_ge_ess p.ops init final 0 opsCost p.outputs run validDegree
  have sublist := (ExactProducts.sublist p.ops init p.outputs).length_le
  have reserve := joint_quadratic_reads_reserved p run outputs
  have spill := ResidentCut.exit_or_spill p run outputs
  have spill9 := ResidentCut.exit_or_spill_at 9 (by decide) p run outputs
  have reserve0 := QuadraticReserve.reserve p run outputs
  have touch9 := touch 9
  have budget9 : 31 + traceMulQZero 9 init p.ops ≤ c + r := by
    unfold opsReadsAbove at *
    dsimp only [c, init, r] at *
    omega
  have hevents (hq : q ≤ 2) : TwoFinalCuts.loss q ≤ n₄+m := by
    have h := TwoFinalCuts.small_quadratic_budget p hlen hnd run outputs hq
    exact hqz4 ▸ h
  obtain ⟨_, _, hall9⟩ :=
    SmallProductTierCovers.at_tier 9 (by decide) p hlen run outputs freq distinct use
  have arrival4 := (SmallProductTierCovers.creation_reserve 4 p hlen run outputs freq distinct use).2.2
  obtain ⟨near, cover, nearBound⟩ := CopyCharge.paired_cover 9 (by decide) p run
  have nearD := SaturatedLeafRows.distinct_le_cover ws Prod.fst Prod.snd near cover
  obtain ⟨ks, hks, hcov⟩ := SaturatedLeafRows.distinct_cover ws Prod.fst Prod.snd
  have hphys := SmallProductTierCovers.cover_incidence SmallProductTierCovers.stronger ws ks freq
    (ExactProducts.spans_outputs p run outputs) hcov distinct use
  apply SparseComponentCounts.impossible c n₀ n₁ n₄ m q t prod q₁ e r d H g D
  · exact touch 1
  · exact touch 4
  · exact he4
  · dsimp only [q, e, init] at *; omega
  · unfold opsReadsAbove at *
    dsimp only [n₀, prod, ws, d, init] at *
    omega
  · dsimp only [prod, ws, d, q₁, init] at *
    omega
  · unfold opsReadsAbove at *
    dsimp only [n₁, n₄, m, q, t, prod, ws, q₁, e, r, init] at *
    omega
  · dsimp only [g]; omega
  · dsimp only [H, g, SmallProductTierCovers.incidence, StrictTierCovers.incidence]
    omega
  · dsimp only [H, c, n₀, prod, ws, r, d, init] at *
    omega
  · dsimp only [H, c, prod, ws, D] at *
    omega
  · dsimp only [c, n₁, init, r, d, D] at *
    omega
  · exact hevents
  · dsimp only [H, c, m, t, prod, ws, n₀, init] at *
    rcases arrival4 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · by_cases vis : prod ≤ 38 ∨ 4*prod < 152+3*c+(c+3)/4
    · apply Or.inr
      have hl : 122+c+c/4 ≤ H := by
        unfold H SmallProductTierCovers.incidence
        rw [ite_eq_left vis]
        exact Nat.le_max_right _ _
      omega
    · exact Or.inl ⟨by dsimp only [g]; omega, by omega⟩
  · exact component

end Matmul4x4.Proofs.SparseComponentProgram
