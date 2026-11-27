import Matmul4x4.Proofs.ResidentCut
import Matmul4x4.Locked.Spec
import Matmul4x4.Proofs.LoomisWhitney
import Matmul4x4.Proofs.CreationCluster
import Matmul4x4.Proofs.CutwidthM1
import Matmul4x4.Proofs.CheapForms

namespace Matmul4x4.LowerBound

open Matmul4x4.Spec
open Matmul4x4.Proofs
open Matmul4x4.Proofs.Pigeonhole
open Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra
open Matmul4x4.Proofs.SpaceTime
open Matmul4x4.Proofs.FourUse

private theorem small_tiers (c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ : Nat)
    (hc₀ : 32 ≤ c + n₀) (hc₁ : 31 ≤ c + n₁) (hc₄ : 28 ≤ c + n₄)
    (hcut : 95 ≤ 3*n₄ + m₄ + 4*q₄)
    (ht : n₀ + 2*prod + 64 ≤ t₀)
    (hproduct : n₀ + 3*prod + 32 ≤ t₀) (hcheap : 536 + 5*c ≤ 2*t₀ + 2*m₄ + 4*prod)
    (hq₁ : prod + 32 ≤ 2 * q₁)
    (hcharge : 538 + 5*c ≤ 2*t₀ + 2*m₄ + 4*prod ∨ 408 + 5*c ≤ 2*n₀ + 2*m₄ + 8*prod)
    (hcut3 : 93 ≤ 3*n₄ + m₄ + 3*q₄)
    (he : 12 ≤ e₄) (hspill : 13 ≤ e₄+q₄)
    (hoverlap : q₄ ≤ 2 → 96 ≤ 3*n₄+m₄+q₄+2*(q₄-1)) :

    let total := t₀ + (n₁ + prod + q₁) + (n₄ + m₄ + q₄ + e₄)
    338 ≤ total ∧
    (total ≤ 338 → c = 0 ∧ prod = 38 ∧ n₄ = 28 ∧
      t₀ + m₄ = 193 ∧ m₄ ≤ 15 ∧
      ((11 ≤ m₄ ∧ q₄ = 1 ∧ e₄ = 12) ∨
       (12 ≤ m₄ ∧ q₄ = 0 ∧ e₄ = 13))) := by
  dsimp only
  have hread : 1800 + 13*c ≤ 8*(t₀ + prod) + 6*m₄ := by omega
  by_cases hq : q₄ ≤ 2
  · have ho := hoverlap hq
    constructor
    · rcases hcharge with h | h <;> omega
    · intro htight
      by_cases hz : q₄ = 0
      · rcases hcharge with h | h <;> omega
      · have hqs : q₄ = 1 ∨ q₄ = 2 := by omega
        rcases hqs with hq₁eq | hq₂eq
        · subst q₄
          simp only [Nat.reduceSub, Nat.mul_zero, Nat.add_zero] at ho
          rcases hcharge with h | h
          · by_cases hp : prod ≤ 38
            · omega
            · by_cases hp' : prod = 39 <;> omega
          · omega
        · subst q₄
          simp only [Nat.reduceSub, Nat.reduceMul] at ho
          rcases hcharge with h | h <;> omega
  · constructor
    · rcases hcharge with h | h <;> omega
    · intro htight
      rcases hcharge with h | h <;> omega

/-- Essential products, their eventual low-rank reads, and the four-cell operand cover jointly bound read cost. -/
def bestLBScore : Nat := 430

/-- Programs attaining the lower bound have 38 essential products and one of
    five projected tier-four count rows. -/
theorem lower_bound_and_extremal_counts (p : Program) (hv : ValidMatmul4x4 p) :
    let m := List.zip p.inputs (symbolicInputs 4)
    let n₄ := traceNonMulQZero 4 m p.ops
    let m₄ := traceMulQZero 4 m p.ops
    let q₄ := traceCount isQNonZero 4 m p.ops
    let e₄ := exitReadsAbove 4 p
    p.cost ≥ bestLBScore ∧
    (p.cost ≤ bestLBScore →
      (collectEssMulWedgesExact m p.ops p.outputs).length = 38 ∧ n₄ = 28 ∧
      opsReadsAbove 0 p + m₄ = 193 ∧ m₄ ≤ 15 ∧
      ((11 ≤ m₄ ∧ q₄ = 1 ∧ e₄ = 12) ∨ (12 ≤ m₄ ∧ q₄ = 0 ∧ e₄ = 13))) := by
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
  have hsplit25 := opsReadsAbove_eq_two_split 25 p.ops hrun
  have hqz_sp0 := traceQZero_eq_nonMul_add_mul 0 p.ops initMem
  have hqz_sp1 := traceQZero_eq_nonMul_add_mul 1 p.ops initMem
  have hqz_sp4 := traceQZero_eq_nonMul_add_mul 4 p.ops initMem
  obtain ⟨hm0, hm1⟩ := traceMulQZero_0_and_1_ge_ess p.ops initMem finalMem 0 opsCost p.outputs hrun
    (fun a v hm => (initMem_validDeg_and_qZero p.inputs a v hm).1)
  have hqz25 := traceQZeroAbove_ge_sub 25 p hrun hcol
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
  obtain ⟨hcheap, hcharge⟩ := CheapForms.cheap_reads_exact 4 p hrun hcol frequent hnd hfreq
  have hcut := LoomisWhitney.lw_tier4_a4_ge_95 p hlen_in hpos_in hnd_in hrun hcol
  let prod := (collectEssMulWedgesExact initMem p.ops p.outputs).length
  have hsub := (ExactProducts.sublist p.ops initMem p.outputs).length_le
  have hjoint := joint_quadratic_reads p hrun hcol
  have hread₀ : traceNonMulQZero 0 initMem p.ops + 2 * prod + 64 ≤ opsReadsAbove 0 p := by
    unfold opsReadsAbove
    dsimp only [prod, initMem] at *
    omega
  have hlive := traceLowQAbove_0_ge_essential_products p hrun hcol
  have hh := (creation_hierarchy_bounds (buildCreations initMem [] p.ops) hvlog hcout_in_recs).2
  have hproduct : traceNonMulQZero 0 initMem p.ops + 3 * prod + 32 ≤ opsReadsAbove 0 p := by
    unfold opsReadsAbove
    dsimp only [prod, initMem] at *
    omega
  have hcover : 536 + 5 * frequent.length ≤ 2 * opsReadsAbove 0 p +
      2 * traceMulQZero 4 initMem p.ops + 4 * prod := by
    dsimp only [prod, initMem] at *
    omega
  have hcharged : 538 + 5 * frequent.length ≤ 2 * opsReadsAbove 0 p +
      2 * traceMulQZero 4 initMem p.ops + 4 * prod ∨
      408 + 5 * frequent.length ≤ 2 * traceNonMulQZero 0 initMem p.ops +
        2 * traceMulQZero 4 initMem p.ops + 8 * prod := by
    dsimp only [prod, initMem] at *
    rcases hcharge with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hcut3 := LoomisWhitney.lw_tier4_a3_ge_93 p hlen_in hpos_in hnd_in hrun hcol
  have hspill := ResidentCut.exit_or_spill p hrun hcol
  have hoverlap := ResidentCut.overlap_small p hlen_in hpos_in hnd_in hrun hcol
  have hsmall := small_tiers _ _ _ _ _ _ _ _ _ _ (htouched 0) (htouched 1)
    (htouched 4) hcut hread₀ hproduct hcover hjoint hcharged hcut3 hexit4 hspill hoverlap
  obtain ⟨hfloor, hrows⟩ := hsmall
  unfold opsReadsAbove at hfloor hrows htier hcw9 hcw16
  unfold bestLBScore
  dsimp only [prod, initMem] at *
  constructor
  · omega
  · intro hcap
    obtain ⟨_, hprod, hn, ht, hm, hq⟩ := hrows (by omega)
    exact ⟨hprod, hn, ht, hm, hq⟩

theorem matmul_4x4_lower_bound (p : Program) (hv : ValidMatmul4x4 p) :
    p.cost ≥ bestLBScore :=
  (lower_bound_and_extremal_counts p hv).1

end Matmul4x4.LowerBound
