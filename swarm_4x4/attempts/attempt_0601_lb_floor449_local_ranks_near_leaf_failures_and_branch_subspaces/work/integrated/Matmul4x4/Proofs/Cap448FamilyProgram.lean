import Matmul4x4.Proofs.Cap448FamilyCounts
import Matmul4x4.Proofs.MixedSupply
import Matmul4x4.Proofs.SmallProductTierCovers
import Matmul4x4.Proofs.RankLossResult
import Matmul4x4.Proofs.TwoFinalCuts
import Matmul4x4.Proofs.QuadraticReserve
import Matmul4x4.Proofs.FirstSpill
import Matmul4x4.Proofs.CleanBasis
import Matmul4x4.Proofs.OperandMixing
import Matmul4x4.Proofs.ResidentCut
import Matmul4x4.Locked.Spec
import Matmul4x4.Proofs.LoomisWhitney
import Matmul4x4.Proofs.CreationCluster
import Matmul4x4.Proofs.CutwidthM1
import Matmul4x4.Proofs.CheapForms

namespace Matmul4x4.Proofs.Cap448FamilyProgram

open Classical
open Matmul4x4.Spec
open Matmul4x4.Proofs
open Matmul4x4.Proofs.Pigeonhole
open Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra
open Matmul4x4.Proofs.SpaceTime
open Matmul4x4.Proofs.FourUse

def Removed (p c d : Nat) : Prop :=
  (p = 36 ∧ c = 0 ∧ d = 51) ∨ (p = 36 ∧ c = 1 ∧ d = 52) ∨
  (p = 40 ∧ c = 2 ∧ d = 44)

instance (p c d : Nat) : Decidable (Removed p c d) := by
  unfold Removed
  infer_instance

private theorem arrival_refutes (c n₀ n₁ n₄ m q t p q₁ e r d H D clean mix : Nat)
    (touch1 : 31 ≤ c+n₁) (touch4 : 28 ≤ c+n₄)
    (exit4 : 12 ≤ e) (spill : 13 ≤ q+e)
    (reserve0 : n₀+3*p+d+32 ≤ t) (reserve1 : p+2*d+32 ≤ 2*q₁)
    (cap : n₁+n₄+m+q+t+p+q₁+e+r ≤ 387)
    (incidence : c+(c+3)/4+120 ≤ H)
    (hall9 : 2*H+76 ≤ 3*c+2*n₀+4*p+2*r+2*d)
    (cover4 : D ≤ n₁+m+d+4) (cover9 : D+22 ≤ c+n₁+r+d)
    (combined9 : 2*D ≤ c+n₀+r+2*d+10)
    (overlap : q ≤ 2 → 96 ≤ 3*n₄+m+q+2*(q-1))
    (finals : q ≤ 2 → TwoFinalCuts.loss q ≤ n₄+m)
    (visibility : (p ≤ 38 ∨ 4*p < 152+3*clean+(clean+3)/4) →
      485+5*clean ≤ 4*D+8*p)
    (raw : 32+2*D+mix ≤ clean+2*(4+m+n₀+d))
    (mask : 32+2*D+mix ≤ clean+2*(4+m+n₀+(2^mix-1))) :
    ¬ Removed p c D := by
  intro gone
  rcases gone with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · have vis := visibility (Or.inl (by decide))
    have mixBound : mix ≤ 1 := by omega
    have cases : mix = 0 ∨ mix = 1 := by omega
    rcases cases with rfl | rfl <;> simp at mask <;> omega
  · have vis := visibility (Or.inl (by decide))
    have mixBound : mix ≤ 2 := by omega
    have cases : mix = 0 ∨ mix = 1 ∨ mix = 2 := by omega
    rcases cases with rfl | rfl | rfl <;> simp at mask <;> omega
  · have cl : clean ≤ 2 := by
      apply Classical.byContradiction
      intro high
      have vis := visibility (Or.inr (by omega))
      omega
    have cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ 3 ≤ q := by omega
    rcases cases with rfl | rfl | rfl | many
    · have fin := finals (by decide)
      have ov := overlap (by decide)
      simp [TwoFinalCuts.loss] at fin
      omega
    · have fin := finals (by decide)
      have ov := overlap (by decide)
      simp [TwoFinalCuts.loss] at fin
      omega
    · have fin := finals (by decide)
      have ov := overlap (by decide)
      simp [TwoFinalCuts.loss] at fin
      omega
    · omega

/-- The surviving product and direction counts leave insufficient read supply
for a disjoint component ledger. The inequality uses the same exact products,
cancellation reads and pure arrivals as the program census. -/
def ResidualSupply (p : Program) (prod directions : Nat) : Prop :=
  let mem := List.zip p.inputs (symbolicInputs 4)
  let supply := 4 + traceMulQZero 4 mem p.ops + traceNonMulQZero 0 mem p.ops
  ((prod = 37 ∧ directions = 48) ∨ (prod = 38 ∧ directions = 46)) →
    (opsReadsAbove 16 p + exitReadsAbove 16 p ≤ 20) ∧
    (∀ clean : Nat, 485 + 5*clean ≤ 4*directions + 8*prod →
      6*(32+directions) > 6*(supply+cancellationReads mem p.ops)+2*clean+2*prod)

private theorem residual_arithmetic (n₀ n₁ n₄ m q t p q₁ e r d D : Nat)
    (touch4 : 28 ≤ n₄) (spill : 13 ≤ q+e)
    (reserve0 : n₀+3*p+d+32 ≤ t) (reserve1 : p+2*d+32 ≤ 2*q₁)
    (cap : n₁+n₄+m+q+t+p+q₁+e+r ≤ 387)
    (cover9 : D+22 ≤ n₁+r+d)
    (small : (p = 37 ∧ D = 48) ∨ (p = 38 ∧ D = 46))
    (clean : Nat) (vis : 485+5*clean ≤ 4*D+8*p) :
    6*(32+D) > 6*(4+m+n₀+d)+2*clean+2*p := by
  rcases small with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private theorem residual_tier16 (n₀ n₁ n₄ m q t p q₁ e r d D clean mix : Nat)
    (touch1 : 31 ≤ n₁) (touch4 : 28 ≤ n₄) (exit4 : 12 ≤ e)
    (reserve0 : n₀+3*p+d+32 ≤ t) (reserve1 : p+2*d+32 ≤ 2*q₁)
    (cover9 : D+22 ≤ n₁+r+d) (combined9 : 2*D ≤ n₀+r+2*d+10)
    (finals : q ≤ 2 → TwoFinalCuts.loss q ≤ n₄+m)
    (small : (p = 37 ∧ D = 48) ∨ (p = 38 ∧ D = 46))
    (vis : 485+5*clean ≤ 4*D+8*p)
    (raw : 32+2*D+mix ≤ clean+2*(4+m+n₀+d)) :
    387 ≤ n₁+n₄+m+q+t+p+q₁+e+r := by
  rcases small with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (rcases (show q=0 ∨ q=1 ∨ q=2 ∨ 3≤q by omega) with h | h | h | h
     · subst q; have bound := finals (by decide); simp [TwoFinalCuts.loss] at bound; omega
     · subst q; have bound := finals (by decide); simp [TwoFinalCuts.loss] at bound; omega
     · subst q; have bound := finals (by decide); simp [TwoFinalCuts.loss] at bound; omega
     · omega)

/-- The unreserved operand and exit reads in the four cheapest tiers. -/
def shallow (p : Program) : Nat :=
  opsReadsAbove 0 p + opsReadsAbove 1 p + opsReadsAbove 4 p +
    exitReadsAbove 4 p + opsReadsAbove 9 p + exitReadsAbove 9 p

theorem shallow_of_cost (p : Program) (hv : ValidMatmul4x4 p) (cost : p.cost≤448) :
    shallow p≤387 := by
  obtain ⟨hlen,hpos,hnd,_,_,run,col⟩ := unpack_valid p hv
  obtain ⟨nout,outpos,outnd⟩ := noDup_outputs_of_valid col
  have full := cost_ge_tier_sum p (runOps_srcs_pos p.ops run) outpos
  have e0 := countGt_ge_sub 0 p.outputs outpos outnd
  have e1 := countGt_ge_sub 1 p.outputs outpos outnd
  have b16 := CutwidthM1.cutwidth_tier16_ge_20 p hlen hnd run col
  have b25 := RankLossResult.rank_loss_reads p hv 25
  unfold shallow
  unfold exitReadsAbove at full b16 b25 ⊢
  omega

/-- Every program at cost at most 448 has one of eighteen physical endpoint profiles.
The product list and its distinct endpoint count belong to the given program. -/
theorem families_of_shallow (p : Program) (hv : ValidMatmul4x4 p) (budget : shallow p ≤ 387) :
    let ws := collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs
    ∃ freq : List LinVec, freq.Nodup ∧
      (∀ e ∈ freq, 4 ≤ (ws.filter (fun w : LinVec × LinVec => decide (w.1=e ∨ w.2=e))).length) ∧
      Cap448FamilyCounts.Family ws.length freq.length (SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd) ∧
      ¬ Removed ws.length freq.length (SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd) ∧
      (p.cost≤448 → freq.length = 0 → ResidualSupply p ws.length
        (SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd)) := by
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
       traceCount isQNonZero 4 initMem p.ops + exitReadsAbove 4 p) + r₉ ≤ 387 := by
    dsimp only [prod, initMem, r₉] at *
    unfold shallow at budget
    unfold opsReadsAbove at budget hcw9 hcw16 hspill25 htier ⊢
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
  refine ⟨frequent,hnd,hfreq,?_,?_,?_⟩
  · apply Cap448FamilyCounts.classify frequent.length (traceNonMulQZero 0 initMem p.ops)
      (traceNonMulQZero 1 initMem p.ops) (traceNonMulQZero 4 initMem p.ops)
      (traceMulQZero 4 initMem p.ops) (traceCount isQNonZero 4 initMem p.ops) (opsReadsAbove 0 p)
      prod (traceCount isQNonZero 1 initMem p.ops) (exitReadsAbove 4 p) r₉ cancels H G vertices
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
  · obtain ⟨clean, _, vis, mask, raw⟩ := MixedSupply.program_budget 4 p hv
    apply arrival_refutes frequent.length (traceNonMulQZero 0 initMem p.ops)
      (traceNonMulQZero 1 initMem p.ops) (traceNonMulQZero 4 initMem p.ops)
      (traceMulQZero 4 initMem p.ops) (traceCount isQNonZero 4 initMem p.ops)
      (opsReadsAbove 0 p) prod (traceCount isQNonZero 1 initMem p.ops)
      (exitReadsAbove 4 p) r₉ cancels H vertices clean (MixedSupply.mixed initMem p.ops)
    · exact htouched 1
    · exact htouched 4
    · exact hexit4
    · dsimp only [initMem] at *; omega
    · omega
    · dsimp only [prod, cancels, initMem] at hreserve ⊢; omega
    · omega
    · exact hI
    · dsimp only [prod, cancels, initMem, H, r₉] at hhallS9 hbudget9 ⊢; omega
    · dsimp only [initMem,cancels] at bound4 ⊢; omega
    · dsimp only [initMem,cancels,r₉] at hbudget9 bound9 ⊢; omega
    · dsimp only [initMem,cancels,r₉] at hbudget9 both ⊢; omega
    · exact hoverlap
    · exact htwo
    · exact vis
    · exact raw
    · exact mask

  · intro cost zero
    dsimp only [ResidualSupply]
    intro family
    change (prod = 37 ∧ vertices = 48) ∨ (prod = 38 ∧ vertices = 46) at family
    have touch1 : 31 ≤ traceNonMulQZero 1 initMem p.ops := by
      have h := htouched 1
      change 31 ≤ frequent.length + traceNonMulQZero 1 initMem p.ops at h
      omega
    have touch4 : 28 ≤ traceNonMulQZero 4 initMem p.ops := by
      have h := htouched 4
      change 28 ≤ frequent.length + traceNonMulQZero 4 initMem p.ops at h
      omega
    constructor
    · obtain ⟨clean, _, vis, _, raw⟩ := MixedSupply.program_budget 4 p hv
      have small : prod ≤ 38 := by rcases family with ⟨hp,_⟩ | ⟨hp,_⟩ <;> omega
      have strong := vis (Or.inl small)
      have lo := residual_tier16 (traceNonMulQZero 0 initMem p.ops)
        (traceNonMulQZero 1 initMem p.ops) (traceNonMulQZero 4 initMem p.ops)
        (traceMulQZero 4 initMem p.ops) (traceCount isQNonZero 4 initMem p.ops)
        (opsReadsAbove 0 p) prod (traceCount isQNonZero 1 initMem p.ops)
        (exitReadsAbove 4 p) r₉ cancels vertices clean (MixedSupply.mixed initMem p.ops)
        touch1 touch4 hexit4 (by omega)
        (by dsimp only [prod,cancels,initMem] at hreserve ⊢; omega)
        (by dsimp only [initMem,cancels,r₉] at hbudget9 bound9 ⊢; omega)
        (by dsimp only [initMem,cancels,r₉] at hbudget9 both ⊢; omega)
        htwo family strong raw
      dsimp only [prod, initMem, r₉] at *
      unfold opsReadsAbove at lo hspill25 htier ⊢
      omega
    · intro clean vis
      apply residual_arithmetic (traceNonMulQZero 0 initMem p.ops)
        (traceNonMulQZero 1 initMem p.ops) (traceNonMulQZero 4 initMem p.ops)
        (traceMulQZero 4 initMem p.ops) (traceCount isQNonZero 4 initMem p.ops)
        (opsReadsAbove 0 p) prod (traceCount isQNonZero 1 initMem p.ops)
        (exitReadsAbove 4 p) r₉ cancels vertices _ _ _ _ _ _ family clean vis
      · exact touch4
      · dsimp only [initMem] at *
        omega
      · omega
      · dsimp only [prod, cancels, initMem] at hreserve ⊢
        omega
      · omega
      · dsimp only [initMem,cancels,r₉] at hbudget9 bound9 ⊢
        omega

theorem program_families_with_supply (p : Program) (hv : ValidMatmul4x4 p) (cost : p.cost ≤ 448) :
    let ws := collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs
    ∃ freq : List LinVec, freq.Nodup ∧
      (∀ e ∈ freq, 4 ≤ (ws.filter (fun w : LinVec × LinVec => decide (w.1=e ∨ w.2=e))).length) ∧
      Cap448FamilyCounts.Family ws.length freq.length (SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd) ∧
      ¬ Removed ws.length freq.length (SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd) ∧
      (freq.length = 0 → ResidualSupply p ws.length
        (SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd)) := by
  obtain ⟨f,nd,degree,family,kept,supply⟩ := families_of_shallow p hv (shallow_of_cost p hv cost)
  exact ⟨f,nd,degree,family,kept,supply cost⟩

theorem program_families (p : Program) (hv : ValidMatmul4x4 p) (cost : p.cost ≤ 448) :
    let ws := collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs
    ∃ freq : List LinVec, freq.Nodup ∧
      (∀ e ∈ freq, 4 ≤ (ws.filter (fun w : LinVec × LinVec => decide (w.1=e ∨ w.2=e))).length) ∧
      Cap448FamilyCounts.Family ws.length freq.length (SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd) ∧
      ¬ Removed ws.length freq.length (SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd) := by
  obtain ⟨freq, nd, degree, family, removed, _⟩ := program_families_with_supply p hv cost
  exact ⟨freq, nd, degree, family, removed⟩

end Matmul4x4.Proofs.Cap448FamilyProgram
