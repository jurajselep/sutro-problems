import Matmul4x4.Proofs.CleanBasis
import Matmul4x4.Proofs.OperandMixing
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
open Matmul4x4.Proofs.LoomisWhitney (unwrittenOutIdxs)

set_option maxHeartbeats 8000000 in
private theorem small_tiers (c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ r₉ : Nat)
    (hc₀ : 32 ≤ c + n₀) (hc₁ : 31 ≤ c + n₁) (hc₄ : 28 ≤ c + n₄)
    (ht : n₀ + 2*prod + 64 ≤ t₀)
    (hproduct : n₀ + 3*prod + 32 ≤ t₀) (hcheap : 536 + 5*c ≤ 2*t₀ + 2*m₄ + 4*prod)
    (hq₁ : prod + 32 ≤ 2 * q₁)
    (hcharge : 538 + 5*c ≤ 2*t₀ + 2*m₄ + 4*prod ∨ 408 + 5*c ≤ 2*n₀ + 2*m₄ + 8*prod)
    (hpaired : 528 + 5*c ≤ 4*(n₁ + m₄ + q₁) + 6*prod)
    (hcut3 : 93 ≤ 3*n₄ + m₄ + 3*q₄)
    (he : 12 ≤ e₄) (hspill : 13 ≤ e₄+q₄)
    (hoverlap : q₄ ≤ 2 → 96 ≤ 3*n₄+m₄+2*q₄)
    (hmix : 196 ≤ t₀ + m₄) (hr₉ : 34 ≤ r₉)
    (hcopy₄ : 656+3*c ≤ 2*t₀+2*n₀+4*m₄+4*prod)
    (hcopy₉ : 756 ≤ 2*t₀+2*n₀+4*r₉+c+4*prod)
    (hcharge₉ : 588 + 3*c ≤ 2*t₀ + 2*r₉ + 4*prod ∨
      522 + 3*c ≤ 2*t₀ + 2*r₉ + 2*prod) :

    378 ≤ t₀ + (n₁ + prod + q₁) + (n₄ + m₄ + q₄ + e₄) + r₉ := by
  have hread : 1800 + 13*c ≤ 8*(t₀ + prod) + 6*m₄ := by omega
  by_cases hq : q₄ ≤ 2
  · have ho := hoverlap hq
    rcases hcharge with h | h <;> rcases hcharge₉ with h9 | h9 <;> grind
  · rcases hcharge with h | h <;> rcases hcharge₉ with h9 | h9 <;> grind

set_option maxHeartbeats 8000000 in
private theorem residency_rows (c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ r₉ : Nat)
    (hc₀ : 32 ≤ c + n₀) (hc₁ : 31 ≤ c + n₁) (hc₄ : 28 ≤ c + n₄)
    (ht : n₀ + 2*prod + 64 ≤ t₀)
    (hproduct : n₀ + 3*prod + 32 ≤ t₀) (hcheap : 536 + 5*c ≤ 2*t₀ + 2*m₄ + 4*prod)
    (hq₁ : prod + 32 ≤ 2 * q₁)
    (hcharge : 538 + 5*c ≤ 2*t₀ + 2*m₄ + 4*prod ∨ 408 + 5*c ≤ 2*n₀ + 2*m₄ + 8*prod)
    (hpaired : 528 + 5*c ≤ 4*(n₁ + m₄ + q₁) + 6*prod)
    (hcut3 : 93 ≤ 3*n₄ + m₄ + 3*q₄)
    (he : 12 ≤ e₄) (hspill : 13 ≤ e₄+q₄)
    (hoverlap : q₄ ≤ 2 → 96 ≤ 3*n₄+m₄+q₄+2*(q₄-1))
    (hmix : 196 ≤ t₀ + m₄) (hr₉ : 34 ≤ r₉)
    (hcopy₄ : 656+3*c ≤ 2*t₀+2*n₀+4*m₄+4*prod)
    (hcopy₉ : 756 ≤ 2*t₀+2*n₀+4*r₉+c+4*prod)
    (hcharge₉ : 588 + 3*c ≤ 2*t₀ + 2*r₉ + 4*prod ∨
      522 + 3*c ≤ 2*t₀ + 2*r₉ + 2*prod)
    (hcap : t₀ + (n₁ + prod + q₁) + (n₄ + m₄ + q₄ + e₄) + r₉ ≤ 378) :
    (n₄, m₄, q₄, e₄) = (28,11,1,12) ∨
    (n₄, m₄, q₄, e₄) = (28,12,0,13) ∨
    (n₄, m₄, q₄, e₄) = (28,12,1,12) ∨
    (n₄, m₄, q₄, e₄) = (28,13,0,13) ∨
    (n₄, m₄, q₄, e₄) = (28,13,1,12) := by
  have hread : 1800 + 13*c ≤ 8*(t₀ + prod) + 6*m₄ := by omega
  have hqCase : q₄ = 0 ∨ q₄ = 1 ∨ q₄ = 2 ∨ 3 ≤ q₄ := by omega
  simp only [Prod.mk.injEq]
  rcases hcharge with h | h <;> rcases hcharge₉ with h9 | h9 <;>
    rcases hqCase with rfl | rfl | rfl | hq
  all_goals
    first
    | have ho := hoverlap (by decide)
      simp at ho
      grind (liaSteps := 200000) (splits := 20) -mbtc
    | grind (liaSteps := 200000) (splits := 20) -mbtc

/-- Essential products, their eventual low-rank reads, and the four- and nine-cell operand covers jointly bound read cost. -/
def bestLBScore : Nat := 436

private theorem lower_bound_and_rows (p : Program) (hv : ValidMatmul4x4 p) :
    let init := List.zip p.inputs (symbolicInputs 4)
    let n := traceNonMulQZero 4 init p.ops
    let m := traceMulQZero 4 init p.ops
    let q := traceCount isQNonZero 4 init p.ops
    let e := exitReadsAbove 4 p
    bestLBScore ≤ p.cost ∧ (p.cost ≤ 436 →
      (n,m,q,e) = (28,11,1,12) ∨ (n,m,q,e) = (28,12,0,13) ∨
      (n,m,q,e) = (28,12,1,12) ∨ (n,m,q,e) = (28,13,0,13) ∨
      (n,m,q,e) = (28,13,1,12)) := by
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
  obtain ⟨pairCover, hpairCover, hpairCost⟩ := CopyCharge.paired_cover 4 (by decide) p hrun
  have hpairInc := FreshForms.frequent_operand_cover _ pairCover frequent
    (ExactProducts.spans_outputs p hrun hcol) hpairCover hnd hfreq
  have hreserve := joint_quadratic_reads_reserved p hrun hcol
  have hapaired : 528 + 5 * frequent.length ≤
      4 * (traceNonMulQZero 1 initMem p.ops + traceMulQZero 4 initMem p.ops +
        traceCount isQNonZero 1 initMem p.ops) + 6 * prod := by
    dsimp only [prod, initMem] at hpairCost hpairInc hreserve ⊢
    omega
  have hcut3 := LoomisWhitney.lw_tier4_a3_ge_93 p hlen_in hpos_in hnd_in hrun hcol
  have hspill := ResidentCut.exit_or_spill p hrun hcol
  have hsharp := ResidentCut.overlap_small p hlen_in hpos_in hnd_in hrun hcol
  have hoverlap (hq : traceCount isQNonZero 4 initMem p.ops ≤ 2) :
      96 ≤ 3 * traceNonMulQZero 4 initMem p.ops + traceMulQZero 4 initMem p.ops +
        2 * traceCount isQNonZero 4 initMem p.ops := by
    have h := hsharp hq
    dsimp only [initMem] at *
    omega
  -- The nine-cell tier has at least 23 − c nonmultiplication reads and
  -- seven exit reads, leaving only its remaining budget for product operands.
  have hexit9 : 7 ≤ exitReadsAbove 9 p := by
    have h := countGt_ge_sub 9 p.outputs hout_pos hnd_out
    unfold exitReadsAbove
    omega
  have hsplit9 := opsReadsAbove_eq_two_split 9 p.ops hrun
  have hqz_sp9 := traceQZero_eq_nonMul_add_mul 9 p.ops initMem
  have hbudget9 : 30 + traceMulQZero 9 initMem p.ops ≤
      frequent.length + (opsReadsAbove 9 p + exitReadsAbove 9 p) := by
    have htouch9 := htouched 9
    unfold opsReadsAbove
    dsimp only [initMem] at *
    omega
  let r₉ := opsReadsAbove 9 p + exitReadsAbove 9 p
  have hcharged9 : 588 + 3 * frequent.length ≤ 2 * opsReadsAbove 0 p + 2 * r₉ + 4 * prod ∨
      522 + 3 * frequent.length ≤ 2 * opsReadsAbove 0 p + 2 * r₉ + 2 * prod := by
    have hcharge9 := (CheapForms.cheap_reads_exact 9 p hrun hcol frequent hnd hfreq).2
    dsimp only [prod, initMem, r₉] at hcharge9 hbudget9 hproduct hrecs_32 ⊢
    rcases hcharge9 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hmix0 := OperandMixing.reads 4 p hlen_in hrun hcol
  change 544 + 8 * (buildCreations initMem [] p.ops).length ≤
    4 * (opsReadsAbove 0 p + traceMulQZero 4 initMem p.ops + 4) at hmix0
  have hmix : 196 ≤ opsReadsAbove 0 p + traceMulQZero 4 initMem p.ops := by
    omega
  have hc4 := CleanBasis.tier 4 p hlen_in hrun hcol frequent hnd hfreq
  have hc9 := CleanBasis.tier 9 p hlen_in hrun hcol frequent hnd hfreq
  have hcopy4 : 656 + 3*frequent.length ≤ 2*opsReadsAbove 0 p +
        2*traceNonMulQZero 0 initMem p.ops + 4*traceMulQZero 4 initMem p.ops + 4*prod := by
    dsimp only [prod, initMem] at hc4 hrecs_32 ⊢
    omega
  have hcopy9 : 756 ≤ 2*opsReadsAbove 0 p + 2*traceNonMulQZero 0 initMem p.ops
        + 4*r₉ + frequent.length + 4*prod := by
    dsimp only [prod, initMem,r₉] at hc9 hbudget9 hrecs_32 ⊢
    omega
  have hsmall := small_tiers _ _ _ _ _ _ _ _ _ _ _ (htouched 0) (htouched 1)
    (htouched 4) hread₀ hproduct hcover hjoint hcharged hapaired hcut3 hexit4 hspill hoverlap
    hmix hcw9 hcopy4 hcopy9 hcharged9
  have hrows := residency_rows _ _ _ _ _ _ _ _ _ _ _ (htouched 0) (htouched 1)
    (htouched 4) hread₀ hproduct hcover hjoint hcharged hapaired hcut3 hexit4 hspill hsharp
    hmix hcw9 hcopy4 hcopy9 hcharged9
  unfold opsReadsAbove at hsmall hrows htier hcw9 hcw16
  unfold bestLBScore
  dsimp only [prod, initMem] at *
  refine ⟨by omega, fun hcap => hrows (by omega)⟩

theorem matmul_4x4_lower_bound (p : Program) (hv : ValidMatmul4x4 p) :
    p.cost ≥ bestLBScore :=
  (lower_bound_and_rows p hv).1

/-- The four-cell projections of valid programs at the dispatch lower bound. -/
theorem matmul_4x4_residency_counts (p : Program) (hv : ValidMatmul4x4 p)
    (hcap : p.cost ≤ 436) :
    let init := List.zip p.inputs (symbolicInputs 4)
    let n := traceNonMulQZero 4 init p.ops
    let m := traceMulQZero 4 init p.ops
    let q := traceCount isQNonZero 4 init p.ops
    let e := exitReadsAbove 4 p
    (n,m,q,e) = (28,11,1,12) ∨ (n,m,q,e) = (28,12,0,13) ∨
      (n,m,q,e) = (28,12,1,12) ∨ (n,m,q,e) = (28,13,0,13) ∨
      (n,m,q,e) = (28,13,1,12) :=
  (lower_bound_and_rows p hv).2 hcap

/-- In the tightest surviving one-read row, the imported operand's cell
    is already present at the pre-seventh cut and persists until the reader. -/
theorem tight_residency_row_reader (p : Program) (hv : ValidMatmul4x4 p)
    (hrow : let init := List.zip p.inputs (symbolicInputs 4)
      (traceNonMulQZero 4 init p.ops, traceMulQZero 4 init p.ops,
        traceCount isQNonZero 4 init p.ops, exitReadsAbove 4 p) = (28,11,1,12)) :
    ∃ pre first between seventh tail beforeReader reader afterReader cutMem cutCost readerMem readerCost,
      p.ops = (pre ++ first :: between) ++ seventh :: tail ∧
      4 < instDst first ∧
      (unwrittenOutIdxs p.outputs (first :: (between ++ seventh :: tail))).length = 0 ∧
      (unwrittenOutIdxs p.outputs (between ++ seventh :: tail)).length = 1 ∧
      (unwrittenOutIdxs p.outputs (seventh :: tail)).length = 6 ∧
      seventh :: tail = beforeReader ++ reader :: afterReader ∧
      runOps (List.zip p.inputs (symbolicInputs 4)) 0 (pre ++ first :: between) =
        some (cutMem,cutCost) ∧
      runOps cutMem cutCost beforeReader = some (readerMem,readerCost) ∧
      readPredCount isQNonZero 4 readerMem (instSrcs reader) = 1 ∧
      (∀ a ∈ p.outputs, 4 < a → a ∉ (reader :: afterReader).map instDst) ∧
      ∃ a v, a ∈ instSrcs reader ∧ 4 < a ∧ memGet readerMem a = some v ∧
        isQNonZero v ∧ a ∉ beforeReader.map instDst := by
  obtain ⟨hlen,hpos,hnd,f,cf,hr,hc⟩ := unpack_valid p hv
  dsimp only at hrow
  simp only [Prod.mk.injEq] at hrow
  obtain ⟨hn,hm,hq,he⟩ := hrow
  obtain ⟨pre,first,between,seventh,tail,cutMem,cutCost,hops,hfirst,h0,h1,h6,_,_,hcut,_,_,
      beforeReader,reader,afterReader,readerMem,readerCost,hsplit,hrun,_,hread,hresident,hsource,_⟩ :=
    ResidentCut.first_permanent_before_quadratic_read p hlen hpos hnd hr hc he hq (by omega)
  exact ⟨pre,first,between,seventh,tail,beforeReader,reader,afterReader,cutMem,cutCost,
    readerMem,readerCost,hops,hfirst,h0,h1,h6,hsplit,hcut,hrun,hread,hresident,hsource⟩

end Matmul4x4.LowerBound
