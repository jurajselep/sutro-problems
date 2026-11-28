"""Expose the scalar saturation certificate through the existing tier proof."""
from pathlib import Path

base = Path(__file__).parent
frozen = (base / "frozen_LowerBound.lean").read_text()
arithmetic = (base / "CoverSaturation.lean").read_text()
lemma = arithmetic[arithmetic.index("set_option"):arithmetic.index("#print")]
lemma = lemma.replace("theorem saturation_at_438", "private theorem saturation_at_438")
lemma = lemma.replace("(hcut3 :", "(_hcut3 :").replace("(hmix :", "(_hmix :")
frozen = "import Matmul4x4.Proofs.DistinctOperandList\n" + frozen
frozen = frozen.replace("/-- Essential products", lemma + "/-- Essential products")
frozen = frozen.replace(
'''theorem matmul_4x4_lower_bound (p : Program) (hv : ValidMatmul4x4 p) :
    p.cost ≥ bestLBScore := by''',
'''open DistinctOperandList

private theorem bound_and_saturation (p : Program) (hv : ValidMatmul4x4 p) :
    p.cost ≥ bestLBScore ∧
    (p.cost ≤ 438 →
      let ws := collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs
      ∀ ks : List LinVec, NoDup ks → (∀ x, x ∈ ks ↔ x ∈ operandList ws) →
        36 ≤ ws.length ∧ ws.length ≤ 38 ∧ ks.length + 2 * ws.length = 120) := by''')
begin = frozen.index("  unfold opsReadsAbove at hsmall")
frozen = frozen[:begin] + '''  constructor
  · unfold opsReadsAbove at hsmall htier hcw9 hcw16 hspill25
    unfold bestLBScore
    dsimp only [prod, initMem] at *
    omega
  · intro hcap
    let ws := collectEssMulWedgesExact initMem p.ops p.outputs
    change ∀ ks : List LinVec, NoDup ks → (∀ x, x ∈ ks ↔ x ∈ operandList ws) →
      36 ≤ ws.length ∧ ws.length ≤ 38 ∧ ks.length + 2 * ws.length = 120
    intro ks hks hmem
    have hlen (xs : List LinVec) (h : ∀ w ∈ ws, w.1 ∈ xs ∧ w.2 ∈ xs) :
        ks.length ≤ xs.length :=
      noDup_sublist_le vZero hks fun x hx => operandList_subset ws xs h x ((hmem x).mp hx)
    have hksCover (w : LinVec × LinVec) (hw : w ∈ ws) : w.1 ∈ ks ∧ w.2 ∈ ks := by
      simp only [hmem]
      induction ws with
      | nil => simp at hw
      | cons x xs ih =>
        rcases List.mem_cons.mp hw with rfl | ht
        · simp [operandList]
        · obtain ⟨hl, hr⟩ := ih ht
          simp [operandList, hl, hr]
    have hinc := FreshForms.frequent_operand_cover ws ks frequent hspan hksCover hnd hfreq
    have hf := hlen full hfull
    have hc := hlen cheap hcheapCover
    have h9 := hlen cover9 hcover9
    have hbudget :
        opsReadsAbove 0 p + traceNonMulQZero 1 initMem p.ops + prod +
          traceCount isQNonZero 1 initMem p.ops + traceNonMulQZero 4 initMem p.ops +
          traceMulQZero 4 initMem p.ops + traceCount isQNonZero 4 initMem p.ops +
          exitReadsAbove 4 p + r₉ ≤ 379 := by
      unfold opsReadsAbove at htier hcw16 hspill25 ⊢
      dsimp only [prod, initMem, r₉] at *
      omega
    have hsat := saturation_at_438 _ _ _ _ _ _ _ _ _ _ _ _ _
      (htouched 0) (htouched 1) (htouched 4) hread₀ hproduct hcover hjoint hcharged
      hapaired hcut3 hexit4 hspill hoverlap hmix hcw9 hcopy4 hcopy9 hcharged9 hqreserve
      hreserve hdual hpaired9
      (show 120 ≤ ks.length + 2*prod by dsimp only [ws, prod] at *; omega)
      (show 2*ks.length ≤ _ by dsimp only [initMem, cancels] at *; omega)
      (show ks.length+21 ≤ _ by dsimp only [initMem, cancels, r₉] at *; omega)
      hbudget
    exact hsat.2

theorem matmul_4x4_lower_bound (p : Program) (hv : ValidMatmul4x4 p) :
    p.cost ≥ bestLBScore := (bound_and_saturation p hv).1

/-- A program at the current cost bound saturates the count of distinct
    directions selected by the fifteen nonzero binary characters. -/
theorem exact_operand_saturation_at_438 (p : Program) (hv : ValidMatmul4x4 p)
    (hcap : p.cost ≤ 438) :
    let ws := collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs
    ∀ ks : List LinVec, NoDup ks → (∀ x, x ∈ ks ↔ x ∈ operandList ws) →
      36 ≤ ws.length ∧ ws.length ≤ 38 ∧ ks.length + 2 * ws.length = 120 :=
  (bound_and_saturation p hv).2 hcap

end Matmul4x4.LowerBound
'''
(base / "Integrated.lean").write_text(frozen)
