"""Stage the sharper cut lemmas over the frozen source files."""
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT.parent.parent / "lean_proj/Matmul4x4/Proofs"
STAGED = ROOT / "work"

lw = (SOURCE / "LoomisWhitney.lean").read_text()
start = lw.index("theorem seg2_hybrid_span (")
body = lw.index(" := by\n  let initMem", start)
end = lw.index("/-! ### Part 5:", body)
statement = lw[start:body]
strong = statement.replace("seg2_hybrid_span", "seg2_hybrid_span_carry").replace(
    "let Q2 := traceCount isQNonZero S mem_mid seg2",
    "let Q2 := (collectSeg2Hyb S mem_mid [] seg2).length",
)
proof = lw[body:end].replace(
    "have hH_le : H ≤ S + traceCount isQNonZero S mem_mid seg2 := by\n"
    "    dsimp [H, hyb]; rw [List.length_append]\n"
    "    have h1 := scratchInitHyb_len_le S mem_mid\n"
    "    have h2 := collectSeg2Hyb_len_le S seg2 mem_mid []\n    omega",
    "have hH_le : H ≤ S + (collectSeg2Hyb S mem_mid [] seg2).length := by\n"
    "    dsimp [H, hyb]; rw [List.length_append]\n"
    "    have h1 := scratchInitHyb_len_le S mem_mid\n    omega",
)
wrapper = '''
  obtain ⟨e, gs, qs, he, hqs, hgs, hspan⟩ := seg2_hybrid_span_carry S inputs seg1 seg2 hrun1 hrun2
  have hcarry := collectSeg2Hyb_len_le S seg2 mem_mid []
  exact ⟨e, gs, qs, by omega, hqs, by omega, hspan⟩

'''
lw = lw[:start] + (
    "/-- Only above-threshold quadratic reads of values already resident at the cut\n"
    "    contribute new hybrid generators to the suffix. -/\n" + strong + proof + statement + " := by" + wrapper
) + lw[end:]
(STAGED / "LoomisWhitney.lean").write_text(lw)

resident = (SOURCE / "ResidentCut.lean").read_text()
resident = resident.replace(
    "∃ W1 W2 Q2 q_eff : Nat,\n",
    "∃ seg1 i tail mem_mid cost_mid (W1 W2 q_eff : Nat),\n"
    "      p.ops = seg1 ++ i :: tail ∧\n"
    "      (unwrittenOutIdxs p.outputs (i :: tail)).length = 6 ∧\n"
    "      (unwrittenOutIdxs p.outputs tail).length = 7 ∧\n"
    "      runOps initMem 0 seg1 = some (mem_mid, cost_mid) ∧\n"
    "      let Q2 := (collectSeg2Hyb S mem_mid [] (i :: tail)).length\n",
    1,
)
resident = resident.replace("seg2_hybrid_span S p.inputs", "seg2_hybrid_span_carry S p.inputs")
resident = resident.replace(
    "let Q2 := traceCount isQNonZero S mem_mid seg2",
    "let Q2 := (collectSeg2Hyb S mem_mid [] seg2).length",
)
resident = resident.replace(
    "rw [hops_eq, traceCount_append isQNonZero S seg1 seg2 hrun1 hrun2]; omega",
    "rw [hops_eq, traceCount_append isQNonZero S seg1 seg2 hrun1 hrun2]\n"
    "    have hcarry := collectSeg2Hyb_len_le S seg2 mem_mid []\n"
    "    dsimp only [Q2]\n"
    "    omega",
)
resident = resident.replace(
    "refine ⟨W1, W2, Q2, q_eff, ?_, hqeff_le, ?_, hQ2_le, ?_⟩",
    "refine ⟨seg1, i, tail, mem_mid, cost_mid, W1, W2, q_eff, hops_eq, hlen_unw1,\n"
    "    hlen_unwTail, hrun1, ?_, hqeff_le, ?_, hQ2_le, ?_⟩",
)
start = resident.index("/-- If at most two quadratic reads")
end = resident.index("end Matmul4x4.Proofs.ResidentCut", start)
old = resident[start:end]
old = old[:old.index("  dsimp only\n")]
strong = '''/-- At the seventh permanent output write, charge only above-four quadratic
    reads whose source has survived from before the cut. A suffix spill and
    reload created after the cut cannot pay for this overlap. -/
theorem overlap_carry_small (p : Program) {f : Mem} {cf : Nat}
    (hlen : p.inputs.length = 32) (hpos : ∀ a ∈ p.inputs, a ≥ 1)
    (hnd : NoDup p.inputs)
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost)) :
    let m := List.zip p.inputs (symbolicInputs 4)
    ∃ seg1 i tail mid c,
      p.ops = seg1 ++ i :: tail ∧
      (unwrittenOutIdxs p.outputs (i :: tail)).length = 6 ∧
      (unwrittenOutIdxs p.outputs tail).length = 7 ∧
      runOps m 0 seg1 = some (mid, c) ∧
      let carry := (collectSeg2Hyb 4 mid [] (i :: tail)).length
      carry ≤ traceCount isQNonZero 4 m p.ops ∧
      (carry ≤ 2 → 96 ≤ 3 * traceNonMulQZero 4 m p.ops +
        traceMulQZero 4 m p.ops + 2 * carry) := by
  dsimp only
  obtain ⟨seg1, i, tail, mid, c, W1, W2, e, heq, h6, h7, hrun1,
    h1, he, h2, hQ, ht⟩ := overlap 4 p hlen hpos hnd hr hc
  refine ⟨seg1, i, tail, mid, c, heq, h6, h7, hrun1, hQ, ?_⟩
  intro hq
  change 24 ≤ 4 + W1 at h1
  have hcases : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 := by omega
  rcases hcases with h | h | h | h | h | h | h <;>
    rw [h] at h2 he <;> simp [minDimLW] at h2 <;> omega

'''
resident = resident[:start] + strong + old + '''
  obtain ⟨_, _, _, _, _, _, _, _, _, hQ, hcarry⟩ :=
    overlap_carry_small p hlen hpos hnd hr hc
  have h := hcarry (by omega)
  omega

''' + resident[end:]
(STAGED / "ResidentCut.lean").write_text(resident)
