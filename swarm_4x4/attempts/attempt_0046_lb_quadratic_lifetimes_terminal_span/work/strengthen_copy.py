from pathlib import Path

proofs = Path("candidate/lean/Matmul4x4/Proofs")
path = proofs / "FourUse.lean"
text = path.read_text()
start = text.index("theorem qLiveExact_joint_telescoping ")
end = text.index("theorem traceQNonZero_1_ge_31", start)
chunk = text[start:end].replace("qLiveExact_joint_telescoping", "qLiveExact_joint_telescoping_copy")
chunk = chunk.replace("theorem joint_quadratic_reads (", "theorem joint_quadratic_reads_copy (")
chunk = chunk.replace(
    "sumList recHighCost (buildCreations mem seen ops) ≤",
    "sumList recHighCost (buildCreations mem seen ops) + 2 * traceQCopyAbove 1 mem ops ≤",
)
chunk = chunk.replace(
    "p.ops p.outputs).length + 32 ≤",
    "p.ops p.outputs).length + 32 +\n      2 * traceQCopyAbove 1 (List.zip p.inputs (symbolicInputs 4)) p.ops ≤",
)
chunk = chunk.replace("buildCreations, traceCount]", "buildCreations, traceCount, traceQCopyAbove]")
chunk = chunk.replace("buildCreations, traceCount, hs0]", "buildCreations, traceCount, traceQCopyAbove, hs0]")
chunk = chunk.replace("        dsimp only [liveAfter] at hstep_copy\n        omega",
                      "        dsimp only [liveAfter] at hstep_copy\n        simp only [instSrcs]\n        omega")
defs = """/-- Quadratic reads spent on copies. A copy only transports the low-rank
potential and cannot pay for a new quadratic creation. -/
noncomputable def traceQCopyAbove (S : Nat) : Mem → List Inst → Nat
  | _, [] => 0
  | mem, inst :: rest =>
    (match inst with
    | .copy _ src => readPredCount isQNonZero S mem [src]
    | _ => 0) +
    match stepInst mem 0 inst with
    | some (mem', _) => traceQCopyAbove S mem' rest
    | none => 0

"""
wrapper = """/-- The exact-product bound with all quadratic reads charged at tier one. -/
theorem joint_quadratic_reads (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    (collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs).length + 32 ≤
      2 * traceCount isQNonZero 1 (List.zip p.inputs (symbolicInputs 4)) p.ops := by
  have h := joint_quadratic_reads_copy p hrun hcol
  omega

"""
# Preserve the original public statement of the potential lemma.
orig = text[start:text.index(" := by", start)]
wrapper += orig + """ := by
  intro mem finalMem cost finalCost outLive seen hrun hvd hseen
  have h := qLiveExact_joint_telescoping_copy ops mem finalMem cost finalCost outLive seen hrun hvd hseen
  omega

"""
path.write_text(text[:start] + defs + chunk + wrapper + text[end:])
