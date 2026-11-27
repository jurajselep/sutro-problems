from pathlib import Path
p=Path('candidate/lean/Matmul4x4/Proofs/FourUse.lean')
s=p.read_text()
i=s.index('/-- Unified single-step')
a,b=s[:i],s[i:]
b=b.replace('theorem add_sub_exact_step','theorem add_sub_exact_step_reserved',1)
b=b.replace('2 * readPredCount isQNonZero 1 mem [s1, s2]', '2 * (if isQZero vd then 0 else readPredCount isQNonZero 1 mem [s1, s2])',2)
b=b.replace('  by_cases hnew : isH3 q ∧ q ∉ seen\n','''  by_cases hz : isQZero vd
  · have hnone : ¬ (isH3 q ∧ q ∉ seen) := by
      intro h
      exact h.1 (by dsimp [q]; rw [hz]; exact imDimLe_mono (by decide) imDimLe_zero)
    rw [if_pos hz, if_neg (show ¬ decide (isH3 q ∧ q ∉ seen) = true from
      fun h => hnone (of_decide_eq_true h))]
    by_cases hd : d ∈ liveAfter
    · simpa [hd, hz] using hrem_le
    · simpa [hd] using hdead_le hd
  rw [if_neg hz]
  by_cases hnew : isH3 q ∧ q ∉ seen
''',1)
# The quadratic budget omitted here is exactly the canceled quadratic reads.
k=b.index('theorem qLiveExact_joint_telescoping')
b=b[:k]+'''/-- Above-one quadratic reads of an ADD/SUB whose quadratic part cancels. -/
noncomputable def cancellationReads : Mem → List Inst → Nat
  | _, [] => 0
  | mem, inst :: rest =>
    match stepInst mem 0 inst with
    | none => 0
    | some (next, _) =>
      (match inst with
       | .add d _ _ | .sub d _ _ =>
         if ((memGet next d).map (fun v => decide (isQZero v))).getD false then
           readPredCount isQNonZero 1 mem (instSrcs inst) else 0
       | _ => 0) + cancellationReads next rest

'''+b[k:]
b=b.replace('theorem qLiveExact_joint_telescoping','theorem qLiveExact_joint_telescoping_reserved',1)
b=b.replace('sumList recHighCost (buildCreations mem seen ops) ≤','sumList recHighCost (buildCreations mem seen ops) + 2 * cancellationReads mem ops ≤',1)
b=b.replace('buildCreations, traceCount]', 'buildCreations, traceCount, cancellationReads]',1)
b=b.replace('buildCreations, traceCount, hs0]', 'buildCreations, traceCount, cancellationReads, hs0]',1)
b=b.replace('have hstep := add_sub_exact_step ', 'have hstep := add_sub_exact_step_reserved ')
# hmd exposes the quadratic output of the cancellation counter.
b=b.replace('simp only [hm1, hm2, hmd]\n        have hlb_eq', 'simp only [hm1, hm2, hmd, Option.map_some, Option.getD_some]\n        have hlb_eq')
# Transfer the exclusive step costs to the two sides of the aggregate.
b=b.replace('          dsimp only [liveAfter, q] at hstep ihr ⊢\n          omega','''          dsimp only [liveAfter, q] at hstep ihr ⊢
          by_cases hz : isQZero ('''+ 'POLY' +''' v1 v2) <;> simp [hz] at hstep ⊢ <;> omega''')
i=b.index('      | sub d s1 s2 =>', b.index('theorem qLiveExact_joint_telescoping_reserved'))
b=b[:i].replace('POLY','polyAdd')+b[i:].replace('POLY','polySub')
b=b.replace('theorem joint_quadratic_reads (','theorem joint_quadratic_reads_reserved (',1)
b=b.replace(').length + 32 ≤',').length + 32 +\n      2 * cancellationReads (List.zip p.inputs (symbolicInputs 4)) p.ops ≤',1)
b=b.replace('have htel := qLiveExact_joint_telescoping ', 'have htel := qLiveExact_joint_telescoping_reserved ',1)
i=b.index('theorem traceQNonZero_1_ge_31')
b=b[:i]+'''theorem joint_quadratic_reads (p : Program) {finalMem : Mem} {opsCost : Nat}
    (hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops = some (finalMem, opsCost))
    (hcol : collectOutputs finalMem opsCost p.outputs = some (expectedMatmulOutputs 4, p.cost)) :
    (collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs).length + 32 ≤
      2 * traceCount isQNonZero 1 (List.zip p.inputs (symbolicInputs 4)) p.ops := by
  have h := joint_quadratic_reads_reserved p hrun hcol
  omega

'''+b[i:]
p.write_text(a+b)
