from pathlib import Path
d=Path("candidate/lean/Matmul4x4/Proofs")
s=(d/"FourUse.lean").read_text()
helper=s[s.index("theorem add_sub_exact_step_reserved"):s.index("/-- Above-one quadratic reads")]
helper=helper.replace("theorem add_sub_exact_step_reserved","private theorem addSub",1).replace("2 * (if isQZero vd then 0 else readPredCount isQNonZero 1", "(if isQZero vd then 0 else readPredCount isQNonZero 0")
# Both places that require two nonzero reads at the new threshold.
for a,b in [('hq1_ne','hq2_ne'),('hq1','hq2')]:
    start=helper.index("have hqnz1 :")
    end=helper.index("; omega\n",helper.index("; omega\n",start)+1)+len("; omega\n")
    indent=helper[helper.rfind("\n",0,start)+1:start]
    helper=helper[:start]+("have hqnz0 : readPredCount isQNonZero 0 mem [s1, s2] = 2 := by\n"
      +indent+f"  simp [readPredCount, sumList, hm1, hm2, {a}, {b}, show 0 < s1 by omega, show 0 < s2 by omega, b2n]\n")+helper[end:]
    # Avoid matching the same block on next pass.
tel=s[s.index("theorem qLiveExact_joint_telescoping_reserved"):s.index("theorem joint_quadratic_reads (")]
tel=tel.replace("qLiveExact_joint_telescoping_reserved","scan").replace("add_sub_exact_step_reserved","addSub").replace("joint_quadratic_reads_reserved","reserve")
tel=tel.replace("2 * cancellationReads","cancellationReads").replace("2 * traceCount isQNonZero 1","traceCount isQNonZero 0")
# At each cancel, charge no more than the corresponding read count above zero.
tel=tel.replace('by_cases hz : isQZero (polyAdd v1 v2) <;> simp [hz] at hstep ⊢ <;> omega', '''have hmono := readPredCount_mono (P := isQNonZero) (show 0 ≤ 1 by decide) mem [s1, s2]
          by_cases hz : isQZero (polyAdd v1 v2) <;> simp [hz] at hstep ⊢ <;> omega''')
tel=tel.replace('by_cases hz : isQZero (polySub v1 v2) <;> simp [hz] at hstep ⊢ <;> omega', '''have hmono := readPredCount_mono (P := isQNonZero) (show 0 ≤ 1 by decide) mem [s1, s2]
          by_cases hz : isQZero (polySub v1 v2) <;> simp [hz] at hstep ⊢ <;> omega''')
header='''import Matmul4x4.Proofs.FourUse

namespace Matmul4x4.Proofs.QuadraticReserve
open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Classical

private theorem qAdd_zero' (x : QuadForm) : qAdd x qZero = x := by funext a b; exact bxor_false (x a b)
private theorem zero_qAdd' (x : QuadForm) : qAdd qZero x = x := by funext a b; exact false_bxor (x a b)
private theorem qAdd_self' (x : QuadForm) : qAdd x x = qZero := by funext a b; exact bxor_self (x a b)

'''
(d/"QuadraticReserve.lean").write_text(header+helper+tel+"end Matmul4x4.Proofs.QuadraticReserve\n")
