"""Emit a Lean certificate for the two expensive quadratic cut ports."""
from pathlib import Path

here = Path(__file__).resolve().parent
lines = (here / 'critical_cancellation.ir').read_text().strip().splitlines()
inputs, *ops, outputs = lines
constructors = []
for op in ops:
    ins, args = op.split()
    a = args.split(',')
    if ins != 'copy' and len(a) == 2:
        a.insert(1, a[0])
    constructors.append('.' + ins + ' ' + ' '.join(a))

src = '''import Matmul4x4.Proofs.TaggedCut

open Matmul4x4.Spec Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.DependencyPaths
open Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.FourUse Matmul4x4.Proofs.TaggedCut
open Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.TierDecomp

set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

private def fixture : Program :=
  ⟨[INPUTS],
   [OPS],
   [OUTPUTS]⟩

private def cutMem : Mem :=
  ((runOps (List.zip fixture.inputs (symbolicInputs 4)) 0 (fixture.ops.take 4)).getD ([],0)).1
private def post := fixture.ops.drop 4
private def result := (runOps cutMem 0 post).getD ([],0)

private def observe (q : QuadForm) (j : Nat) : Bool :=
  if j = 0 then q 0 16 else if j = 1 then q 0 19 else false
private def evidence : List (Nat → Bool) :=
  [observe (residual cutMem post 1), observe (residual cutMem post 2)]

theorem stress_control : 2 ≤ traceCount isQNonZero 25 cutMem post := by
  have hr : runOps cutMem 0 post = some result := by rfl
  refine residual_reads cutMem post fixture.outputs 25 hr observe (by funext j; simp [observe, qZero, portSpace]) ?linear ?free evidence ?pivots ?spans
  · intro q r
    funext j
    by_cases hj : j = 0
    · simp [observe, hj, qAdd, portSpace]
    · by_cases hj' : j = 1 <;> simp [observe, hj, hj', qAdd, portSpace, bxor_false]
  · intro d hd hf
    have hh : (carries post fixture.outputs).all
        (fun d => if d ≤ 25 ∨ (d ∈ fixture.outputs ∧ d ∉ post.map instDst) then
          ! (quadAt cutMem d 0 16 || quadAt cutMem d 0 19) else true) = true := by rfl
    have hz := List.all_eq_true.mp hh d hd
    simp only [ite_eq_left hf, Bool.not_or, Bool.and_eq_true] at hz
    funext j
    by_cases hj : j = 0
    · simpa [observe, hj, portSpace] using hz.1
    · by_cases hj' : j = 1
      · simpa [observe, hj, hj', portSpace] using hz.2
      · simp [observe, hj, hj', portSpace]
  · intro i j hi hj
    have h₁ : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
    have h₂ : j = 0 ∨ j = 1 := by change j < 2 at hj; omega
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rfl
  · intro w hw
    simp only [evidence, List.mem_cons, List.mem_nil_iff, or_false] at hw
    apply inSpan_mem
    rcases hw with rfl | rfl
    · exact List.mem_map.mpr ⟨1, by decide, rfl⟩
    · exact List.mem_map.mpr ⟨2, by decide, rfl⟩

#print axioms stress_control
'''
src = src.replace('INPUTS', inputs).replace('OUTPUTS', outputs).replace('OPS', ',\n    '.join(constructors))
(here / 'Control.lean').write_text(src)
