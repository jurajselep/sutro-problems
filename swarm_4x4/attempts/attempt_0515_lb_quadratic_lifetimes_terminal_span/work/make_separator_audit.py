"""Emit a kernel check of the explicit separator on the extracted epoch forms."""
from pathlib import Path

from dual_ports import build, form_rows, prepare, tagged_forms

trace = build(Path("work/forced_high_25.ir"))
_, _, _, _, _, _, ends = trace
cut, stop = min(ends), max(ends)
groups = prepare(trace, cut, stop, None)[0]
tags = tagged_forms(trace, cut, stop)
epochs = len(tags[114])
support = 0
for _, residual in groups[6]:
    for row in form_rows(residual):
        support |= row
panel = [i for i in range(32) if support >> i & 1]
# 0x40600000 is the contraction found by separator_probe.py.
rows = [21, 22, 30]


def packed_matrix(name, value):
    masked_columns = [
        (e, r, c)
        for e, q in enumerate(tags[value])
        for r in rows
        for c in panel
        if form_rows(q)[r] >> c & 1
    ]
    data = ", ".join(f"({e}, {r}, {c})" for e, r, c in masked_columns)
    return f"""def {name} : EpochForm {epochs} :=
  fun e r c => ([{data}] : List (Nat × Nat × Nat)).contains (e.val, r.val, c.val)
"""


header = f"""import Matmul4x4.Proofs.ResidualDual

namespace SeparatorAudit
open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.ResidualDual

def panel : List (Fin 32) := {panel}

def eval (v : LinVec) : Bool := bxor (v 21) (bxor (v 22) (v 30))
"""

proof = """
theorem eval_add (x y : LinVec) :
    eval (linXorMod.add x y) = bxor (eval x) (eval y) := by
  change bxor (bxor (x 21) (y 21)) (bxor (bxor (x 22) (y 22)) (bxor (x 30) (y 30))) =
    bxor (bxor (x 21) (bxor (x 22) (x 30))) (bxor (y 21) (bxor (y 22) (y 30)))
  cases x 21 <;> cases x 22 <;> cases x 30 <;>
    cases y 21 <;> cases y 22 <;> cases y 30 <;> rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem concrete_separator : ¬ Fits panel left right result := by
  refine excludes_of_separator eval rfl eval_add ?_ (e := 4) (c := 1) ?_ ?_
  · intro w hw
    have check : (columns panel left ++ columns panel right).all (fun w => !eval w) = true := by
      decide
    simpa using List.all_eq_true.mp check w hw
  · decide
  · decide

#print axioms concrete_separator
end SeparatorAudit
"""
out = header + "\n".join(packed_matrix(name, value)
                           for name, value in (("left", 99), ("right", 112), ("result", 114))) + proof
Path("work/SeparatorAudit.lean").write_text(out)
