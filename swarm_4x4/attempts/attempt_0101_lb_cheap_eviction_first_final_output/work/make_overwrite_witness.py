"""Construct a valid 4x4 trace recovering an evicted operand from a cheap sum."""
from pathlib import Path
from math import isqrt

folder = Path(__file__).resolve().parent
inputs = [1, *range(5, 36)]
outputs = [4, *range(41, 56)]
ops = []
for i in range(4):
    for j in range(4):
        dst = 40 + 4 * i + j
        for k in range(1 if i == j == 0 else 0, 4):
            term = dst if k == (1 if i == j == 0 else 0) else 56
            ops.append(("mul", term, inputs[4 * i + k], inputs[16 + 4 * k + j]))
            if term != dst:
                ops.append(("add", dst, dst, term))
ops.extend([
    ("copy", 2, inputs[16]),
    ("add", 3, 1, 2),
    ("copy", 4, 40),
])
overwrite = len(ops)
ops.extend([
    ("copy", 1, 2),
    ("sub", 1, 3, 2),
    ("mul", 3, 1, 2),
    ("add", 4, 4, 3),
])

def ir_list(nums):
    return ",".join(map(str, nums))

(folder / "overwrite_witness.ir").write_text("\n".join(
    [ir_list(inputs), *(f"{op} {ir_list(args)}" for op, *args in ops), ir_list(outputs)]
) + "\n")

def lean_list(items):
    return "[" + ", ".join(map(str, items)) + "]"

lean_ops = ",\n    ".join("." + " ".join(map(str, inst)) for inst in ops)
cost = sum(1 + isqrt(a - 1) for a in [*outputs, *(a for _, _, *srcs in ops for a in srcs)])
(folder / "OverwriteWitness.lean").write_text(f"""import Matmul4x4.Locked.Spec

open Matmul4x4.Spec

def witness : Program where
  inputs := {lean_list(inputs)}
  ops := [
    {lean_ops}]
  outputs := {lean_list(outputs)}

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
theorem witness_valid : ValidMatmul4x4 witness := by
  unfold ValidMatmul4x4
  decide
example : witness.cost = {cost} := by decide

def sources : Inst → List Nat
  | .copy _ s => [s]
  | .add _ s t | .sub _ s t | .mul _ s t => [s, t]

def destination : Inst → Nat
  | .copy d _ | .add d _ _ | .sub d _ _ | .mul d _ _ => d

example : (witness.ops.take {overwrite}).all (fun i => destination i != 1) = true := by decide
example : witness.ops[{overwrite}] = .copy 1 2 := by decide
example : ((witness.ops.drop {overwrite}).flatMap sources).all (· ≤ 4) = true := by decide

def afterOverwrite : Mem :=
  ((runOps (List.zip witness.inputs (symbolicInputs 4)) 0 (witness.ops.take {overwrite + 1})).getD ([], 0)).1

example : ([1, 2, 3, 4].map (memGet afterOverwrite)).contains (some [([0], 1)]) = false := by decide

def afterReconstruction : Mem :=
  ((runOps afterOverwrite 0 [.sub 1 3 2]).getD ([], 0)).1

example : memGet afterReconstruction 1 = some [([0], 1)] := by decide

#print axioms witness_valid
""")
print(f"first cheap input overwrite: instruction {overwrite}, cost {cost}")
