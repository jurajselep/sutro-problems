"""Emit a pure-kernel numeric replay of the six selected coefficient coordinates."""
from pathlib import Path

from carry_probe import parse

root = Path(__file__).parent
inputs, ops, outputs = parse(root / "winograd49.ir")
ops[72] = ("add", 105, 79, 57)
ops[91] = ("add", 124, 111, 123)
certificate = [(4, 4, 16), (4, 4, 17), (4, 12, 16), (5, 4, 17), (6, 4, 16), (12, 12, 16)]
signs = [i for i, (op, *_rest) in enumerate(ops) if op in ("add", "sub")]
assert inputs == list(range(1, 33))
assert max(max(args) for _, *args in ops) < 247
(root / "winograd49_obstructed.ir").write_text(
    ",".join(map(str, inputs)) + "\n" +
    "\n".join(op + " " + ",".join(map(str, args)) for op, *args in ops) + "\n" +
    ",".join(map(str, outputs)) + "\n")
insts = ",\n    ".join(f".{op} " + " ".join(map(str, args)) for op, *args in ops)
coords = ", ".join(f"({outputs[o]}, {a+1}, {b+1})" for o, a, b in certificate)
target_sum = sum(a // 4 == o // 4 and b == 16 + 4 * (a % 4) + o % 4
                 for o, a, b in certificate)
blocks = []
for group in range(0, len(signs), 15):
    block = ", ".join(map(str, signs[group:group+15]))
    blocks.append(f"example : ([{block}] : List Nat).all (fun i => signedSum i % 4 == 2) = true := by decide")
source = f"""import Matmul4x4.Locked.Spec

open Matmul4x4.Spec
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def ops : List Inst :=
  [{insts}]

def evaluate (a b flip : Nat) : Array Int :=
  (ops.foldl (fun ((i, state) : Nat × Array Int) inst =>
    let (d, v) := match inst with
      | .copy d x => (d, state[x]!)
      | .mul d x y => (d, state[x]! * state[y]!)
      | .add d x y => (d, state[x]! + (if flip == i then -1 else 1) * state[y]!)
      | .sub d x y => (d, state[x]! + (if flip == i then 1 else -1) * state[y]!)
    (i+1, state.set! d (v % 4)))
    (0, (Array.replicate 247 (0 : Int)).set! a 1 |>.set! b 1)).2

def signedSum (flip : Nat) : Int :=
  ([{coords}] : List (Nat × Nat × Nat )).foldl
    (fun s (dst, a, b) => s + (evaluate a b flip)[dst]!) (-{target_sum})

example : signedSum {len(ops)} % 4 = 2 := by decide

""" + "\n".join(blocks) + "\n"
(root / "NumericCarry.lean").write_text(source)
