"""Render the saved finite assignment as a kernel-checkable Lean proposition."""
import json
from pathlib import Path

here = Path(__file__).resolve().parent
w = json.loads((here / "witness.json").read_text())
out = here / "Witness.lean"
kinds = {"pivot": [1,1], "mul": [1,1], "add": [0,0], "copy": [0],
         "cancel": [2,2], "qadd": [2,2], "qcopy": [2], "exit": [3]}
names = tuple(kinds)
with out.open("w") as f:
    print("import Matmul4x4.LowerBound\n", file=f)
    print("def instructions : List (Nat × List Nat) := [", file=f)
    print(",\n".join(f"  ({names.index(name)}, {operands})" for name, *operands in w["instructions"]), file=f)
    print("]\ndef addresses : List (Nat × Nat × List Nat) := [", file=f)
    print(",\n".join(f"  ({a['address']}, {a['original']}, {a['reads']})" for a in w["addresses"]), file=f)
    print("]\ndef sourceKinds : List (List Nat) :=", list(kinds.values()), file=f)
    print("def expectedBands : List (List Nat) :=", w["bands"], file=f)
    print("def expectedOps : List Nat :=", [sum(op[0] == k for op in w["instructions"]) for k in names], file=f)
    print("""
def ports : List (Nat × Nat) :=
  instructions.flatMap (fun (tag, srcs) => srcs.zip (sourceKinds[tag]?.getD []))

def counted (p : Nat → Bool) : List Nat :=
  (List.range 4).map (fun k => (ports.filter (fun (a, t) => p a && t == k)).length)

def bands : List (Nat × Nat) := [(0,1), (1,4), (4,9), (9,16), (16,25), (25,36)]

def cost : Nat :=
  ports.foldl (fun c (a, _) =>
    c + (bands.filter (fun b => b.1 < a)).length) 0

def coherent : Bool :=
  instructions.all (fun (tag, srcs) =>
    srcs.length == (sourceKinds[tag]?.getD []).length &&
    (if tag == 0 || tag == 1 || tag == 2 || tag == 5
      then srcs[0]? != srcs[1]? else true)) &&
  addresses.all (fun (a, role, counts) =>
    counts == counted (· == a) && 0 < counts.sum &&
    counts[3]?.getD 0 ≤ 1 &&
    (role == 0 || (role == 1 && 0 < counts[0]?.getD 0) ||
      (role == 2 && 4 ≤ counts[1]?.getD 0))) &&
  addresses.map Prod.fst == (List.range 35).map (· + 1) &&
  (addresses.filter (fun (_, role, _) => role != 0)).length == 32 &&
  (addresses.filter (fun (_, role, _) => role == 2)).length == 0 &&
  instructions.head? == some (0, [1,9]) &&
  ports.any (· == (1,2)) &&
  ((List.range 8).map (fun tag => (instructions.filter (fun x => x.1 == tag)).length))
    == expectedOps &&
  (bands.map (fun (lo, hi) => counted (fun a => lo < a && a ≤ hi))) == expectedBands

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : coherent = true ∧ cost = 449 := by decide

#print axioms checked
""", file=f)
