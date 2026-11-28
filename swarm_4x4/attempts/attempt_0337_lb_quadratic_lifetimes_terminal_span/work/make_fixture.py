"""Embed the low-R25 IR and its rationally checked integer cut prices in Lean."""
from pathlib import Path
import sys

from nested_residency import Trace, mm
from weighted_certificate import dual_certificate, check_certificate

path = Path(sys.argv[1])
source = path.read_text()
trace = Trace(source)
inputs, ops, outputs = mm._parse(source)
slopes = (2, 4)
certificates = {slope: dual_certificate(trace, slope) for slope in slopes}
for slope, cuts in certificates.items():
    assert all(price.denominator == 1 for _, _, price in cuts)

print("""import Matmul4x4.Proofs.NestedResidency

namespace Matmul4x4.Proofs.NestedResidency.Fixture

open Matmul4x4.Spec
""")

def ns(xs):
    return "[" + ", ".join(map(str, xs)) + "]"

print(f"def program : Program := {{\n  inputs := {ns(inputs)},\n  ops := [")
for op, args in ops:
    dst, *src = args
    if op != "copy" and len(src) == 1:
        src.insert(0, dst)
    print(f"    .{op} {dst} {' '.join(map(str, src))},")
print(f"  ],\n  outputs := {ns(outputs)} }}")

print("""
-- Read and write phases are distinct. Repeated sources increment the weight twice.
private def initVersions (homes : List Nat) : List (Nat × Version) :=
  homes.zipIdx |>.map fun (a, i) => (a, ⟨i, 0, 0, 0⟩)

private def mark (vs : List (Nat × Version)) (a t : Nat) :
    List (Nat × Version) :=
  match vs with
  | [] => []
  | (b, v) :: rest =>
    if a = b then (b, { v with last := t, weight := v.weight + 1 }) :: rest
    else (b, v) :: mark rest a t

private def ssa (p : Program) : List Version := Id.run do
  let mut vs := initVersions p.inputs |>.reverse
  let mut t := 0
  for inst in p.ops do
    t := t + 2
    let (dst, src) := match inst with
      | .copy d a => (d, [a])
      | .mul d a b | .add d a b | .sub d a b => (d, [a,b])
    for a in src do
      vs := mark vs a (t - 1)
    vs := (dst, ⟨p.inputs.length + t / 2 - 1, t, t, 0⟩) :: vs
  for a in p.outputs do
    vs := mark vs a (t + 1)
  return vs.reverse.map Prod.snd

set_option maxRecDepth 16000
set_option maxHeartbeats 0

example : scoreMatmul 4 program = some 1038 := by decide

def versions := ssa program
""")

for slope, cuts in certificates.items():
    print(f"def prices{slope} : List Price := [")
    for t, b, price in cuts:
        print(f"  ⟨{t}, .{'low' if b == 0 else 'middle'}, {price}⟩,")
    print("]\n")
    bound = check_certificate(trace, slope, cuts)
    print(f"""theorem weighted{slope} (assign : Version → Band)
    (hc : ∀ p ∈ prices{slope}, spentOnCut versions assign p ≤ capacity p * p.amount) :
    {bound} ≤ read16 versions assign + {slope} * read25 versions assign := by
  have h := weighted_reads versions prices{slope} assign {slope} hc
  have hcert :
      (1 + {slope}) * (versions.map Version.weight).sum =
        {bound} + capacityPrice prices{slope} + (versions.map (slack prices{slope} {slope})).sum := by
    decide
  rw [hcert] at h
  omega
""")

print("""theorem at13 (assign : Version → Band)
    (hc : ∀ p ∈ prices4, spentOnCut versions assign p ≤ capacity p * p.amount)
    (h : read25 versions assign ≤ 13) : 40 ≤ read16 versions assign := by
  have := weighted4 assign hc
  omega

#print axioms weighted_reads
#print axioms at13

end Matmul4x4.Proofs.NestedResidency.Fixture
""")
