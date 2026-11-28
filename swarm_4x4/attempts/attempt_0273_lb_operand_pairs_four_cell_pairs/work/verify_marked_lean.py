"""Emit kernel-only checks for the numeric marked-contraction certificate."""
from exterior_probe import ANCHORS, json, stage_events
from marked_certificate import contraction, verify

data = json.loads((ANCHORS / "anchor-176.json").read_text())
certificate = json.load(open("work/marked_certificate.json"))
pairs = sorted(set().union(*map(set, stage_events(data, "retimed"))))
degree, common = verify(pairs, certificate)
marked = certificate["marked"]
blocked = {frozenset((i, j)) for i, j, _ in certificate["blocked"]}
print("""import Matmul4x4.Proofs.ExteriorQuotient

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Anchor176Numeric

def parity (v : UInt32) : Bool :=
  let v := v ^^^ (v >>> 16)
  let v := v ^^^ (v >>> 8)
  let v := v ^^^ (v >>> 4)
  let v := v ^^^ (v >>> 2)
  let v := v ^^^ (v >>> 1)
  (v &&& 1) == 1
""")
for i in marked:
    fibers = sorted({contraction(pair, i) for pair in pairs} - {0})
    forms = [(j, int(mask, 16)) for a, j, mask in certificate["blocked"] if a == i]
    print(f"def fibers{i} : List UInt32 := {fibers}")
    print(f"def forms{i} : List (UInt32 × UInt32) := {forms or '[]'}")
    print(f"""theorem dual{i} :
    forms{i}.all (fun (j, mask) =>
      ((mask >>> j) &&& 1) == 1 &&
      fibers{i}.all (fun row => !(parity (row &&& mask)))) = true := by decide\n""")
masks = [sum(1 << j for j in marked if j != i and frozenset((i, j)) not in blocked)
         for i in marked]
print(f"def marked : List UInt32 := {list(marked)}")
print(f"def neighbors : List UInt32 := {masks}")
print("""def countMarked (v : UInt32) : Nat :=
  (marked.filter fun j => ((v >>> j) &&& 1) == 1).length

theorem marked_count : marked.length = 22 := by decide

theorem degree_bound : neighbors.all (fun row => decide (countMarked row ≤ 3)) = true := by decide

theorem common_bound :
    (neighbors.zipIdx).all (fun (row, i) => (neighbors.zipIdx).all (fun (other, j) =>
      if i == j then true else decide (countMarked (row &&& other) ≤ 1))) = true := by decide

end Anchor176Numeric

#print axioms Anchor176Numeric.degree_bound
#print axioms Anchor176Numeric.common_bound
""")
for i in marked:
    print(f"#print axioms Anchor176Numeric.dual{i}")
