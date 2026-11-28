"""Emit a small, self-contained Lean certificate for the first archive witness."""
import json
from pathlib import Path

work = Path(__file__).resolve().parent
certificate = next(c for c in json.loads((work / "certificates.json").read_text()) if c["id"] == 2)
columns = ", ".join(map(str, certificate["columns"]))
edges = ",\n  ".join(str(tuple(edge)) for edge in certificate["edges"])
source = f"""import Matmul4x4.Proofs.LeafCharacterInverses

namespace Matmul4x4.Proofs.BinaryPluckerControl

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

private def columns : Array Nat := #[{columns}]
private def edges : Array (Nat × Nat × Nat) := #[
  {edges}]

private def compressed (selector : Nat) : Array Nat := Id.run do
  let mut rows := Array.replicate 32 0
  for (u, v, tag) in edges do
    if CharacterRows.charBit ⟨selector % 16, by omega⟩
        ⟨tag % 16, by omega⟩ then
      let left := columns[u]!
      let right := columns[v]!
      for i in [0:32] do
        let row := (if left.testBit i then right else 0) ^^^
          (if right.testBit i then left else 0)
        rows := rows.modify i (· ^^^ row)
  return rows

private def fullRank (rows : Array Nat) : Bool := Id.run do
  let mut rows := rows
  for j in [0:32] do
    let mut pivot := 32
    for k in [j:32] do
      if rows[k]!.testBit j then
        pivot := k
        break
    if pivot == 32 then return false
    rows := rows.swapIfInBounds j pivot
    for i in [j+1:32] do
      if rows[i]!.testBit j then
        rows := rows.modify i (· ^^^ rows[j]!)
  return true

theorem rankFeasible : ∀ s : Fin 15, fullRank (compressed (s.val + 1)) = true := by
  decide +kernel

#print axioms rankFeasible

end Matmul4x4.Proofs.BinaryPluckerControl
"""
(work / "BinaryPluckerControl.lean").write_text(source)
