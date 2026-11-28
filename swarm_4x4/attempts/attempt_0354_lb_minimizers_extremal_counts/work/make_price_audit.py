"""Replay the first archived cut-price arithmetic in the Lean kernel."""
import json

from joined_recolor import SWARM, WORK, versions_and_ranks

archive = next((SWARM / "attempts").glob("attempt_0323_*/work/traces448.json"))
record = json.loads(archive.read_text())["paths"][0]
cert = json.loads((WORK / "price_probe.json").read_text())[0]
versions, _, ranks = versions_and_ranks(record)
assert cert["joint"] == "weighted" and cert["slope"] == 0
ids = [j for j, r in enumerate(ranks) if r < 4 and len(versions[j].reads) == 1]

print("""import Matmul4x4.Proofs.NestedResidency
open Matmul4x4.Proofs.NestedResidency

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def profile : List Version := [""")
for j, v in enumerate(versions):
    print(f"  ⟨{j}, {v.birth}, {max(v.reads, default=v.birth)}, {len(v.reads)}⟩,")
print("]")
print("private def required (v : Version) : Bool :=")
print("  [" + ", ".join(map(str, ids)) + "].contains v.id\n")
print("private def prices : List Price := [")
for t, b, x in cert["prices"]:
    print(f"  ⟨{t}, {'.low' if b == 0 else '.middle'}, {x}⟩,")
print("]")
bound = cert["bound"]
print(f"""
example (assign : Version → Band)
    (hc : ∀ p ∈ prices, spentOnCut profile assign p ≤ capacity p * p.amount)
    (hr : ∀ v ∈ profile, required v = true → assign v ≠ .high) :
    {bound} ≤ read16 profile assign := by
  have h := weighted_reads_with_required profile prices assign required 0 hc hr
  have hcert :
      (profile.map Version.weight).sum +
        (profile.map fun v => if required v then requiredPenalty prices 0 v else 0).sum =
      {bound} + capacityPrice prices + (profile.map (slack prices 0)).sum := by decide
  simp only [Nat.add_zero, Nat.one_mul, Nat.zero_mul] at h
  omega
""")
