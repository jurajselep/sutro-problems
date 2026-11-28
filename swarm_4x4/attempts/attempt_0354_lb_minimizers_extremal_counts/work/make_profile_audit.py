"""Generate Lean checks of every SSA version field from the positive controls."""
from joined_recolor import SWARM, WORK, load_ir, versions_and_ranks


def lean_list(items):
    return "[" + ", ".join(map(str, items)) + "]"


print("""import Matmul4x4.Proofs.DerivativeResidency

open Matmul4x4.Spec Matmul4x4.Proofs.DerivativeResidency
open Matmul4x4.Proofs.NestedResidency

set_option maxRecDepth 16000
set_option maxHeartbeats 0
""")
low = next((SWARM / "attempts").glob("attempt_0112_*/work/best_r25.ir"))
for key, path in enumerate((WORK.parent / "candidate/best_4x4.ir", low)):
    trace = load_ir(path)
    versions, reads, _ = versions_and_ranks(trace)
    print(f"def control{key} : Program := {{")
    print("  inputs :=", lean_list(trace["inputs"]))
    print("  outputs :=", lean_list(trace["exits"]))
    print("  ops := [")
    for op, dst, sources in trace["events"]:
        print(f"    .{op} {dst} {' '.join(map(str, sources))},")
    print("  ] }")
    print(f"example : (physicalVersions control{key}).map")
    print("    (fun (addr, v) => (addr, v.id, v.birth, v.last, v.weight)) = [")
    for j, v in enumerate(versions):
        print(f"  ({v.address}, {j}, {v.birth}, {max(v.reads, default=v.birth)}, {len(v.reads)}),")
    print("  ] := by decide")
    for cutoff in (16, 25):
        count = sum(versions[i].address > cutoff for i, _, _ in reads)
        print(f"example : read{cutoff} ((physicalVersions control{key}).map Prod.snd)"
              f" (bandAt control{key}) = {count} := by decide")
