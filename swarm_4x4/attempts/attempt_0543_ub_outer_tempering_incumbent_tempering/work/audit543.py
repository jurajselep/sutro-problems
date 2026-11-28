from collections import Counter
from pathlib import Path
import sys

from adjoint543 import (
    WORK, adjoint_leaves, copy_signature, fingerprint, parse_ir_to_ssa,
    solve_tier_exact, verify_and_score_ir,
)
from exact_alloc import addr_cost

text = Path(sys.argv[1]).read_text()
base,_ = parse_ir_to_ssa((WORK/"incumbent.ir").read_text())
historical,_ = parse_ir_to_ssa((WORK/"historical665.ir").read_text())
program,addresses = parse_ir_to_ssa(text)
leaves = adjoint_leaves(base)
old,ref,new = (fingerprint(p,leaves) for p in (base,historical,program))
assert any(a[0] != b[0] for a,b in zip(old,new))
assert ref != new
changes = [u for u,(a,b) in enumerate(zip(copy_signature(base),copy_signature(program))) if a != b]
assert changes
print("copy owner differences",changes)
for name, other in (("incumbent",old),("historical",ref)):
    print(name,"opcode differences",sum(a[0]!=b[0] for a,b in zip(other,new)),
          "semantic differences",sum(a!=b for a,b in zip(other,new)))
costs = Counter()
for op in program.ops:
    costs[op.code] += sum(addr_cost(addresses[v]) for v in op.srcs)
costs["exit"] = sum(addr_cost(addresses[v]) for v in program.outputs)
assert sum(costs.values()) == verify_and_score_ir(text)
print("score",sum(costs.values()),dict(costs))
for max_tier in (7,8):
    _,cost,exact = solve_tier_exact(program,max_tier=max_tier,time_limit=8)
    print("allocation",max_tier,cost,exact)
