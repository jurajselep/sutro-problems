from collections import Counter
from pathlib import Path
import sys
from packet import WORK, signature, routes
from exact_alloc import parse_ir_to_ssa, solve_tier_exact, addr_cost, decompile_semantics
from matmul import matmul as mm

before, after = [(p, parse_ir_to_ssa(p.read_text())[0]) for p in
                 (WORK/"incumbent.ir", Path(sys.argv[1]))]
a,b = (signature(x[1]) for x in (before,after))
changed = [i for i,(x,y) in enumerate(zip(routes(before[1]),routes(after[1]),strict=True)) if x!=y]
d = sum(x!=y for x,y in zip(a,b,strict=True))
assert d and changed
print("arithmetic opcode distance",d)
print("changed replica trees",changed)
products = []
for _, program in (before,after):
    tags = decompile_semantics(program)
    products.append([tags[op.dest] for op in program.ops if op.code == "mul"])
print("semantic multiplication order distance",
      sum(x != y for x,y in zip(*products,strict=True)))
for t in (7,8):
    _, score, exact = solve_tier_exact(after[1],max_tier=t,time_limit=10)
    print("exact allocation",t,score,exact)
_,ops,out = mm._parse(after[0].read_text())
costs = Counter(exit=sum(map(addr_cost,out)))
for code, args in ops:
    srcs = args if code != "copy" and len(args)==2 else args[1:]
    costs[code] += sum(map(addr_cost,srcs))
print(dict(costs),sum(costs.values()))
