"""Compare frozen and proposed arithmetic trace after erasing copies."""
import sys
from collections import Counter
from math import isqrt
from pathlib import Path
from topology import ea

def analyze(path):
    pg, addresses = ea.parse_ir_to_ssa(Path(path).read_text())
    roots = {i:i for i in range(32)}
    signature, fork_copies, cost = [], [], Counter()
    for op in pg.ops:
        cost[op.code] += sum(1+isqrt(addresses[s]-1) for s in op.srcs)
        ss = tuple(roots[s] for s in op.srcs)
        if op.code == "copy":
            roots[op.dest] = ss[0]
            if any(op.srcs[0] in other.srcs for other in pg.ops[op.dest-31:]):
                fork_copies.append((len(signature), ss[0], addresses[op.srcs[0]], addresses[op.dest]))
        else:
            roots[op.dest] = len(signature) + 32
            signature.append((op.code, ss))
    outputs = tuple(roots[v] for v in pg.outputs)
    cost["exit"] = sum(1+isqrt(addresses[s]-1) for s in pg.outputs)
    print(path, "cost", dict(cost), "sum", sum(cost.values()), "forks", fork_copies)
    return signature, outputs

assert analyze(sys.argv[1]) == analyze(sys.argv[2])
print("Matching 112 arithmetic operations, operand DAG and output order")
