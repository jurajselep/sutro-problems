"""Separate payments for projections with disjoint slow-import support."""
import json
import sys
from pathlib import Path
from joint_windows import basis_of, insert, load_trace

def masks():
    # Inputs are A[row,k] followed by B[k,col]. A classical partial sum
    # combines only the four monomials for a single output.
    linear = [1 << i for i in range(32)]
    outputs = []
    for row in range(4):
        for col in range(4):
            outputs.append(sum(1 << (32 + 32*(4*row+k) + 16+4*k+col) for k in range(4)))
    return linear + outputs

def solve(trace, mask):
    opt = [(0, []) for _ in range(len(trace)+1)]
    for lo, first in enumerate(trace):
        base = basis_of(x & mask for x in first["cells"])
        demand = base.copy()
        actual = 0
        for hi, row in enumerate(trace[lo:], lo+1):
            insert(base, row["birth"] & mask)
            insert(demand, row["birth"] & mask)
            for value in row["reads"]:
                insert(demand, value & mask)
            actual += sum(bool(value & mask) for value in row["imports"])
            cost = len(demand)-len(base)
            assert cost <= actual
            if opt[hi][0] < opt[hi-1][0]:
                opt[hi] = opt[hi-1]
            if cost and opt[hi][0] < opt[lo][0]+cost:
                opt[hi] = (opt[lo][0]+cost, [*opt[lo][1], [lo,hi,cost,actual]])
    return opt[-1]

if __name__ == "__main__":
    trace = load_trace(Path("candidate/best_4x4.ir"), "--exit" in sys.argv[1:])
    categories = masks()
    for row in trace:
        assert all(sum(bool(v & mask) for mask in categories) == 1 for v in row["imports"])
    results = [solve(trace, mask) for mask in categories]
    print(json.dumps(dict(actual=sum(len(r["imports"]) for r in trace),
                          linear=sum(n for n,_ in results[:32]),
                          quadratic=sum(n for n,_ in results[32:]),
                          certified=sum(n for n,_ in results),
                          windows=[w for _,ws in results for w in ws]), indent=2))
