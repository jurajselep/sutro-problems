"""Test whether overlapping windows can charge separate linear and quadratic reads."""
import json
import sys
from pathlib import Path
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import lil_matrix
from joint_windows import basis_of, insert, load_trace

def analyze(trace):
    size = len(trace)
    linear_mask = (1 << 32) - 1
    queries = []
    for lo, first in enumerate(trace):
        bases = [basis_of(first["cells"]), basis_of(v & linear_mask for v in first["cells"]),
                 basis_of(v & ~linear_mask for v in first["cells"])]
        merged = [base.copy() for base in bases]
        for hi, row in enumerate(trace[lo:], lo + 1):
            insert(bases[0], row["birth"])
            insert(bases[2], row["birth"])
            insert(merged[0], row["birth"])
            insert(merged[2], row["birth"])
            for v in row["reads"]:
                for index, mask in enumerate((-1, linear_mask, ~linear_mask)):
                    insert(merged[index], v & mask)
            for typ, (known, demands) in enumerate(zip(bases, merged)):
                if len(demands) > len(known):
                    queries.append((lo, hi, typ, len(demands)-len(known)))
    for row in trace:
        assert all(not (v & linear_mask and v & ~linear_mask) for v in row["imports"])
    linear_count = sum(bool(v & linear_mask) for row in trace for v in row["imports"])
    quad_count = sum(bool(v & ~linear_mask) for row in trace for v in row["imports"])
    matrix = lil_matrix((len(queries),2*size), dtype=float)
    for q, (lo,hi,typ,count) in enumerate(queries):
        if typ in (0,1):
            matrix[q,lo:hi] = 1
        if typ in (0,2):
            matrix[q,size+lo:size+hi] = 1
    objective = np.ones(2*size)
    both_classes = milp(objective, integrality=objective, bounds=Bounds(0, np.inf),
                        constraints=LinearConstraint(matrix.tocsc(),
                            [q[3] for q in queries], np.inf),
                        options=dict(time_limit=30))
    return dict(linear_actual=linear_count, quadratic_actual=quad_count,
                constraints=len(queries), best=both_classes.fun,
                message=both_classes.message)

if __name__ == "__main__":
    print(json.dumps(analyze(load_trace(Path(sys.argv[1]))), indent=2))
