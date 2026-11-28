"""Search for a weighted certificate of the anchor 176 packing obstruction."""
from itertools import combinations
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

from exterior_probe import ANCHORS, json, stage_events, support
from partner_quotient import partners


def main():
    data = json.loads((ANCHORS / "anchor-176.json").read_text())
    adjacency = partners(stage_events(data, "retimed"))
    rectangles = set()
    for left in combinations(range(32), 4):
        right_space = adjacency[left[0]] & adjacency[left[1]] & adjacency[left[2]] & adjacency[left[3]]
        if right_space.bit_count() >= 4:
            left_mask = sum(1 << i for i in left)
            for right in combinations(support(right_space), 4):
                rectangles.add(left_mask | sum(1 << i for i in right))
    print("Rectangle masks:", len(rectangles), flush=True)
    entries = np.fromiter((v for mask in sorted(rectangles) for v in support(mask)),
                          dtype=np.int32)
    matrix = csr_matrix((np.ones(len(entries)), entries,
                         np.arange(0, len(entries) + 1, 8, dtype=np.int32)),
                        shape=(len(rectangles), 32))
    result = linprog(-np.ones(32), A_ub=matrix, b_ub=np.ones(len(rectangles)),
                     bounds=[(-2, 2)]*32, options={"time_limit": 30})
    print(result.message, result.fun, flush=True)
    if result.success and result.fun < -4.00001:
        for scale in (1, 2, 3, 4, 5, 6, 10, 30, 100, 1000):
            weights = [round(v * scale) for v in result.x]
            maximum = max(sum(weights[v] for v in support(mask)) for mask in rectangles)
            if sum(weights) > 4 * maximum:
                print(weights, "total", sum(weights), "max block", maximum, flush=True)
                break


if __name__ == "__main__":
    main()
