"""Find the exact minimum number of above-25 reads for each fixed SSA trace."""
from collections import Counter
from pathlib import Path
import sys

from joint_quotient import REPO, SWARM, WORK, build


def cheapest_intervals(intervals, end, capacity):
    """Send one path per cheap address through the interval DAG."""
    edges = [[] for _ in range(end + 1)]

    def add(start, stop, cap, cost):
        edges[start].append([stop, len(edges[stop]), cap, cost])
        edges[stop].append([start, len(edges[start]) - 1, 0, -cost])

    for tick in range(end):
        add(tick, tick + 1, capacity, 0)
    for start, stop, weight in intervals:
        add(start, stop, 1, -weight)

    savings = 0
    for _ in range(capacity):
        dist = [float('inf')] * len(edges)
        parent = [None] * len(edges)
        dist[0] = 0
        # Residual reverse edges allow profitable reassignments of intervals.
        for _ in range(len(edges)):
            updated = False
            for u, arcs in enumerate(edges):
                for i, (v, _, cap, cost) in enumerate(arcs):
                    if cap and dist[u] + cost < dist[v]:
                        dist[v] = dist[u] + cost
                        parent[v] = (u, i)
                        updated = True
            if not updated:
                break
        else:
            raise AssertionError("negative residual cycle")
        savings -= dist[end]
        v = end
        while v:
            u, i = parent[v]
            _, rev, _, _ = edges[u][i]
            edges[u][i][2] -= 1
            edges[v][rev][2] += 1
            v = u
    return savings


def case(path):
    score, states, args, kinds, dsts, _, ends = build(path)
    stop = len(states)
    last_read = dict.fromkeys(ends, stop)
    weights = Counter(ends)
    actual_high = sum(dsts[v] > 25 for v in ends)
    for gate, sources in args.items():
        for value, addr in sources:
            weights[value] += 1
            last_read[value] = max(last_read.get(value, 0), gate)
            actual_high += addr > 25
    intervals = [(max(v, 0), last_read[v], w) for v, w in weights.items()]
    assert all(start < end for start, end, _ in intervals)
    optimum = weights.total() - cheapest_intervals(intervals, stop, 25)
    assert optimum <= actual_high
    print(path.name, score, 'R25 fixed-trace min', optimum, 'actual', actual_high)


if __name__ == '__main__':
    paths = [WORK.parent / 'candidate/best_4x4.ir', REPO / 'matmul/submissions/best_667.ir']
    paths += sorted((SWARM / 'attempts').glob('attempt_0077_*/work/*colored.ir'))
    paths += sorted((SWARM / 'attempts').glob('attempt_0084_*/work/sym_1_strassen.ir'))
    paths += sorted((SWARM / 'attempts').glob('attempt_0112_*/work/best_r25.ir'))
    for path in list(map(Path, sys.argv[1:])) or paths:
        case(path)
