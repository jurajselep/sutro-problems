"""Exactly recolor a cost-stratified sample of paths through novel paid edges."""
import argparse
from collections import Counter, defaultdict
import json
import sys

from archive_graph import ARCHIVE, ATTEMPTS, FROZEN, WORK, Graph, score_4x4
from paid_merge import synthesize

sys.path.insert(0, str(next(ATTEMPTS.glob("attempt_0062_ub_outer_tempering_*/work"))))
from exact_alloc import (emit_ir_from_ssa, extract_liveness_and_cliques,
                         parse_ir_to_ssa, solve_tier_exact)


def recolor(limit, count):
    census = json.loads((ARCHIVE / "census.json").read_text())
    paths = [FROZEN]
    paths.extend([ATTEMPTS / p for score, p in census if score <= 2000][:limit])
    graph = Graph(paths)
    left, prev = graph.distances(True)
    right, succ = graph.distances(True, reverse=True)
    merges, _, observed = synthesize(graph)
    strata = defaultdict(list)
    for key in sorted(merges.keys() - observed):
        a, b, price, _, _ = merges[key]
        cost = left[graph.classes[a]] + price + right[graph.classes[b]]
        if cost <= 675:
            strata[cost].append(key)

    tested = set()
    results = Counter()
    for _, raw, key in sorted((i, price, key)
                              for price, keys in strata.items()
                              for i, key in enumerate(keys)):
        edge = merges[key]
        a, b, _, _, _ = edge
        route = (graph.path(graph.classes[a], prev, True) + [edge]
                 + graph.path(graph.classes[b], succ, True, reverse=True))
        ir, _ = graph.rebuild(route)
        assert score_4x4(ir) == raw
        program, _ = parse_ir_to_ssa(ir)
        _, _, _, reads, cliques, _ = extract_liveness_and_cliques(program)
        # Positions identify SSA names, so the signature identifies the
        # weighted interval allocation problem, with no polynomial assumption.
        signature = tuple(reads), tuple(sorted(tuple(sorted(c)) for c in cliques))
        if signature in tested:
            continue
        tested.add(signature)
        assignment, cost, optimal = solve_tier_exact(program, max_tier=8, time_limit=2)
        results[(raw, cost, optimal)] += 1
        if assignment is not None:
            colored = emit_ir_from_ssa(program, assignment)
            assert score_4x4(colored) == cost
            if cost < 665:
                (WORK / f"improved-{cost}.ir").write_text(colored)
                break
        if len(tested) == count:
            break

    report = dict(eligible={price: len(keys) for price, keys in sorted(strata.items())},
                  tested=len(tested), results=[[*row, n] for row, n in sorted(results.items())])
    (WORK / f"recolor-{limit}.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("limit", type=int)
    parser.add_argument("count", type=int)
    args = parser.parse_args()
    recolor(args.limit, args.count)
