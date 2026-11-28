"""Add same-output reduction edges to the archive quotient and replay them."""
from array import array
from collections import Counter
from bisect import bisect_right
import argparse
import json

from archive_graph import ARCHIVE, ATTEMPTS, FROZEN, INF, WORK, Graph, abstract, score_4x4

CAPACITY = tuple(2 * tier + 1 for tier in range(8))


def synthesize(graph):
    observed = {(graph.classes[a] << 32) | graph.classes[b] for a, b, *_ in graph.links}
    counts = Counter()
    added = {}
    for key, u in graph.quotient_ids.items():
        tags = array("H")
        tags.frombytes(key[8:])
        tier_loads = Counter(tag & 7 for tag in tags)
        for i, t in enumerate(tags):
            group, x = divmod(t, 8)
            if group <= 32 or (i > 0 and tags[i - 1] == t):
                continue
            for j in range(i + 1, len(tags)):
                s = tags[j]
                if s >> 3 != group:
                    break
                if j > i + 1 and tags[j - 1] == s:
                    continue
                y = s & 7
                kept = tags[:i] + tags[i+1:j] + tags[j+1:]
                counts["source_pairs"] += 1
                for d, capacity in enumerate(CAPACITY):
                    if tier_loads[d] - (d == x) - (d == y) >= capacity:
                        continue
                    q = group * 8 + d
                    k = bisect_right(kept, q)
                    payload = kept[:k] + array("H", [q]) + kept[k:]
                    v = graph.quotient_ids.get(key[:8] + payload.tobytes())
                    if v is None:
                        continue
                    counts["matches"] += 1
                    pair = (u << 32) | v
                    if pair in observed:
                        counts["observed_matches"] += 1
                        # The source and destination multisets uniquely determine
                        # the removed pair and inserted token, except when the
                        # result replaces a source tier. In that case different
                        # source tiers can yield different edge prices.
                    price = x + y + 2
                    old = added.get(pair)
                    if old is None or price < old[2]:
                        added[pair] = (graph.representatives[u], graph.representatives[v],
                                       price, -1, (group, x, y, d))
    return added, counts, observed


def exact_support(graph, edge, members):
    a, b, _, _, (group, x, y, dest) = edge
    for tags in members[graph.classes[a]]:
        candidates = [[], []]
        for i, tag in enumerate(tags):
            q = abstract(tag)
            if q == group * 8 + x:
                candidates[0].append(i)
            if q == group * 8 + y:
                candidates[1].append(i)
        for i in candidates[0]:
            for j in candidates[1]:
                if i == j:
                    continue
                merged = (((tags[i] >> 3) | (tags[j] >> 3)) << 3) | dest
                target = sorted([t for k, t in enumerate(tags) if k not in (i, j)] + [merged])
                if array("H", target).tobytes() in graph.exact_ids:
                    return True
    return False


def save(graph, path, cost, name):
    ir, switches = graph.rebuild(path)
    assert score_4x4(ir) == cost, (name, cost, score_4x4(ir))
    (WORK / f"{name}.ir").write_text(ir)
    return dict(cost=cost, paid=sum(e[3] == -1 for e in path), switches=len(switches))


def main(limit):
    rows = json.loads((ARCHIVE / "census.json").read_text())
    paths = [FROZEN]
    paths.extend([ATTEMPTS / p for score, p in rows if score <= 2000][:limit])
    graph = Graph(paths)
    left, prev = graph.distances(True)
    right, succ = graph.distances(True, reverse=True)
    result = dict(traces=len(paths)-graph.skipped, skipped=graph.skipped,
                  states=len(graph.members)-2, observed_edges=len(graph.links),
                  observed_best=left[1])
    print("indexed", result, flush=True)
    merges, counts, observed = synthesize(graph)
    result.update(counts)
    result["synthesized_edges"] = len(merges)
    result["new_endpoint_pairs"] = len(merges.keys() - observed)
    member_groups = {graph.classes[e[0]] for e in merges.values()}
    members = {u: [] for u in member_groups}
    for enc, exact_id in graph.exact_ids.items():
        group = graph.classes[exact_id]
        if group in members:
            tags = array("H")
            tags.frombytes(enc)
            members[group].append(tags)
    quotient_only = {key for key, e in merges.items() if not exact_support(graph, e, members)}
    result["quotient_only_edges"] = len(quotient_only)
    for label, pool in [("novel", merges.keys() - observed), ("regroup", quotient_only)]:
        if pool:
            cost, key = min((left[graph.classes[merges[k][0]]] + merges[k][2]
                             + right[graph.classes[merges[k][1]]], k) for k in pool)
            a, b, price, _, spec = merges[key]
            u, v = graph.classes[a], graph.classes[b]
            path = graph.path(u, prev, True) + [merges[key]] + graph.path(v, succ, True, reverse=True)
            result[label] = save(graph, path, cost, f"{label}-{limit}")
            result[label].update(prefix=left[u], edge=price, suffix=right[v], operation=spec)
    graph.links.extend(merges.values())
    augmented, augprev = graph.distances(True)
    result["augmented"] = save(graph, graph.path(1, augprev, True), augmented[1], f"augmented-{limit}")
    if quotient_only:
        # Compute the exact shortest path constrained to use a quotient-only ADD,
        # with arbitrary paid edges before and after that ADD.
        back, augnext = graph.distances(True, reverse=True)
        cost, key = min((augmented[graph.classes[merges[k][0]]] + merges[k][2]
                         + back[graph.classes[merges[k][1]]], k) for k in quotient_only)
        a, b, price, _, spec = merges[key]
        u, v = graph.classes[a], graph.classes[b]
        path = graph.path(u, augprev, True) + [merges[key]] + graph.path(v, augnext, True, reverse=True)
        result["augmented_regroup"] = save(graph, path, cost, f"augmented-regroup-{limit}")
        result["augmented_regroup"].update(prefix=augmented[u], edge=price, suffix=back[v], operation=spec)
    (WORK / f"paid-{limit}.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("limit", type=int)
    main(parser.parse_args().limit)
