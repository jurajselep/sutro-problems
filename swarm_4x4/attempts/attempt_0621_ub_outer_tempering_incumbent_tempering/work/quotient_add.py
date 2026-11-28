"""Check one paid ADD whose destination exists only in the closed quotient."""
from array import array
from bisect import bisect_right
from collections import Counter

from closed_fibers import closed_key


def bucket(key, delta=0):
    tags = array("H")
    tags.frombytes(key[8:])
    linear = bisect_right(tags, 32 * 8 + 7)
    return key[:8 + 2 * linear], len(tags) + delta


def one_new_merge(graph, renaming, left, right, price_cap=665):
    representatives = {}
    suffix_floor = {}
    for key, label in graph.quotient_ids.items():
        node = renaming[label]
        if node in representatives:
            continue
        representatives[node] = key, graph.representatives[label]
        group = bucket(key)
        suffix_floor[group] = min(suffix_floor.get(group, 10**9), right[node])
    closed_nodes = {closed_key(key): node for node, (key, _) in representatives.items()}
    counts = Counter()
    candidates = {}

    for source, (key, source_exact) in representatives.items():
        budget = price_cap - left[source] - suffix_floor.get(bucket(key, -1), 10**9)
        if budget < 2:
            continue
        tags = array("H")
        tags.frombytes(key[8:])
        loads = Counter(t & 7 for t in tags)
        counts["considered_sources"] += 1
        for i, tag in enumerate(tags):
            group, x = divmod(tag, 8)
            if group <= 32 or (i and tags[i - 1] == tag):
                continue
            for j in range(i + 1, len(tags)):
                other = tags[j]
                if (other >> 3) != group:
                    break
                if j > i + 1 and tags[j - 1] == other:
                    continue
                y = other & 7
                price = x + y + 2
                if price > budget:
                    break
                kept = tags[:i] + tags[i + 1:j] + tags[j + 1:]
                counts["affordable_source_pairs"] += 1
                for dest in range(8):
                    if loads[dest] - (dest == x) - (dest == y) >= 2 * dest + 1:
                        continue
                    result = group * 8 + dest
                    k = bisect_right(kept, result)
                    payload = kept[:k] + array("H", [result]) + kept[k:]
                    target = closed_nodes.get(closed_key(key[:8] + payload.tobytes()))
                    if target is None:
                        continue
                    total = left[source] + price + right[target]
                    if total > price_cap:
                        continue
                    counts["affordable_matches"] += 1
                    edge = (source_exact, representatives[target][1], price, -1,
                            (group, x, y, dest))
                    pair = source, target
                    if pair not in candidates or edge[2] < candidates[pair][2]:
                        candidates[pair] = edge

    counts["matched_orbit_pairs"] = len(candidates)
    for a, b, price, _, _ in graph.links:
        pair = graph.classes[a], graph.classes[b]
        edge = candidates.get(pair)
        if edge is not None and price <= edge[2]:
            del candidates[pair]
    counts["new_or_cheaper_orbit_pairs"] = len(candidates)
    best = min(candidates.values(),
               key=lambda e: left[graph.classes[e[0]]] + e[2] + right[graph.classes[e[1]]],
               default=None)
    if best is not None:
        frame = representatives[graph.classes[best[0]]][0]
        graph.paid_frames[best[0]] = frame
    return counts, best
