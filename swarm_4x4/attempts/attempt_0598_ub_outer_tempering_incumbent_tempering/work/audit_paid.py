"""Cross-check the pilot by matching endpoints before choosing ADD operands."""
from array import array
from collections import defaultdict
from itertools import combinations
import json

from archive_graph import ARCHIVE, ATTEMPTS, FROZEN, WORK, Graph
from paid_merge import synthesize


def main():
    rows = json.loads((ARCHIVE / "census.json").read_text())
    paths = [FROZEN]
    paths.extend([ATTEMPTS / p for score, p in rows if score <= 2000][:500])
    graph = Graph(paths)
    groups = defaultdict(lambda: defaultdict(list))
    for key, node in graph.quotient_ids.items():
        tags = array("H")
        tags.frombytes(key[8:])
        indices = defaultdict(list)
        for i, tag in enumerate(tags):
            if tag >> 3 > 32:
                indices[tag >> 3].append(i)
        for group, positions in indices.items():
            seed = key[:8], group, (tags[:positions[0]] + tags[positions[-1]+1:]).tobytes()
            lane = tuple(tags[i] & 7 for i in positions)
            groups[seed][len(lane)].append((node, lane))
    audited = {}
    for counts in groups.values():
        for size in (2, 3, 4):
            for u, before in counts.get(size, ()):
                for v, after in counts.get(size-1, ()):
                    best = 100
                    for i, j in combinations(range(size), 2):
                        carry = list(after)
                        for k, tier in enumerate(before):
                            if k in (i, j):
                                continue
                            if tier not in carry:
                                break
                            carry.remove(tier)
                        else:
                            assert len(carry) == 1
                            best = min(best, before[i] + before[j] + 2)
                    if best < 100:
                        audited[(u << 32) | v] = best
    tested, _, _ = synthesize(graph)
    assert audited == {key: edge[2] for key, edge in tested.items()}
    print(f"Independent endpoint matching agrees on all {len(audited)} minimum edge prices.")


if __name__ == "__main__":
    main()
