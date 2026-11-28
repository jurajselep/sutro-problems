"""Give each fixed cut chronology arbitrary cumulative spending of high linear reads.

Each directed edge is an instruction interval. Its exact count demand bounds the
difference between cumulative spends at its right and left endpoints. The
minimum budget is the longest path in the resulting acyclic graph.
"""
import json
from collections import Counter, defaultdict
from pathlib import Path
from itertools import combinations
from screen_paths import dimensions, paths

records = []
for threshold in (4, 9, 16, 25):
    outcomes = Counter()
    pairs = Counter()
    gains = []
    common = defaultdict(list)
    for i, path in enumerate(paths, 1):
        initial = set(path['inputs'])
        exits = set(path['exits'])
        history = {a: (-1, False) for a in initial}
        reads = []
        for pc, (_, dst, src, q, _) in enumerate(path['events']):
            reads.append([(a, *history[a]) for a in src])
            history[dst] = pc, q
        final = {a: history[a][0] for a in exits}
        boundaries = sorted({0, len(reads), *(pc + 1 for pc in final.values())})
        raw = sum(a > threshold and not q for row in reads for a, _, q in row)
        edges = ({}, {})
        for lo, hi in combinations(boundaries, 2):
            targets = {a for a, birth in final.items()
                       if birth < hi and (lo == 0 or a <= threshold or birth >= lo)}
            cheap = {a for a in targets if final[a] < lo and a <= threshold}
            quadratics = 0
            for step in reads[lo:hi]:
                for a, birth, q in step:
                    if birth < lo:
                        if a <= threshold:
                            cheap.add(a)
                        else:
                            quadratics += q
            for active in (False, True):
                low = len(cheap) if active else threshold
                h = low + quadratics if lo else 0
                demand = min(dimensions[len(targets)-e] + e for e in range(min(h,len(targets))+1))
                edges[active][lo,hi] = max(0, demand-low-quadratics)
        for a,b in combinations(boundaries[1:-1],2):
            edge = edges[True]
            common[(boundaries.index(a),boundaries.index(b))].append(
                edge[0,a]+edge[a,b]+edge[b,boundaries[-1]]-raw)
        bounds = []
        for edge in edges:
            distance = {0: 0}
            parents = {}
            for hi in boundaries[1:]:
                distance[hi], parents[hi] = max((distance[lo]+edge[lo,hi],lo)
                                                for lo in boundaries if lo < hi)
            best_pair = max((edge[0,a]+edge[a,b]+edge[b,boundaries[-1]],
                             boundaries.index(a),boundaries.index(b))
                            for a,b in combinations(boundaries[1:-1],2))
            bounds.append((distance[boundaries[-1]],best_pair))
        records.append(dict(threshold=threshold, path=i, available_linear_reads=raw,
                            blanket_pair=bounds[0][1], footprint_pair=bounds[1][1],
                            blanket_shared_floor=bounds[0][0], footprint_shared_floor=bounds[1][0]))
        outcomes[(bounds[0][0]>raw,bounds[1][0]>raw)] += 1
        pairs[(bounds[0][1][0]>raw,bounds[1][1][0]>raw)] += 1
        gains.append((bounds[1][0]-bounds[0][0], bounds[1][1][0]-bounds[0][1][0],
                      i, raw, bounds))
    print('threshold', threshold, 'shared-spend exclusions', sorted(outcomes.items()),
          'pair-only exclusions', sorted(pairs.items()),
          'largest strongest-pair gain', max(gains, key=lambda row: row[1]),
          'largest shared-spend gain', max(gains))
    print('best common pair (excluded, minimum margin, ordinals)',
          max((sum(v > 0 for v in values), min(values), pair) for pair, values in common.items()))

Path(__file__).with_name("cut_frontier.json").write_text(json.dumps(records, indent=2) + "\n")
