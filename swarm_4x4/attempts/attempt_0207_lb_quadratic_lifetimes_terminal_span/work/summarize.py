"""Compose the interval frontiers as upward-closed subsets of N²."""
from collections import defaultdict
from itertools import product
import json
import sys


def pareto(points):
    result = []
    best_expensive = float('inf')
    for cheap, expensive in sorted(set(points)):
        if expensive < best_expensive:
            result.append((cheap, expensive))
            best_expensive = expensive
    return result


def compose(windows, method):
    prefix = [[(0, 0)]]
    for stop in range(1, 17):
        common = [(0, 0)]
        for start in range(stop):
            # Add disjoint occurrence counts, then impose every such split.
            split = pareto((a+c, b+d) for (a,b), (c,d)
                           in product(prefix[start], windows[start,stop][method]))
            common = pareto((max(a,c), max(b,d)) for (a,b), (c,d) in product(common, split))
        prefix.append(common)
    return prefix[-1]


def main(path):
    batches = defaultdict(dict)
    with open(path) as data:
        rows = [json.loads(line) for line in data]
    print('interval-tier cases', len(rows))
    print('deadline improvements', sum(x['pooled'] != x['deadline'] for x in rows))
    print('carry/fresh split improvements', sum(x['deadline'] != x['split'] for x in rows))
    print('joint frontiers with tradeoffs', sum(len(x['split']) > 1 for x in rows))
    print('terminal internal charges', sum(x['terminal_internal'] != [0, 0] for x in rows))
    for row in rows:
        batches[row['path'], row['threshold']][row['starts_after'], row['ends_after']] = row
    for (path, threshold), windows in batches.items():
        assert len(windows) == 136
        actual = windows[0,16]['actual']
        before = compose(windows, 'pooled')
        after = compose(windows, 'merge')
        assert any(c <= actual[0] and e <= actual[1] for c, e in after)
        print(path, threshold, 'partitioned', before, 'with terminal internal', after, 'actual', actual)


if __name__ == '__main__':
    main(sys.argv[1])
