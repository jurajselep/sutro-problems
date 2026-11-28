"""Check the next cap against both accepted and new weighted cuts."""
from collections import Counter
from pathlib import Path
from time import perf_counter

from scan import groups, singleton_bound

ROOT = Path(__file__).parent


def main():
    start = perf_counter()
    counts = Counter()
    for line in (ROOT / 'rows451.txt').read_text().splitlines():
        row = tuple(map(int, line.split()))
        counts['rows'] += 1
        _, n, _, _, m, _, _, products, _, _, _, _, _, cancellations = row
        supply = 4 + n + m + cancellations
        for directions in groups(row):
            counts['assignments'] += 1
            small = products <= 38
            if 1920 + 22 * directions + 10 * small > 30 * supply + 26 * products:
                continue
            if 1280 + 16 * directions + 5 * small > 20 * supply + 18 * products:
                continue
            counts['surviving'] += 1
            kept = directions + 32 - supply
            singletons = singleton_bound(products, directions)
            slack = 2 * products + singletons - 32 - 4 * kept
            print(row, f'{directions=} {kept=} {singletons=} {slack=}')
    print(dict(counts), f'elapsed={perf_counter()-start:.3f}s')


if __name__ == '__main__':
    main()
