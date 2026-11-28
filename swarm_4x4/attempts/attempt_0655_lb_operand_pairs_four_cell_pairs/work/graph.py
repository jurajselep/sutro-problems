"""Explicit matching replay for the pooled four-cell relaxation."""
from collections import Counter
from pathlib import Path
from time import perf_counter

ROOT = Path(__file__).parent


def bipartite_match(neighborhoods, event_count):
    owner = [None] * event_count

    def augment(demand, seen):
        for event in neighborhoods[demand]:
            if event in seen:
                continue
            seen.add(event)
            previous = owner[event]
            if previous is None or augment(previous, seen):
                owner[event] = demand
                return True
        return False

    return sum(augment(demand, set()) for demand in range(len(neighborhoods)))


def main():
    start = perf_counter()
    deficits = Counter()
    data = (ROOT / 'survivors.txt').read_text().splitlines()
    for line in data:
        row = tuple(map(int, line.split()))
        _, n, _, _, m, _, _, products, _, _, _, _, _, cancellations, directions, kept, singletons = row
        supply = 4 + n + m + cancellations
        assert kept == directions + 32 - supply
        # Maximize the right-side arrival flexibility by keeping at least this many
        # classes. More retained classes only increase the pooled port demand.
        # Give every demand access to all physical product-operand occurrences.
        demand = 32 + 4 * kept - min(kept, singletons)
        neighborhoods = [range(2 * products)] * demand
        matched = bipartite_match(neighborhoods, 2 * products)
        assert matched == 2 * products < demand
        deficits[demand - matched] += 1
    print(f'{len(data)} independent maximum matching checks in {perf_counter()-start:.3f}s')
    print('Hall deficits', dict(sorted(deficits.items())))


if __name__ == '__main__':
    main()
