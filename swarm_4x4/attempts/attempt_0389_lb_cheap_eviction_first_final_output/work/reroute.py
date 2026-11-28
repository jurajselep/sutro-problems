"""Upper bound on support size with all operand addresses free within their tier.

Each cell records independent upper bounds. For add/sub, union ignores parity,
and the scalar bound retains the fact that each port chooses only one value.
"""
from collections import Counter
from itertools import product
from math import isqrt
from pathlib import Path
import json

from final_support import load_ir

HERE = Path(__file__).resolve().parent


def tier(a):
    return isqrt(a - 1) + 1


def envelope(record, *, track_union=True):
    memory = dict.fromkeys(record['inputs'], (0, 0))
    last = {dst: pc for pc, (_, dst, *_) in enumerate(record['events'])}
    peaks = [0, 0]
    feasible = []
    for pc, (op, dst, sources, *_) in enumerate(record['events']):
        ports = [tier(a) for a in sources]
        read = []
        for price in ports:
            union = capacity = 0
            for a, (mask, count) in memory.items():
                if tier(a) == price:
                    union |= mask
                    capacity = max(capacity, count)
            read.append((union, capacity))
        if op == 'mul':
            union, capacity = 1 << pc, 1
        elif op == 'copy':
            union, capacity = read[0]
        else:
            union = read[0][0] | read[1][0]
            capacity = min(4, read[0][1] + read[1][1])
            if track_union:
                capacity = min(capacity, union.bit_count())
        memory[dst] = union, capacity
        ready = [a for a, (_, count) in memory.items() if count >= 4]
        peaks[0] = max(peaks[0], len(ready))
        peaks[1] = max(peaks[1], sum(a <= 4 for a in ready))
        if last[dst] == pc and dst in ready:
            feasible.append(dst)
    return dict(peaks=peaks, eligible_last_writes=sorted(feasible),
                fixed_exits_fit=set(record['exits']) <= set(feasible))


def main():
    source, = HERE.parent.parent.glob('attempt_0323_*/work/traces448.json')
    rows = json.loads(source.read_text())['paths']
    out = {}
    for track_union in (True, False):
        outcomes = [envelope(row, track_union=track_union) for row in rows]
        print('track union', track_union, 'peaks', sorted(Counter(tuple(x['peaks']) for x in outcomes).items()),
              'eligible last writes', sorted(Counter(len(x['eligible_last_writes']) for x in outcomes).items()),
              'fixed exits fit', sum(x['fixed_exits_fit'] for x in outcomes))
        out[f"union={track_union}"] = outcomes
    control = envelope(load_ir(HERE.parent / 'candidate/best_4x4.ir'))
    assert control['fixed_exits_fit']
    (HERE / 'reroute.json').write_text(json.dumps(out, indent=2) + '\n')


def movable_destinations(record, *, track_union=True):
    """Allow every write to choose any address in its original destination tier.

    Each tier remembers any support that could have occupied a cell there.
    In the one-cell tier a write necessarily displaces the previous support.
    """
    front = {}
    eligible_writes = Counter()
    for pc, (op, dst, sources, *_) in enumerate(record['events']):
        dest = tier(dst)
        read = [front.get(tier(a), (0, 0)) for a in sources]
        if op == 'mul':
            union, capacity = 1 << pc, 1
        elif op == 'copy':
            union, capacity = read[0]
        else:
            union = read[0][0] | read[1][0]
            capacity = min(4, read[0][1] + read[1][1])
            if track_union:
                capacity = min(capacity, union.bit_count())
        if capacity >= 4:
            eligible_writes[dest] += 1
        if dest == 1:
            front[dest] = union, capacity
        else:
            old_union, old_capacity = front.get(dest, (0, 0))
            front[dest] = old_union | union, max(old_capacity, capacity)
    ceilings = {k: min(2 * k - 1, count) for k, count in eligible_writes.items()}
    exit_tiers = Counter(tier(a) for a in record['exits'])
    max_tier = max(ceilings, default=1)
    exit_cost = sum(k * n for k, n in exit_tiers.items())
    high_counts = [sum(n for k, n in exit_tiers.items() if k > t) for t in range(2, 6)]
    layouts = []
    for counts in product(*(range(ceilings.get(k, 0) + 1) for k in range(1, max_tier + 1))):
        if (sum(counts) == len(record['exits'])
                and sum(k * n for k, n in enumerate(counts, 1)) == exit_cost
                and [sum(counts[t:]) for t in range(2, 6)] == high_counts):
            layouts.append(counts)
    return dict(ceilings=ceilings, unrestricted_exit_capacity=sum(ceilings.values()),
                matching_layouts=layouts,
                fixed_tier_counts_fit=all(ceilings.get(k, 0) >= n for k, n in exit_tiers.items()))


def run_movable():
    source, = HERE.parent.parent.glob('attempt_0323_*/work/traces448.json')
    rows = json.loads(source.read_text())['paths']
    outcomes = [movable_destinations(row) for row in rows]
    print('movable destinations: total output ceiling',
          sorted(Counter(x['unrestricted_exit_capacity'] for x in outcomes).items()),
          'fixed exit tier counts fit', sum(x['fixed_tier_counts_fit'] for x in outcomes),
          'row-compatible exit layouts fit', sum(bool(x['matching_layouts']) for x in outcomes))
    scalar = [movable_destinations(row, track_union=False) for row in rows]
    assert [r['matching_layouts'] for r in outcomes] == [r['matching_layouts'] for r in scalar]
    assert movable_destinations(load_ir(HERE.parent / 'candidate/best_4x4.ir'))['fixed_tier_counts_fit']
    (HERE / 'movable.json').write_text(json.dumps(outcomes, indent=2) + '\n')


if __name__ == '__main__':
    main()
    run_movable()
