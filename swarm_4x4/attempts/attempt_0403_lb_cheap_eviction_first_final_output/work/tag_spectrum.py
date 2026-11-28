"""Rank-spectrum obstruction using only routed multiplication coefficients."""
from collections import Counter
import json
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
SIZE = 1 << 16


def load_ir(path):
    lines = path.read_text().splitlines()
    events = []
    for line in lines[1:-1]:
        op, operands = line.split()
        dst, *sources = map(int, operands.split(','))
        if op != 'copy' and len(sources) == 1:
            sources.insert(0, dst)
        events.append((op, dst, sources))
    return dict(inputs=list(map(int, lines[0].split(','))),
                exits=list(map(int, lines[-1].split(','))), events=events)


def backward_demands(events, exits):
    demands = {addr: 1 << i for i, addr in enumerate(exits)}
    writes = []
    for op, dst, sources, *_ in reversed(events):
        demand = demands.pop(dst, 0)
        writes.append(demand)
        if op != 'mul':
            for addr in sources:
                demands[addr] = demands.get(addr, 0) ^ demand
    return writes[::-1]


def backward_tags(events, exits):
    return [demand for (op, *_), demand in zip(events, backward_demands(events, exits))
            if op == 'mul']


def forward_tags(inputs, events, exits):
    values = dict.fromkeys(inputs, 0)
    count = 0
    for op, dst, sources, *_ in events:
        a, *other = (values[addr] for addr in sources)
        if op == 'mul':
            values[dst] = 1 << count
            count += 1
        else:
            values[dst] = a ^ (other[0] if other else 0)
    return [sum(((values[addr] >> j) & 1) << i
                for i, addr in enumerate(exits)) for j in range(count)]


def weights(tags):
    spectrum = [0] * SIZE
    for tag in tags:
        spectrum[tag] += 1
    stride = 1
    while stride < SIZE:
        for low in range(0, SIZE, 2 * stride):
            for i in range(low, low + stride):
                a, b = spectrum[i], spectrum[i + stride]
                spectrum[i], spectrum[i + stride] = a + b, a - b
        stride *= 2
    return [(len(tags) - coefficient) // 2 for coefficient in spectrum]


def rank(mask):
    pivots = [0] * 4
    for shift in range(0, 16, 4):
        row = (mask >> shift) & 15
        while row:
            pivot = row.bit_length() - 1
            if not pivots[pivot]:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    return sum(bool(pivot) for pivot in pivots)


def check(record, floor, verify_all=False):
    inputs, events, exits = (record[k] for k in ('inputs', 'events', 'exits'))
    assert len(set(exits)) == 16 and len(set(inputs)) == 32
    tags = backward_tags(events, exits)
    assert tags == forward_tags(inputs, events, exits)
    observed = weights(tags)
    cases = range(SIZE) if verify_all else range(0, SIZE, 257)
    for mask in cases:
        assert observed[mask] == sum((mask & tag).bit_count() % 2 for tag in tags)
    cost = sum(isqrt(a - 1) + 1 for _, _, src, *_ in events for a in src)
    cost += sum(isqrt(a - 1) + 1 for a in exits)
    ranked = sorted(observed)
    max_deficit = max(f - w for f, w in zip(sorted(floor), ranked))
    fixed_violations = sum(w < f for f, w in zip(floor, observed))
    return dict(cost=cost, products=len(tags), zero_tags=tags.count(0),
                max_sorted_deficit=max_deficit, fixed_violations=fixed_violations,
                weight_histogram=dict(sorted(Counter(observed).items())), tags=tags)


def main():
    floor = [4 * rank(mask) for mask in range(SIZE)]
    assert Counter(floor) == {0: 1, 4: 225, 8: 7350, 12: 37800, 16: 20160}
    source, = HERE.parent.parent.glob('attempt_0323_*/work/traces448.json')
    records = json.loads(source.read_text())['paths']
    rows = [dict(row=rec['row'], **check(rec, floor)) for rec in records]
    assert len(rows) == len({tuple(row['row']) for row in rows}) == 21
    assert all(row['cost'] == 448 for row in rows)
    controls = [check(load_ir(HERE.parent / 'candidate/best_4x4.ir'), floor, True)]
    for pattern in ('attempt_0112_*/work/best_r25.ir',
                    'attempt_0378_*/work/cheap_chain_quadratic.ir'):
        artifact, = HERE.parent.parent.glob(pattern)
        controls.append(check(load_ir(artifact), floor, True))
    assert [row['cost'] for row in controls] == [665, 1038, 1081]
    assert all(row['fixed_violations'] == 0 for row in controls)
    print('448 maximum sorted deficits:', dict(sorted(Counter(r['max_sorted_deficit'] for r in rows).items())))
    for control in controls:
        print('Control:', {k: v for k, v in control.items()
                           if k not in {'tags', 'weight_histogram'}})
    print('448 minimum and maximum fixed-label violations:',
          min(r['fixed_violations'] for r in rows), max(r['fixed_violations'] for r in rows))
    (HERE / 'tag_spectrum.json').write_text(json.dumps(dict(rows=rows, controls=controls), indent=2) + '\n')


if __name__ == '__main__':
    main()
