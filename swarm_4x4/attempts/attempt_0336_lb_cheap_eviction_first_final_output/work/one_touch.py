"""Exact degree-two GF(2) circuit projection and derivative rank replay."""
from collections import Counter
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
FROZEN = ROOT.parent.parent.glob('attempt_0323_*/work/traces448.json')


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def rank(vectors):
    pivots = {}
    for vector in vectors:
        while vector:
            pivot = vector.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = vector
                break
            vector ^= pivots[pivot]
    return len(pivots)


def replay(inputs, exits, events):
    # Each value carries its linear part and its parity of product ancestors.
    mem = {addr: (1 << index, 0) for index, addr in enumerate(inputs)}
    unread = set(inputs)
    original_reads = Counter()
    captures = {}
    products = []
    for index, (op, dst, src, *_) in enumerate(events):
        for addr in src:
            if addr in unread:
                original_reads[addr] += 1
                captures.setdefault(addr, (index + 1, op, dst))
        values = [mem[addr] for addr in src]
        a, p = values[0]
        if op == 'copy':
            new = a, p
        else:
            b, q = values[1]
            if op == 'mul':
                new = 0, 1 << len(products)
                products.append((a, b))
            elif op in ('add', 'sub'):
                new = a ^ b, p ^ q
            else:
                raise ValueError(op)
        mem[dst] = new
        unread.discard(dst)

    exit_masks = [mem[addr][1] for addr in exits]
    tags = [0] * len(products)
    for index, mask in enumerate(exit_masks):
        for j in bits(mask):
            tags[j] |= 1 << index

    targets = {}
    for index, addr in enumerate(inputs):
        if addr <= 25 or original_reads[addr] != 1:
            continue
        coordinate = 1 << index
        derivatives = [0] * len(exits)
        all_partners = []
        live_partners = []
        for (a, b), tag in zip(products, tags):
            partner = (b if a & coordinate else 0) ^ (a if b & coordinate else 0)
            if not partner:
                continue
            all_partners.append(partner)
            if tag:
                live_partners.append(partner)
                for j in bits(tag):
                    derivatives[j] ^= partner
        targets[addr] = {
            'capture': captures[addr],
            'all_partner_rank': rank(all_partners),
            'live_partner_rank': rank(live_partners),
            'output_derivative_rank': rank(derivatives),
        }
    return targets


def read_ir(path):
    entries = Path(path).read_text().splitlines()
    inputs = list(map(int, entries[0].split(',')))
    exits = list(map(int, entries[-1].split(',')))
    events = []
    for line in entries[1:-1]:
        op, operands = line.split()
        dst, *src = map(int, operands.split(','))
        events.append((op, dst, src))
    return inputs, exits, events


def main():
    records = json.loads(next(FROZEN).read_text())['paths']
    results = []
    for k, record in enumerate(records, 1):
        targets = replay(record['inputs'], record['exits'], record['events'])
        assert targets
        summary = {key: sorted(t[key] for t in targets.values()) for key in
                   ('all_partner_rank', 'live_partner_rank', 'output_derivative_rank')}
        results.append({'path': k, 'row': record['row'], 'targets': targets})
        print(f'path {k:2d}: {summary}')
    (ROOT / 'one_touch.json').write_text(json.dumps(results, indent=2) + '\n')
    print('all-gate rank-four survivors:', sum(
        all(t['all_partner_rank'] >= 4 for t in r['targets'].values()) for r in results))
    print('output derivative rank-four survivors:', sum(
        all(t['output_derivative_rank'] >= 4 for t in r['targets'].values()) for r in results))
    for path in sys.argv[1:]:
        results = replay(*read_ir(path))
        print(f'control {path}: {results}')
        assert all(t['output_derivative_rank'] == 4 for t in results.values())


if __name__ == '__main__':
    main()
