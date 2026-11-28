"""Replay quadratic ancestor parity with read-before-evict ordering.

An integer in a cell is a bitset over physical multiplication instruction
positions. Permanent final locations are given by the last write to each exit.
"""
from collections import Counter
import json
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent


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


def replay(record):
    inputs, exits, events = (record[key] for key in ('inputs', 'exits', 'events'))
    output_bit = {address: 1 << label for label, address in enumerate(exits)}
    last = {dst: pc for pc, (_, dst, *_) in enumerate(events) if dst in output_bit}
    memory = dict.fromkeys(inputs, 0)
    locks = 0
    paid = 0
    ready = set()
    peak_ready = 0
    peak_cheap_ready = 0
    writes = []
    for pc, (op, dst, sources, *_) in enumerate(events):
        # Both ports sample the old memory, even if one equals the destination.
        read = [memory[a] for a in sources]
        paid += sum(isqrt(a - 1) + 1 for a in sources)
        assert not (locks & output_bit.get(dst, 0))
        memory.pop(dst, None)
        if op == 'mul':
            value = 1 << pc
        elif op == 'copy':
            value, = read
        else:
            assert op in ('add', 'sub')
            value = read[0] ^ read[1]
        memory[dst] = value
        if value.bit_count() >= 4:
            ready.add(dst)
        else:
            ready.discard(dst)
        peak_ready = max(peak_ready, len(ready))
        peak_cheap_ready = max(peak_cheap_ready, sum(a <= 4 for a in ready))
        if last.get(dst) == pc:
            locks |= output_bit[dst]
            writes.append(dict(pc=pc + 1, address=dst, size=value.bit_count(),
                               final_subset=locks,
                               low_subset=sum(1 << (a - 1) for a in exits
                                              if a <= 4 and locks & output_bit[a])))
    paid += sum(isqrt(a - 1) + 1 for a in exits)
    assert locks == (1 << len(exits)) - 1
    return dict(cost=paid, ready_at_exit=len(ready), peak_ready=peak_ready,
                peak_cheap_ready=peak_cheap_ready, finals=writes)


def main():
    source, = HERE.parent.parent.glob('attempt_0323_*/work/traces448.json')
    records = json.loads(source.read_text())['paths']
    rows = [dict(row=record['row'], **replay(record)) for record in records]
    assert len(rows) == len({tuple(row['row']) for row in rows}) == 21
    assert all(row['cost'] == 448 for row in rows)
    for row, record in zip(rows, records):
        assert [0, *(w['final_subset'] for w in row['finals'])] == record['output_masks']
        assert [0, *(w['low_subset'] for w in row['finals'])] == record['masks']
    controls = [dict(name='frozen incumbent', **replay(load_ir(HERE.parent / 'candidate/best_4x4.ir')))]
    assert controls[0]['cost'] == 665
    assert all(w['size'] >= 4 for c in controls for w in c['finals'])
    print('baseline cost-448 witnesses:', len(rows))
    print('witnesses with every exit having at least four product ancestors:',
          sum(all(w['size'] >= 4 for w in row['finals']) for row in rows))
    print('peak eligible destinations at any boundary:', dict(Counter(r['peak_ready'] for r in rows)))
    print('peak eligible cheap destinations at any boundary:',
          dict(Counter(r['peak_cheap_ready'] for r in rows)))
    print('first permanent write ancestry sizes:', dict(Counter(r['finals'][0]['size'] for r in rows)))
    print('control:', controls[0]['cost'], [w['size'] for w in controls[0]['finals']])
    (HERE / 'final_support.json').write_text(json.dumps(dict(rows=rows, controls=controls), indent=2) + '\n')


if __name__ == '__main__':
    main()
