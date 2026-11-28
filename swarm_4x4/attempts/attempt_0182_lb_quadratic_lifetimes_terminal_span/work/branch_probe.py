"""Check one output coefficient with physical read occurrences at a rank-loss cut."""
from collections import Counter
from pathlib import Path
from math import isqrt
import sys

sys.dont_write_bytecode = True
WORK = Path(__file__).resolve().parent
ROOT = WORK.parent
sys.path.insert(0, str(next(ROOT.parent.glob('attempt_0159_*/work'))))
from trace_ports import build, insert, rank_mod


def coefficient(pair):
    i, j = sorted(pair)
    return 1 << (32 * i + j)


def critical_cut(args, quad, linear):
    span = {}
    for step, operands in reversed(args.items()):
        for version, _ in operands:
            if not quad[version]:
                insert(span, linear[version])
        if len(span) == 32:
            return step - 1
    raise AssertionError('pure instruction reads never span 32 directions')


def audit(path, pair, discarded, expect):
    cost, states, args, kinds, dest, quad, outputs, linear = build(path, with_linear=True)
    cut = critical_cut(args, quad, linear)
    component = coefficient(pair)
    occurs = lambda version: bool(quad[version] & component)
    assert sum(occurs(v) for v in outputs) == 1
    assert discarded <= cut and kinds[discarded] == 'mul' and occurs(discarded)
    assert states[cut][dest[discarded]] != discarded

    # Tuple fields identify an actual instruction/exit, source slot and SSA version.
    events = [(t, slot, a, v) for t, operands in args.items()
              for slot, (v, a) in enumerate(operands)]
    events += [(len(args) + 1, slot, dest[v], v) for slot, v in enumerate(outputs)]
    entering = {}
    for event in events:
        t, _, a, v = event
        if t > cut and states[cut].get(a) == v:
            entering.setdefault(a, event)
    later_products = [t for t in kinds if t > cut and kinds[t] == 'mul']
    width = rank_mod([quad[t] << 32 for t in later_products],
                     [quad[v] << 32 | linear[v] for _, _, _, v in entering.values()])
    assert width >= 35
    carrying = [event for event in entering.values() if occurs(event[3])]
    dead = discarded not in {event[3] for event in events}
    cancelled_high_sources = 0
    if carrying:
        branch = 'retention'
        # Follow the migrated version and pick a later physical occurrence
        # that can be removed from the cut cover.
        carrying_versions = {c[3] for c in carrying}
        event = next((event for event in events if event[0] > cut
                      and event[3] in carrying_versions
                      and event != entering[event[2]]), carrying[0])
        extra = event[2] > 25 and event != entering[event[2]]
        if extra:
            assert any(other[0] > cut and other[2] == event[2] and other != event
                       for other in events)
        charge = f'read={event[:3]} version={event[3]} extra_R25={extra}'
    else:
        branch = 'recomputation'
        birth = next(t for t in later_products if occurs(t))
        assert not any(occurs(v) for t, _, _, v in events if cut < t <= birth)
        prefix_reads = [event for event in events if event[0] == discarded]
        extra = any(a > 25 for _, _, a, _ in prefix_reads)
        charge = f'mul={birth} sources={args[birth]} discarded_sources={prefix_reads} extra_R25={extra}'
        # A dead earlier product is a separate weighted-cost certificate.
        if dead:
            lines = path.read_text().splitlines()
            del lines[discarded]
            pruned = WORK / f'{path.stem}_pruned.ir'
            pruned.write_text('\n'.join(lines) + '\n')
            pruned_cost = build(pruned, with_linear=True)[0]
            saved = sum(1 + isqrt(a - 1) for _, _, a, _ in prefix_reads)
            assert cost - pruned_cost == saved >= 3
            charge += f' prune={cost}->{pruned_cost}'
        else:
            early_reads = [e for e in events if e[3] == discarded]
            assert early_reads
            cancellation = early_reads[0][0]
            assert kinds[cancellation] in {'add', 'sub'} and not occurs(cancellation)
            cancelled_sources = [e for e in events if e[0] == cancellation]
            assert len(cancelled_sources) == 2 and all(occurs(e[3]) for e in cancelled_sources)
            cancelled_high_sources = sum(e[2] > 4 for e in cancelled_sources)
            charge += f' cancellation={cancellation} sources={cancelled_sources}'

    assert branch == expect
    threshold_counts = Counter(a > 25 for _, _, a, _ in events)
    assert threshold_counts[True] >= width - 25 + int(extra)
    print(f'{path.stem} {branch} cost={cost} cut={cut} width={width} '
          f'R25={threshold_counts[True]} {charge}')
    return branch, extra, dead, cancelled_high_sources


def variants():
    lines = (ROOT / 'candidate/best_4x4.ir').read_text().splitlines()
    assert lines[1:5] == ['mul 40,1,3', 'mul 25,1,2', 'mul 15,1,7', 'mul 16,1,4']
    inputs = list(map(int, lines[0].split(',')))
    retained_once = [lines[0], 'mul 16,1,3', 'copy 40,16', 'copy 16,3', *lines[2:]]
    retained_twice = retained_once.copy()
    later_consumer = next(i for i, line in enumerate(retained_twice[5:-1], 5)
                          if 40 in map(int, line.split()[1].split(',')[1:]))
    retained_twice.insert(later_consumer, 'copy 62,40')
    cases = [
        ('retain_once', retained_once, 3, 1, 'retention'),
        ('retain_twice', retained_twice, 3, 1, 'retention'),
        ('recompute_cheap', [lines[0], 'mul 60,1,4', 'copy 60,3', *lines[1:]],
         4, 1, 'recomputation'),
        ('recompute_high', [lines[0], 'copy 61,4', 'mul 60,1,61', 'copy 60,3', *lines[1:]],
         4, 2, 'recomputation'),
        ('recompute_cancelled',
         [lines[0], 'add 15,3,4', 'mul 16,1,15', 'mul 25,1,4',
          'sub 40,16,25', 'copy 16,3', 'copy 25,3', *lines[2:]],
         4, 2, 'recomputation'),
    ]
    for name, body, partner, discarded, branch in cases:
        path = WORK / f'{name}.ir'
        path.write_text('\n'.join(body) + '\n')
        yield path, (inputs.index(1), inputs.index(partner)), discarded, branch


def main():
    rows = [tuple(map(int, line.split())) for line in (WORK / 'minimum.rows').read_text().splitlines()]
    assert len(rows) == len(set(rows)) == 23 and all(r[11:13] == (20, 10) for r in rows)
    for case in variants():
        branch, extra, dead, cancelled_high_sources = audit(*case)
        floor = 10 + extra
        survivors = sum(row[12] >= floor for row in rows)
        assert survivors == (0 if extra else 23)
        surviving_with_events = sum(
            not dead and row[12] >= floor and row[5] >= cancelled_high_sources for row in rows
        )
        print(f'  {branch} R25 >= {floor}: {survivors}/{len(rows)} survive by tier; '
              f'{surviving_with_events}/{len(rows)} after deletion and cancellation-source counters')


if __name__ == '__main__':
    main()
