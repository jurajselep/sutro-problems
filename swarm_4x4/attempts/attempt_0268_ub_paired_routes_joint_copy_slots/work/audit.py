"""Compare semantic arithmetic and actual per-replica consumer assignments."""
from collections import Counter, defaultdict
from itertools import combinations
from math import isqrt
from pathlib import Path
import sys


def audit(path):
    lines = Path(path).read_text().splitlines()
    inputs = tuple(map(int, lines[0].split(',')))
    memory = dict(zip(inputs, range(32)))
    roots = dict(zip(range(32), range(32)))
    born = dict.fromkeys(range(32), 0)
    reads = defaultdict(list)
    charges = Counter()
    trace = []
    copies = defaultdict(list)
    arithmetic_events = []
    for t, line in enumerate(lines[1:-1], 1):
        op, operands = line.split()
        address, *sources = map(int, operands.split(','))
        if op != 'copy' and len(sources) == 1:
            sources.insert(0, address)
        charge = sum(isqrt(a - 1) + 1 for a in sources)
        charges[op] += charge
        parents = [memory[a] for a in sources]
        replica = 31 + t
        memory[address] = replica
        born[replica] = t
        if op == 'copy':
            [parent] = parents
            root = roots[parent]
            roots[replica] = root
            copies[root].append((len(trace), charge, isqrt(address - 1) + 1))
        else:
            for parent in parents:
                reads[parent].append(t)
            roots[replica] = len(trace) + 32
            trace.append((op, *(roots[parent] for parent in parents)))
            arithmetic_events.append(t)
    output_addrs = tuple(map(int, lines[-1].split(',')))
    charges['exit'] = sum(isqrt(a - 1) + 1 for a in output_addrs)
    signature = (tuple(trace), tuple(roots[memory[a]] for a in output_addrs))
    intervals = defaultdict(list)
    for replica, uses in reads.items():
        intervals[roots[replica]].append((born[replica], max(uses)))
    useful = {
        root: [
            cut for cut, t in enumerate(arithmetic_events)
            if any(max(a, b) < t <= min(c, d) for (a, c), (b, d) in combinations(group, 2))
        ]
        for root, group in intervals.items()
    }
    useful = {root: cuts for root, cuts in sorted(useful.items()) if cuts}
    return signature, charges, dict(copies), useful


def label(root):
    if root < 16:
        return 'A' + str(divmod(root, 4))
    if root < 32:
        return 'B' + str(divmod(root - 16, 4))
    return 'arithmetic value ' + str(root - 32)


if __name__ == '__main__':
    control, proposal = map(audit, sys.argv[1:])
    assert control[0] == proposal[0]
    print('Ordered arithmetic signature and ordered outputs match.')
    for name, (_, charges, copies, useful) in [('control', control), ('proposal', proposal)]:
        print(name, 'total', charges.total(), 'count', sum(map(len, copies.values())),
              'costs', dict(charges), 'useful arithmetic overlap', useful)
    for root in sorted(control[2].keys() | proposal[2].keys()):
        before, after = control[2].get(root, []), proposal[2].get(root, [])
        if before != after:
            print(label(root), before, '->', after)
