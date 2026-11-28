"""Measure operand gaps in the locked witness with actual semantic availability."""
from collections import defaultdict
from pathlib import Path


def probe(path):
    lines = path.read_text().splitlines()
    mem = {int(a): (1 << i, 0) for i, a in enumerate(lines[0].split(','))}
    missing = (0, 0)
    def operand(addr):
        linear, quadratic = mem.get(addr, missing)
        return linear if not quadratic else 0
    ops = [(op, tuple(map(int, args.split(','))))
           for op, args in map(str.split, lines[1:-1])]
    outs = set(map(int, lines[-1].split(',')))
    last_write = {args[0]: t for t, (_, args) in enumerate(ops)}
    cheap_uses = defaultdict(list)
    residents = []
    permanent = []
    for t, (op, (dst, *src)) in enumerate(ops):
        residents.append({operand(a) for a in range(1, 5)} - {0})
        permanent.append(sum(0 < a <= 4 and last_write[a] < t for a in outs))
        if op == 'mul':
            for addr in src:
                if 0 < addr <= 4 and operand(addr):
                    cheap_uses[operand(addr)].append(t)
            left, right = (mem[a] for a in src)
            assert not left[1] and not right[1]
            # Store the alternating quadratic projection as a bitset.
            quad = 0
            for i in range(32):
                for j in range(i + 1, 32):
                    if (((left[0] >> i) & (right[0] >> j)) ^
                            ((left[0] >> j) & (right[0] >> i))) & 1:
                        quad |= 1 << (32 * i + j)
            mem[dst] = (0, quad)
        elif op == 'copy':
            mem[dst] = mem[src[0]]
        else:
            mem[dst] = tuple(a ^ b for a, b in zip(*(mem[a] for a in src)))
    loads = []
    for t, alive in enumerate(residents):
        crossing = {x for x, uses in cheap_uses.items() if uses[0] <= t <= uses[-1]}
        loads.append((len(crossing), permanent[t], len(crossing - alive), t))
    print('cuts', len(loads), 'max operand load', max(x[0] for x in loads))
    print('max operand plus permanent outputs', max(a + b for a, b, _, _ in loads))
    print('cuts with positive deficit', [row for row in loads if row[0] + row[1] > 4])
    print('first permanent output boundary', next(t for t, n in enumerate(permanent) if n))


if __name__ == '__main__':
    probe(Path('candidate/best_4x4.ir'))
