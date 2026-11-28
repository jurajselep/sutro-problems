"""Replay physical last-copy loss and mark the first payment before a later demand."""
from collections import defaultdict
from pathlib import Path
import sys

def replay(path, threshold):
    lines = Path(path).read_text().splitlines()
    inputs = list(map(int, lines[0].split(',')))
    mem = dict(zip(inputs, range(32), strict=True))
    cheap = {v for a,v in mem.items() if a <= threshold}
    events = defaultdict(list)
    pending = {}
    for k, line in enumerate(lines[1:-1]):
        op, args = line.split()
        dst, *src = map(int, args.split(','))
        if op == 'mul':
            for a in src:
                direction = mem[a]
                assert direction is not None
                if direction in pending:
                    loss, entry = pending.pop(direction)
                    if entry is None:
                        assert a > threshold
                    events[direction].append((loss, entry, k, a))
        mem[dst] = mem[src[0]] if op == 'copy' else None
        after = {v for a,v in mem.items() if a <= threshold and v is not None}
        for v in cheap - after:
            pending[v] = (k, None)
        for v in after - cheap:
            if v in pending:
                pending[v] = (pending[v][0], k)
        cheap = after
    return dict(events)

if __name__ == '__main__':
    for t in [1,4,9]:
        print(t, replay(sys.argv[1], t))
