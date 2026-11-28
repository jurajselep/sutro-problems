"""Place Winograd operand forms at selected exterior input captures."""
import sys
from pathlib import Path

sys.path.insert(0, str(next(Path('../').glob('attempt_0084*/work')).resolve()))
from search import base, tiles, prepare, schedule, measure, breakdown

tiles = sorted(tiles, key=lambda t: max(t[3])-min(t[3]))

def main():
    old, new, preferred = prepare(tiles[0], (0,0,0), 'winograd')
    owner = {v:v for v in range(32)}
    captures = {}
    for op in old:
        if op.code == 'copy' and op.srcs[0] in owner:
            owner[op.dest] = owner[op.srcs[0]]
            captures.setdefault(owner[op.dest], []).append(op.dest)
    for i, op in enumerate(new):
        if op.code not in ('add','sub') or not all(s < 32 for s in op.srcs):
            continue
        nearby = [c for s in op.srcs for c in captures.get(s, ()) if c < preferred[i]]
        if nearby:
            preferred[i] = max(nearby) + .05
    ir, cost, exact = measure(schedule(old,new,preferred,{}), limit=10)
    assert exact and ir
    Path('work/first.ir').write_text(ir)
    print(tiles[0], cost, breakdown(ir))


if __name__ == '__main__':
    main()
