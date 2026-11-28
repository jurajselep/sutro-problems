"""Check the projected quadratic flags and exact output-mask budgets of the incumbent."""
from math import isqrt
from screen_paths import analyze, root

lines = (root / 'candidate/best_4x4.ir').read_text().splitlines()
inputs = list(map(int, lines[0].split(',')))
outputs = list(map(int, lines[-1].split(',')))
program = [(op, *map(int, args.split(','))) for op, args in map(str.split, lines[1:-1])]
memory = {a: ({j}, set()) for j, a in enumerate(inputs)}
events = []
last = {dst: pc for pc, (_, dst, *_) in enumerate(program)}
for pc, (op, dst, *src) in enumerate(program):
    vals = [memory[a] for a in src]
    if op == 'mul':
        assert all(not q for _, q in vals)
        q = set()
        for i in vals[0][0]:
            for j in vals[1][0]:
                if i != j:
                    q.symmetric_difference_update({tuple(sorted((i,j)))})
        v = set(), q
    elif op == 'copy':
        v = vals[0]
    else:
        assert op in ('add', 'sub')
        v = vals[0][0] ^ vals[1][0], vals[0][1] ^ vals[1][1]
    memory[dst] = v
    events.append((op, dst, src, bool(v[1]), dst in outputs and last[dst] == pc))

for idx, a in enumerate(outputs):
    r, c = divmod(idx, 4)
    assert memory[a] == (set(), {(4*r+k, 16+4*k+c) for k in range(4)})
assert sum(isqrt(a-1)+1 for a in outputs + [a for _,_,src,_,_ in events for a in src]) == 665

for threshold in (4, 9, 16, 25):
    record = {'inputs': inputs, 'exits': outputs, 'events': events}
    data = analyze(record, threshold, True)[True]
    assert len(data) == 120 and all(deficit == 0 for deficit, *_ in data)
    slack, i, j = min((-sum(min(0, t[0]) for t in intervals), i, j)
                      for _, i, j, intervals in data)
    print('threshold', threshold, 'exact-shape pairs checked', len(data),
          'smallest summed inventory slack', slack, 'pair', (i,j))
