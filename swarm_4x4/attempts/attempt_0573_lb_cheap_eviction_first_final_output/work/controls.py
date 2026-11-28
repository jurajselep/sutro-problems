"""Replay exact pivot contractions on scored controls."""
import json
from pathlib import Path
import runpy
import sys

sys.dont_write_bytecode = True
work = Path(__file__).resolve().parent
attempts = work.parents[1]
peer = runpy.run_path(str(next(attempts.glob("attempt_0559_*/work/probe.py"))))
addresses, multiply, score = (peer[k] for k in ("addresses", "multiply", "score"))

def vector(poly):
    return sum(1 << mon[0] for mon in poly if len(mon) == 1)

def contraction(poly, direction):
    result = 0
    for term in poly:
        if len(term) == 2:
            i, j = term
            if direction >> i & 1:
                result ^= 1 << j
            if direction >> j & 1:
                result ^= 1 << i
    return result

def replay(path):
    start, *ops, exit_line = path.read_text().splitlines()
    home = {a: i for i, a in enumerate(addresses(start))}
    state = {a: {(i,)} for a, i in home.items()}
    observed = set()
    events = []
    for line in ops:
        op = line.split()[0]
        dest, *src = addresses(line)
        fresh = [home[a] for a in set(src) - observed if a in home]
        vals = [state[a] for a in src]
        for x in fresh:
            assert state[addresses(start)[x]] == {(x,)}
        state[dest] = vals[0] if op == "copy" else (
            multiply(*vals) if op == "mul" else vals[0] ^ vals[1])
        observed.update(src)
        events.append((op, src, vals, state[dest], fresh))
    exits = addresses(exit_line)
    target = [state[a] for a in exits]
    basis = {}
    for ix in reversed(range(len(events))):
        op, _, vals, value, fresh = events[ix]
        tail = basis.copy()
        for poly in vals:
            if all(len(term) == 1 or term[0] == term[1] for term in poly):
                peer["insert"](basis, vector(poly))
        if len(basis) == 32:
            break
    assert op == "mul" and len(fresh) <= 1
    high = sum(a > 25 for _, src, *_ in events[ix:] for a in src) + sum(a > 25 for a in exits)
    rows = []
    for direction in peer["nullspace"](tail):
        output_span = {}
        for v in target:
            peer["insert"](output_span, contraction(v, direction))
        actual = contraction(value, direction)
        old_rank = len(output_span)
        peer["insert"](output_span, actual)
        in_image = len(output_span) == old_rank
        if fresh:
            x, = fresh
            assert (direction >> x & 1) == 0
            assert actual == 1 << x
        if not in_image:
            assert high >= 11
        rows.append(dict(direction=hex(direction), contraction=hex(actual),
                         in_image=in_image))
    return dict(path=path.name, cost=score(path.read_text()), pivot=ix+1,
                new=fresh, suffix_high_reads=high, separators=rows)

controls = [work.parent / "candidate/best_4x4.ir"]
for attempt, names in {
        "0499": ("mixed_pivot.ir", "mixed_inplace.ir"),
        "0526": ("square_control.ir", "dense_baseline.ir", "dense_square.ir"),
        "0527": ("reordered_positive.ir",),
}.items():
    folder = next(attempts.glob(f"attempt_{attempt}_*/work"))
    controls.extend(folder / name for name in names)
controls.append(work / "width_two_arrival.ir")
result = [replay(path) for path in controls]
print(json.dumps(result, indent=2))
