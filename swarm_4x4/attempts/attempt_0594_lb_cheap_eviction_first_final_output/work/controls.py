"""Replay the cut on valid archived controls with exact parity arithmetic."""
import json
from pathlib import Path
import runpy

work = Path(__file__).resolve().parent
attempts = work.parents[1]
peer = runpy.run_path(str(next(attempts.glob("attempt_0559_*/work/probe.py"))))
addresses, multiply, score, insert, nullspace = (
    peer[key] for key in ("addresses", "multiply", "score", "insert", "nullspace")
)


def linear(poly):
    return sum(1 << term[0] for term in poly if len(term) == 1)


def pure(poly):
    return all(len(term) < 2 or term[0] == term[1] for term in poly)


def replay(path):
    start, *lines, out = path.read_text().splitlines()
    state = {addr: {(i,)} for i, addr in enumerate(addresses(start))}
    events = []
    seen = set()
    for line in lines:
        op = line.split()[0]
        dest, *ports = addresses(line)
        values = [state[a] for a in ports]
        arrivals = set(ports) & (set(addresses(start)) - seen)
        seen.update(ports)
        events.append((op, dest, ports, values, arrivals))
        state[dest] = (values[0] if op == "copy" else
                       multiply(*values) if op == "mul" else values[0] ^ values[1])
    pure_basis = {}
    live = set(addresses(out))
    for cut in reversed(range(len(events))):
        op, dest, ports, values, arrivals = events[cut]
        strict_basis = pure_basis.copy()
        strict_live = live.copy()
        live.discard(dest)
        live.update(ports)
        for v in values:
            if pure(v):
                insert(pure_basis, linear(v))
        if len(pure_basis) == 32:
            break
    else:
        raise AssertionError("No full pure-read cut")
    assert op == "mul"
    band = {}
    for limit in (16, 25):
        pivot = sum(a > limit for a in ports)
        tail = (sum(a > limit for _, _, src, _, _ in events[cut + 1:] for a in src)
                + sum(a > limit for a in addresses(out)))
        band[str(limit)] = dict(pivot=pivot, strict_tail=tail,
                                excess=tail - (35 - limit))
    if arrivals:
        arrival, = arrivals
        idx = addresses(start).index(arrival)
        basis = strict_basis.copy()
        insert(basis, 1 << idx)
        assert len(basis) == len(strict_basis) == 31
        assert len(nullspace(strict_basis)) == 1
        assert len(strict_live) >= 35
        assert all(limit["excess"] >= 0 for limit in band.values())
    return dict(path=path.name, cost=score(path.read_text()), pivot=cut + 1,
                arrival=sorted(arrivals), strict_rank=len(strict_basis),
                strict_live=len(strict_live), bands=band)


paths = [work.parent / "candidate/best_4x4.ir",
         next(attempts.glob("attempt_0526_*/work/dense_baseline.ir")),
         next(attempts.glob("attempt_0526_*/work/square_control.ir")),
         next(attempts.glob("attempt_0573_*/work/width_two_arrival.ir")),
         next(attempts.glob("attempt_0527_*/work/reordered_positive.ir"))]
controls = [replay(path) for path in paths]
(work / "controls.json").write_text(json.dumps(controls, indent=2) + "\n")
for control in controls:
    print(control)
