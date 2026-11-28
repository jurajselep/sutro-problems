"""Measure matching and pivot parity at one boundary per scored control."""
from itertools import permutations
from pathlib import Path
import runpy

work = Path(__file__).resolve().parent
attempts = work.parents[1]
peer = runpy.run_path(str(next(attempts.glob("attempt_0526_*/work/probe.py"))))
addresses, mul, insert, nullspace, score = (
    peer[k] for k in ("addresses", "odd_monomials", "insert", "nullspace", "score")
)

for path in [
    work.parent / "candidate/best_4x4.ir",
    next(attempts.glob("attempt_0526_*/work/square_control.ir")),
    next(attempts.glob("attempt_0527_*/work/reordered_positive.ir")),
]:
    start, *ops, out = path.read_text().splitlines()
    initial = dict(zip(addresses(start), range(32), strict=True))
    state = {a: ({(i,)}, i) for a, i in initial.items()}
    events = []
    for line in ops:
        kind = line.split()[0]
        dst, *src = addresses(line)
        vals, origins = zip(*(state[a] for a in src), strict=True)
        value = vals[0] if kind == "copy" else (
            mul(*vals) if kind == "mul" else vals[0] ^ vals[1])
        state[dst] = value, None
        events.append((kind, src, vals, origins))
    basis = {}
    for k in reversed(range(len(events))):
        kind, src, vals, _ = events[k]
        later = basis.copy()
        lin = [sum(1 << v[0] for v in x if len(v) == 1) for x in vals]
        for v, poly in zip(lin, vals, strict=True):
            if all(len(term) == 1 or term[0] == term[1] for term in poly):
                insert(basis, v)
        if len(basis) == 32:
            break
    unopened = set(range(32)) - {i for _, _, _, ids in events[:k] for i in ids if i is not None}
    quota = max(sum(a in unopened or b in unopened for a, b in
                    ((4*i+j, 16+4*j+p[i]) for i in range(4) for j in range(4)))
                for p in permutations(range(4)))
    selectors = nullspace(later)
    parity = [[(v & selector).bit_count() % 2 for v in lin] for selector in selectors]
    high16 = sum(a > 16 for _, srcs, _, _ in events[:k] for a in srcs)
    high25 = sum(a > 25 for _, srcs, _, _ in events[k:] for a in srcs)
    high25 += sum(a > 25 for a in addresses(out))
    print(path.name, score(path.read_text()), "pivot", k+1, kind,
          "unopened", len(unopened), "matching quota", quota, "parity", parity,
          "prefix >16", high16, "suffix >25", high25)
