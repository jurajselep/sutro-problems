"""Check the physical band counts against the symbolically scored 665 trace."""
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(next(here.parents[1].glob("attempt_0098*/work"))))
from dependency_paths import build, insert

cost, states, reads, kinds, dests, quad, exits, linear = build(
    here.parent / "candidate/best_4x4.ir", with_linear=True
)
basis = {}
for pivot in reversed(reads):
    for version, _ in reads[pivot]:
        if not quad[version]:
            insert(basis, linear[version])
    if len(basis) == 32:
        break
assert cost == 665 and len(basis) == 32 and kinds[pivot] == "mul"
current = states[pivot - 1]
past_read = {v for i, ports in reads.items() if i < pivot for v, _ in ports}
future_read = {v for i, ports in reads.items() if i >= pivot for v, _ in ports}
assert quad[pivot] and pivot in future_read
print(f"Cost {cost}, last full-linear-span boundary before instruction {pivot}")
counts = []
for lo, hi in ((1, 4), (5, 9), (1, 9)):
    p = a = z = u = v = d = o = 0
    for addr in range(lo, hi + 1):
        version = current.get(addr)
        if version is None:
            continue
        perm = version in exits
        needed = version in future_read and not perm
        original = version < 0
        virgin = original and version not in past_read
        dst = addr == dests[pivot]
        p += perm
        a += needed
        z += needed and bool(quad[version])
        u += virgin
        v += original
        d += dst
        o += dst and original
        assert not virgin or needed
    cap = hi - lo + 1
    assert p + a <= cap and p + z + u + d <= cap and p + z + v + d - o <= cap
    counts.append((p, a, z, u, v, d, o))
    print(f"{lo}–{hi} P,A,Z,U,V,D,O = {counts[-1]}")
assert tuple(a + b for a, b in zip(*counts[:2])) == counts[2]
