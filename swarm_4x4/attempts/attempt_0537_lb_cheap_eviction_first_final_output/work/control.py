"""Verify the bounds directly on every cut of the frozen 665 program."""
from pathlib import Path
from sys import path

HERE = Path(__file__).resolve().parent
dependency, = HERE.parents[1].glob("attempt_0098*/work")
path.insert(0, str(dependency))
from dependency_paths import build, insert

cost, states, reads, kinds, destinations, quad, exits, linear = build(
    HERE.parent / "candidate/best_4x4.ir", with_linear=True)
assert cost == 665

basis = {}
for pivot in reversed(reads):
    for version, _ in reads[pivot]:
        if not quad[version]:
            insert(basis, linear[version])
    if len(basis) == 32:
        break
original_address = {-v - 1: a for a, v in states[0].items()}

def support(labels):
    required = set()
    for label in labels:
        i, j = divmod(label, 4)
        required.update(4 * i + k for k in range(4))
        required.update(16 + 4 * k + j for k in range(4))
    return {original_address[u] for u in required}

for cut, memory in enumerate(states):
    done = {label for label, version in enumerate(exits) if version <= cut}
    permanent = {destinations[exits[label]] for label in done}
    prefix = [(v, a) for i, ports in reads.items() if i <= cut for v, a in ports]
    suffix = {v for i, ports in reads.items() if i > cut for v, _ in ports}
    needed = {a for a, v in memory.items() if v in suffix and a not in permanent}
    seen = {a for _, a in prefix}
    virgin = set(original_address.values()) - seen
    required = support(done)
    assert virgin <= needed
    assert required <= {a for v, a in prefix if v < 0}
    for s in (4, 9, 16):
        assert len(required) + sum(a <= s for a in virgin) <= (
            sum(a <= s for a in states[0]) + sum(a > s for _, a in prefix))
    counts = []
    for lo, hi in ((1, 4), (5, 9), (1, 9)):
        cells = set(range(lo, hi + 1))
        p, a, u, h, initial = (len(cells & group) for group in
                                (permanent, needed, virgin, required, states[0].keys()))
        assert p + a <= hi - lo + 1 and u <= a and h + u <= initial
        counts.append((p, a, u, h, initial))
    assert tuple(a + b for a, b in zip(counts[0], counts[1])) == counts[2]
    if cut in (pivot - 1, len(states) - 1):
        print(f"cut={cut}, |support|={len(required)}, (P,A,U,H,I)={counts}")
print(f"{len(states)} cuts checked at cost {cost}.")
