"""Replay the typed cut against the frozen 665 program by exact SSA versions."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
prior = next(HERE.parents[1].glob("attempt_0098*/work"))
sys.path.insert(0, str(prior))
from dependency_paths import build, insert

cost, states, reads, kinds, dests, quad, exits, linear = build(
    HERE.parent / "candidate/best_4x4.ir", with_linear=True
)
basis = {}
for pc in reversed(reads):
    for version, _ in reads[pc]:
        if quad[version] == 0:
            insert(basis, linear[version])
    if len(basis) == 32:
        break
assert cost == 665 and len(basis) == 32
current = states[pc - 1]
permanent = set(exits) & set(current.values())
still_read = {v for i, ports in reads.items() if i >= pc for v, _ in ports}
needed = still_read & set(current.values()) - permanent
assert kinds[pc] == "mul" and quad[pc] and pc in still_read
assert len({a for _, a in reads[pc]}) == 2
assert len(permanent) + sum(bool(quad[v]) for v in needed) >= 3
print(f"Frozen score {cost}, cut immediately before instruction {pc}.")
for lo, hi in ((1, 4), (5, 9)):
    inside = lambda a: lo <= a <= hi
    p = sum(v in permanent and inside(a) for a, v in current.items())
    a_count = sum(v in needed and inside(a) for a, v in current.items())
    z = sum(v in needed and bool(quad[v]) and inside(a) for a, v in current.items())
    x = sum(inside(a) for _, a in reads[pc])
    d = int(inside(dests[pc]))
    pre_q = sum(inside(a) and bool(quad[v]) for i, ports in reads.items() if i < pc
                for v, a in ports)
    all_q = sum(inside(a) and bool(quad[v]) for ports in reads.values() for v, a in ports)
    assert p + a_count <= hi - lo + 1
    assert p + z + x <= hi - lo + 1
    assert pre_q + z + d <= all_q
    print(f"{lo}–{hi}: P={p}, A={a_count}, Z={z}, X={x}, D={d}, Qpre={pre_q}, Qtotal={all_q}")
