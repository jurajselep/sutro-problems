"""Replay the Lean rank-loss boundary on the frozen IR."""
import sys
from pathlib import Path

attempts = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(next(attempts.glob("attempt_0098*/work"))))
from dependency_paths import build, insert


def replay(path):
    cost, states, args, _, dsts, quad, exits, linear = build(path, with_linear=True)
    basis = {}
    for inst in reversed(args):
        for version, _ in args[inst]:
            if not quad[version]:
                insert(basis, linear[version])
        if len(basis) == 32:
            cut = inst - 1
            break
    else:
        raise AssertionError("suffix linear span never reached 32")

    mem = states[cut]
    addr_of = {value: addr for addr, value in mem.items()}
    perm = {addr_of[value] for value in exits if value in addr_of}
    future = [addr for inst, parents in args.items() if inst > cut for _, addr in parents]
    old_sources = {addr for inst, parents in args.items() if inst > cut
                   for value, addr in parents if mem.get(addr) == value}
    need = old_sources - perm
    lin = {addr for addr in old_sources if linear[mem[addr]]}
    reused = old_sources & perm
    pending = {dsts[value] for value in exits if value > cut}
    prefix = [addr for inst, parents in args.items() if inst <= cut for _, addr in parents]
    exit_addresses = perm | pending

    assert lin <= need
    assert len(perm) + len(need) >= 35
    assert len(lin) >= 32
    print(f"cost={cost}, boundary after {cut}, permanent={len(perm)}, operands={len(need)}, linear={len(lin)}")

    for lo, hi in [(0, 4), (4, 9)]:
        counts = [sum(lo < addr <= hi for addr in group) for group in (perm, need, lin)]
        assert sum(counts[:2]) <= hi - lo
        print(f"{lo+1}..{hi}, permanent/operand/linear={tuple(counts)}")

    for threshold in (4, 9, 16, 25):
        above = lambda group: sum(a > threshold for a in group)
        below = lambda group: sum(a <= threshold for a in group)
        reads = above(prefix) + above(future) + above(exit_addresses)
        joint = 35 + above(prefix) + above(pending) + above(reused) - below(perm) - below(need)
        linear_floor = 32 + above(prefix) + above(exit_addresses) - below(lin)
        assert reads >= max(joint, linear_floor)
        print(f"S={threshold}, reads={reads}, joint floor={joint}, linear floor={linear_floor}")

    band = lambda group: sum(4 < a <= 9 for a in group)
    charged = sum(band(group) for group in (prefix, perm, need, pending, reused))
    actual = sum(band(group) for group in (prefix, future, exit_addresses))
    assert actual >= charged
    print(f"middle band charge={charged}, actual reads={actual}")


if __name__ == "__main__":
    replay(Path(sys.argv[1]))
