"""Optimal unrestricted tier assignment of each fixed SSA control."""
import argparse
from heapq import heappop, heappush
from pathlib import Path
import sys

sys.dont_write_bytecode = True
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import lil_matrix

WORK = Path(__file__).resolve().parent
sys.path.insert(0, str(WORK.parents[3]))
from matmul import score_4x4
from matmul.matmul import _parse


def color(path, output, threshold, real_cheap, tiers=7):
    text = path.read_text()
    inputs, instructions, outputs = _parse(text)
    mem = dict(zip(inputs, range(len(inputs))))
    birth = [0 for _ in inputs]
    last = birth.copy()
    reads = birth.copy()
    ops = []
    for t, (op, (dst, *src)) in enumerate(instructions, 1):
        if op != "copy" and len(src) == 1:
            src.insert(0, dst)
        args = [mem[a] for a in src]
        for v in args:
            last[v] = 2 * t - 1
            reads[v] += 1
        v = len(birth)
        birth.append(2 * t)
        last.append(2 * t)
        reads.append(0)
        mem[dst] = v
        ops.append((op, v, args))
    exits = [mem[a] for a in outputs]
    for v in exits:
        last[v] = 2 * len(ops) + 1
        reads[v] += 1

    # Preserve both decoys until immediately before the sub at instruction 114.
    real = (97, 111)
    decoys = (99, 112)
    assert set(ops[113][2]) == {31 + gate for gate in real}
    for gate in (*real, *decoys):
        last[31 + gate] = max(last[31 + gate], 2 * 114 - 1)
    n = len(birth)
    times = sorted(set(birth))
    constraints = lil_matrix((n + len(times) * tiers, n * tiers))
    for v in range(n):
        for tier in range(tiers):
            constraints[v, v * tiers + tier] = 1
            for k, t in enumerate(times):
                if birth[v] <= t <= last[v]:
                    constraints[n + k * tiers + tier, v * tiers + tier] = 1
    capacities = list(range(1, 2 * tiers, 2))
    upper = np.ones((n, tiers))
    cheap_tiers = int(threshold ** 0.5)
    assert cheap_tiers ** 2 == threshold
    for cheap, gates in ((real_cheap, real), (not real_cheap, decoys)):
        for gate in gates:
            if cheap:
                upper[31 + gate, cheap_tiers:] = 0
            else:
                upper[31 + gate, :cheap_tiers] = 0
    result = milp(np.outer(reads, np.arange(1, tiers + 1)).ravel(),
                  integrality=np.ones(n * tiers), bounds=Bounds(0, upper.ravel()),
                  constraints=LinearConstraint(constraints.tocsc(),
                                               [1] * n + [0] * (len(times) * tiers),
                                               [1] * n + capacities * len(times)),
                  options={"time_limit": 10, "mip_rel_gap": 0})
    if not result.success:
        raise RuntimeError(result.message)
    assignment = np.argmax(result.x.reshape(n, tiers), axis=1)
    available = [list(range(t * t + 1, (t + 1) ** 2 + 1)) for t in range(tiers)]
    active = [[] for _ in available]
    addresses = []
    for v, tier in enumerate(assignment):
        while active[tier] and active[tier][0][0] < birth[v]:
            _, a = heappop(active[tier])
            heappush(available[tier], a)
        a = heappop(available[tier])
        heappush(active[tier], (last[v], a))
        addresses.append(a)

    def render(values):
        return ",".join(str(addresses[v]) for v in values)

    colored = "\n".join([render(range(len(inputs))),
                         *(f"{op} {render([v, *args])}" for op, v, args in ops),
                         render(exits)]) + "\n"
    assert score_4x4(colored) == round(result.fun) == round(result.mip_dual_bound)
    output.write_text(colored)
    return round(result.fun)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source", type=Path)
    cli.add_argument("output", type=Path)
    cli.add_argument("threshold", type=int)
    cli.add_argument("--real-cheap", action="store_true")
    values = cli.parse_args()
    print(color(values.source, values.output, values.threshold, values.real_cheap), flush=True)
