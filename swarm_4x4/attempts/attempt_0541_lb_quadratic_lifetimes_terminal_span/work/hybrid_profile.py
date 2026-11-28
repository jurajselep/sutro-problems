"""Keep early product seeds exact, then allow all recombinations of late operands."""
import json
import sys
from pathlib import Path

from cut_profile import gap, profile
from ir_replay import LINEAR, add, product, replay


def measure(path):
    baseline = profile(path)
    score, states, ops, deadlines = replay(path)
    target = [q for _, q in deadlines.values()]
    operands, recombined = {}, {}
    bases = [None] * len(states)
    for cut in range(len(ops), -1, -1):
        bases[cut] = recombined.copy()
        if not cut:
            break
        op, _, src = ops[cut-1]
        if op == "mul":
            for addr in src:
                value = states[cut-1][addr] & LINEAR
                old = list(operands.values())
                add(operands, value)
                if len(operands) > len(old):
                    for other in old + [value]:
                        add(recombined, product(value, other) >> 32)
    live = {addr for addr, _ in deadlines.values()}
    low = [None] * len(states)
    for cut in range(len(ops), -1, -1):
        low[cut] = [states[cut][a] >> 32 for a in live if a <= 25]
        if cut:
            _, dst, src = ops[cut-1]
            live.discard(dst)
            live.update(src)
    all_caps = (0, 1, 2, 3, 4, 8, 16, 64)
    result = {}
    for cut, row in enumerate(baseline["records"]):
        observations = []
        destinations = [(t, dst) for t, (op, dst, _) in enumerate(ops[cut:], cut+1)
                        if op == "mul"]
        linear_deficit = row["tier_floor"] - gap_with_low(bases[cut], low[cut], target)
        for cap in all_caps:
            steps = destinations[:cap]
            horizon = steps[-1][0] if steps else cut
            den = bases[horizon].copy()
            for t, dst in steps:
                add(den, states[t][dst] >> 32)
            demand = gap(den, target)
            tier = linear_deficit + gap_with_low(den, low[cut], target)
            assert row["recombined"] <= demand <= row["exact"]
            assert tier <= row["high"]
            observations.append(dict(cap=cap, cut=cut, horizon=horizon,
                                     width=row["pure"]+demand, tier=tier,
                                     quadratic=demand))
        result[cut] = observations
    return dict(path=str(path), score=score,
                critical=result[baseline["critical"]["cut"]],
                max_width=[max((v[j] for v in result.values()), key=lambda r: r["width"])
                           for j in range(len(all_caps))],
                max_tier=[max((v[j] for v in result.values()), key=lambda r: r["tier"])
                          for j in range(len(all_caps))])


def gap_with_low(base, low, target):
    den = base.copy()
    for q in low:
        add(den, q)
    return gap(den, target)


if __name__ == "__main__":
    for name in sys.argv[1:]:
        print(json.dumps(measure(Path(name))), flush=True)
