"""Intersect image-space operand choices from successive finalization cuts."""
import argparse
from pathlib import Path

from image_ports import build, image_choices, optimize, prepare


def analyze(path, starts, tiers):
    trace = build(path)
    cost, _, args, _, _, quad, ends = trace
    finals = sorted(ends)
    stop = finals[-1]
    cached = {}
    for index, cut in enumerate(finals[:-1], 1):
        prepared = prepare(trace, cut, stop, None)
        cached[index] = prepared, {
            step: new for step, _, new in image_choices(trace, cut, stop, prepared, "joint")
        }
    for index in starts:
        prepared, initial = cached[index]
        groups, _, _, deadlines, merges = prepared
        shared = {step: ports.copy() for step, ports in initial.items()}
        for later in range(index + 1, len(finals)):
            for step, choices in cached[later][1].items():
                if step in shared:
                    shared[step].intersection_update(choices)
        extra = sum(len(initial[step]) - len(ports) for step, ports in shared.items())
        gates = [(step, ports, shared[step]) for step, ports in sorted(initial.items())]
        for step, _, ports in gates:
            actual = tuple(sorted((v, addr) for v, addr in args[step] if quad[v]))
            assert actual in ports
        for tier in tiers:
            cheap, high = [sum(bool(quad[v]) and ((addr > tier) == side)
                               for step in range(finals[index - 1] + 1, stop + 1)
                               for v, addr in args[step]) for side in (False, True)]
            old = optimize(gates, tier, deadlines, merges, tagged=False)
            new = optimize(gates, tier, deadlines, merges, tagged=True)
            assert all(a <= b <= c for a, b, c in
                       zip(old, new, [cheap, high, cheap + high, cheap + 2 * high]))
            print(path.name, cost, index, tier, {r: len(g) for r, g in sorted(groups.items())},
                  old, new, [cheap, high], "removed", extra, flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("paths", type=Path, nargs="+")
    cli.add_argument("--cuts", type=int, nargs="+", default=[1, 3, 7, 11])
    cli.add_argument("--tiers", type=int, nargs="+", default=[4, 16, 25])
    cfg = cli.parse_args()
    for path in cfg.paths:
        analyze(path, cfg.cuts, cfg.tiers)
