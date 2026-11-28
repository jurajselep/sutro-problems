"""Fit reverse-use staging intervals around the cheaper whole adjoint."""
from itertools import combinations
import json

from adjoint import WORK, adjoint, ea, score


def main():
    base, _ = ea.parse_ir_to_ssa((WORK / "control.ir").read_text())
    fixed = "B"
    root = {i: i for i in range(32)}
    for op in base.ops:
        if op.code == "copy":
            root[op.dest] = root[op.srcs[0]]
    mirrored = [v for v, r in root.items() if v >= 32 and r >= 16]
    spans = list(combinations(range(5), 2))
    selected = {}
    bypass = set()
    memo = {}
    samples = 0
    timeouts = 0

    def evaluate(ranges, omit):
        nonlocal samples, timeouts
        key = tuple(sorted(ranges.items())), tuple(sorted(omit))
        if key not in memo:
            samples += 1
            pg = adjoint(base, fixed, ranges, bypass=omit)
            cost, exact, ir, _ = score(pg, 1.5)
            timeouts += not exact
            memo[key] = (cost, ir) if exact else (float("inf"), None)
        return memo[key]

    best, _ = evaluate(selected, bypass)
    print("baseline", best, flush=True)
    for j in range(3):
        before = best
        selectors = mirrored + list(range(16)) if j % 2 == 0 else list(range(16)) + mirrored
        for item in selectors:
            if item in mirrored:
                options = [(selected, bypass ^ {item})]
            else:
                other = {v: s for v, s in selected.items() if v != item}
                options = [(other, bypass)] + [(other | {item: span}, bypass) for span in spans]
            for ranges, omit in options:
                cost, ir = evaluate(ranges, omit)
                if cost < best:
                    best = cost
                    selected, bypass = ranges, omit
                    print("better", best, selected, sorted(bypass), samples, flush=True)
                    (WORK / "stages-best.ir").write_text(ir)
                    data = dict(stages=selected, bypass=sorted(bypass), score=best)
                    (WORK / "stages-best.json").write_text(json.dumps(data) + "\n")
        print("pass", j, best, samples, timeouts, flush=True)
        if before == best:
            break


if __name__ == "__main__":
    main()
