"""Bypass suffix additions whose completed partial is already available."""
import argparse
from collections import Counter
from itertools import combinations, permutations, product
import time

from splice import WORK, certified_floor, ea, find_traces, fingerprint


def coarsened_joins(left, a, right, b):
    suffix = right.program.ops[b.index:]
    offers = a.available | a.live
    bypassable = tuple(op.dest for op in suffix
                       if op.code == "add" and right.polynomials[op.dest] in offers)
    for count in range(1, len(bypassable) + 1):
        for bypass in combinations(bypassable, count):
            required = set(right.program.outputs)
            keep = []
            for op in reversed(suffix):
                if op.dest in required and op.dest not in bypass:
                    required.remove(op.dest)
                    required.update(op.srcs)
                    keep.append(op)
            if not all(right.polynomials[v] in a.available for v in required):
                yield None, bypass
                continue
            by_poly = {}
            for v in sorted(required):
                by_poly.setdefault(right.polynomials[v], []).append(v)
            mapping = {}
            for key, values in by_poly.items():
                pool = offers[key]
                for age, v in enumerate(reversed(values)):
                    mapping[v] = pool[-1 - min(age, len(pool) - 1)]
            ops = list(left.program.ops[:a.index])
            for op in reversed(keep):
                v = 32 + len(ops)
                ops.append(ea.SSAOp(op.code, v, tuple(mapping[s] for s in op.srcs)))
                mapping[op.dest] = v
            outputs = tuple(mapping[v] for v in right.program.outputs)
            yield ea.canonicalize_ssa(ea.SSAProgram(ops, outputs)), bypass


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seeds", nargs="*", default=["control", "0381", "0393", "0406", "0419"])
    parser.add_argument("--seconds", type=float, default=130)
    args = parser.parse_args()
    traces, seen = find_traces(args.seeds)
    stop = time.monotonic() + args.seconds
    total = Counter()
    best = None
    for left, right in permutations(traces, 2):
        counters = Counter()
        for signature, cuts in left.cuts_by_products():
            if not 0 < len(signature) < 64:
                continue
            if time.monotonic() >= stop:
                total.update(counters)
                print("partial", left.name, right.name, dict(counters))
                print("timeout", dict(total), "best", best)
                return
            for a, b in product(cuts, right.cuts.get(signature, ())):
                for p, bypass in coarsened_joins(left, a, right, b):
                    counters["attempted bypass"] += 1
                    if p is None:
                        counters["missing polynomial"] += 1
                        continue
                    key = fingerprint(p)
                    if key in seen:
                        counters["duplicate or parent"] += 1
                        continue
                    seen.add(key)
                    counters["distinct"] += 1
                    floor, scale = certified_floor(p)
                    lower = (floor + scale - 1) // scale
                    if lower >= 665:
                        counters["664 excluded by integer prices"] += 1
                    else:
                        counters["below cutoff by LP"] += 1
                    if best is not None and lower >= best:
                        continue
                    loc, cost, exact = ea.solve_tier_exact(p, max_tier=8, time_limit=4)
                    if loc is None:
                        counters["allocator unresolved"] += 1
                        continue
                    if best is None or cost < best:
                        ir = ea.emit_ir_from_ssa(p, loc)
                        assert ea.verify_and_score_ir(ir) == cost
                        best = cost
                        (WORK / "coarsen.ir").write_text(ir)
                        print("witness", cost, lower, exact, left.name, a.index,
                              right.name, b.index, len(signature), bypass, flush=True)
        total.update(counters)
        print(left.name, right.name, dict(counters), flush=True)
    print("total", dict(total), "best", best, flush=True)


if __name__ == "__main__":
    main()
