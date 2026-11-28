"""Extract a foreign middle interval with two polynomial frontier joins."""
import argparse
from collections import Counter
from itertools import combinations, permutations, product
import time

from splice import WORK, certified_floor, ea, find_traces, fingerprint, join


def fragment_needs(ops, start, stop):
    return {v for op in ops[start:stop] for v in op.srcs if v < 32 + start}


def bindings(values, trace, offers):
    by_poly = {}
    for v in sorted(values):
        by_poly.setdefault(trace.polynomials[v], []).append(v)
    if by_poly.keys() - offers.keys():
        return None
    return {v: options[-1 - min(age, len(options) - 1)]
            for key, needs in by_poly.items()
            for options in (offers[key],)
            for age, v in enumerate(reversed(needs))}


def append_fragment(ops, fragment, mapping):
    for op in fragment:
        dest = 32 + len(ops)
        ops.append(ea.SSAOp(op.code, dest, tuple(mapping[v] for v in op.srcs)))
        mapping[op.dest] = dest


def double_join(outer, a, middle, b, c, d, needs):
    first_offers = a.available | a.live
    m = bindings(needs, middle, first_offers)
    if m is None:
        return None
    ops = list(outer.program.ops[:a.index])
    append_fragment(ops, middle.program.ops[b.index:c.index], m)
    available = {key: list(vs) for key, vs in a.available.items()}
    for op in middle.program.ops[b.index:c.index]:
        available.setdefault(middle.polynomials[op.dest], []).append(m[op.dest])
    for key, values in c.live.items():
        mapped = tuple(dict.fromkeys(m[v] for v in values if v in m))
        if mapped:
            available[key] = mapped
    s = bindings((v for values in d.live.values() for v in values), outer, available)
    if s is None:
        return None
    append_fragment(ops, outer.program.ops[d.index:], s)
    return ea.canonicalize_ssa(ea.SSAProgram(ops, tuple(s[v] for v in outer.program.outputs)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seeds", nargs="*", default=["control", "0381", "0393", "0406", "0419"])
    parser.add_argument("--seconds", type=float, default=140)
    args = parser.parse_args()
    traces, seen = find_traces(args.seeds)
    for left, right in permutations(traces, 2):
        for signature, cuts in left.cuts_by_products():
            if not 0 < len(signature) < 64:
                continue
            for a, b in product(cuts, right.cuts.get(signature, ())):
                p = join(left, a, right, b, "newest")
                if p is not None:
                    seen.add(fingerprint(p))
    stats = Counter()
    best = None
    limit = time.monotonic() + args.seconds
    for outer, middle in permutations(traces, 2):
        local = Counter()
        common = [key for key in outer.cuts if key in middle.cuts and 0 < len(key) < 64]
        for start, stop in combinations(common, 2):
            if len(stop) - len(start) < 4:
                continue
            for b, c in product(middle.cuts[start], middle.cuts[stop]):
                if time.monotonic() >= limit:
                    stats.update(local)
                    print("partial", outer.name, middle.name, dict(local), flush=True)
                    print("timeout", dict(stats), "best", best, flush=True)
                    return
                needs = fragment_needs(middle.program.ops, b.index, c.index)
                for a, d in product(outer.cuts[start], outer.cuts[stop]):
                    local["aligned"] += 1
                    p = double_join(outer, a, middle, b, c, d, needs)
                    if p is None:
                        local["missing polynomial"] += 1
                        continue
                    key = fingerprint(p)
                    if key in seen:
                        local["duplicate"] += 1
                        continue
                    seen.add(key)
                    local["distinct"] += 1
                    floor, scale = certified_floor(p)
                    lower = (floor + scale - 1) // scale
                    if lower >= 665:
                        local["664 excluded by integer prices"] += 1
                    else:
                        local["below cutoff by LP"] += 1
                    if best is not None and lower >= best:
                        continue
                    loc, cost, exact = ea.solve_tier_exact(p, max_tier=8, time_limit=4)
                    if loc is None:
                        local["allocator unresolved"] += 1
                        continue
                    if best is None or cost < best:
                        ir = ea.emit_ir_from_ssa(p, loc)
                        assert ea.verify_and_score_ir(ir) == cost
                        best = cost
                        (WORK / "two_seams.ir").write_text(ir)
                        print("witness", cost, lower, exact, outer.name, a.index, d.index,
                              middle.name, b.index, c.index, len(start), len(stop), flush=True)
        stats.update(local)
        print(outer.name, middle.name, dict(local), flush=True)
    print("total", dict(stats), "best", best, flush=True)


if __name__ == "__main__":
    main()
