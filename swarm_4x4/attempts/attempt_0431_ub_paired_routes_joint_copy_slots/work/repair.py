"""Bridge a mismatched reduction frontier with a disjoint monomial cover."""
from collections import Counter
from itertools import combinations, permutations, product
import argparse
import time

from splice import WORK, certified_floor, ea, find_traces, fingerprint


def bridge_cases(left, a, right, b, missing):
    choices = []
    for goal in sorted(missing):
        target = set(goal)
        pieces = [key for key in a.available if set(key) < target]
        covers = [(p, q) for p, q in combinations(pieces, 2)
                  if set(p).isdisjoint(q) and set(p) | set(q) == target]
        if not covers:
            return
        choices.append((goal, covers))
    offers = a.available | a.live
    mapped = {}
    for key in b.live.keys() - missing:
        pool = offers[key]
        for age, v in enumerate(reversed(b.live[key])):
            mapped[v] = pool[-1 - min(age, len(pool) - 1)]
    needed = {v: k for k in missing for v in b.live[k]}
    for plans in product(*(covers for _, covers in choices)):
        routes = {goal: tuple(offers[key][-1] for key in pair)
                  for (goal, _), pair in zip(choices, plans, strict=True)}
        for eager in product((False, True), repeat=len(plans)):
            ops = list(left.program.ops[:a.index])
            mapping = dict(mapped)

            def insert(goal):
                new = 32 + len(ops)
                ops.append(ea.SSAOp("add", new, routes[goal]))
                mapping.update(dict.fromkeys(b.live[goal], new))

            for (goal, _), issue_now in zip(choices, eager, strict=True):
                if issue_now:
                    insert(goal)
            for op in right.program.ops[b.index:]:
                for s in op.srcs:
                    if s not in mapping:
                        insert(needed[s])
                v = 32 + len(ops)
                ops.append(ea.SSAOp(op.code, v, tuple(mapping[s] for s in op.srcs)))
                mapping[op.dest] = v
            for v in right.program.outputs:
                if v not in mapping:
                    insert(needed[v])
            outputs = tuple(mapping[v] for v in right.program.outputs)
            yield ea.canonicalize_ssa(ea.SSAProgram(ops, outputs)), plans, eager


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seeds", nargs="*", default=["control", "0381", "0393", "0406", "0419"])
    parser.add_argument("--seconds", type=float, default=160)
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
                missing = b.live.keys() - a.available.keys()
                if not 0 < len(missing) <= 2:
                    continue
                counters["mismatched frontier"] += 1
                for p, plans, eager in bridge_cases(left, a, right, b, missing):
                    counters["repaired joins"] += 1
                    key = fingerprint(p)
                    if key in seen:
                        counters["duplicate"] += 1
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
                        (WORK / "repair.ir").write_text(ir)
                        print("witness", cost, lower, exact, left.name, a.index,
                              right.name, b.index, len(signature), plans, eager,
                              flush=True)
        total.update(counters)
        print(left.name, right.name, dict(counters), flush=True)
    print("total", dict(total), "best", best, flush=True)


if __name__ == "__main__":
    main()
