"""Exhaust independent equal-polynomial source choices at a selected pair of cuts."""
import argparse
from collections import Counter, defaultdict
from itertools import combinations, product
from math import prod

from twist import WORK, action_data, ea, certified_floor, one_cut_equivalent

RECIPES = {
    "primitive": (14, 43, None, ((0,1,2,3), (0,1,2,3), (0,2,1,3), False)),
    "fiber": (3, 9, 0, ((0,1,3,2), (0,1,2,3), (0,1,2,3), False)),
}


def boundary_menu(parent, tags, transformed, left, right, release_unchanged):
    actual = {v: tags[v] for v in range(32)}
    available = defaultdict(list)
    for v, tag in actual.items():
        available[tag].append(v)
    menu = []

    def offer(v, expected, eligible):
        candidates = available[expected]
        assert candidates
        default = v if actual[v] == expected else candidates[-1]
        if actual[v] != expected or (eligible and release_unchanged):
            return (default, *(other for other in reversed(candidates) if other != default))
        return (default,)

    for i, op in enumerate(parent.ops):
        middle = left <= i < right
        expected = transformed if middle else tags
        for v in op.srcs:
            crosses = (middle and v < 32 + left) or (
                i >= right and 32 + left <= v < 32 + right
            )
            menu.append(offer(v, expected[v], crosses))
        actual[op.dest] = expected[op.dest]
        available[actual[op.dest]].append(op.dest)
    for v in parent.outputs:
        menu.append(offer(v, tags[v], 32 + left <= v < 32 + right))
    return menu


def profiles(menu, max_deviations):
    choice_slots = [i for i, choices in enumerate(menu) if len(choices) > 1]
    default = [choices[0] for choices in menu]
    for count in range(min(len(choice_slots), max_deviations) + 1):
        for altered in combinations(choice_slots, count):
            for overrides in product(*(menu[i][1:] for i in altered)):
                result = default.copy()
                for i, value in zip(altered, overrides, strict=True):
                    result[i] = value
                yield result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("recipe", choices=RECIPES)
    parser.add_argument("--release-unchanged", action="store_true")
    parser.add_argument("--max-deviations", type=int, default=200)
    args = parser.parse_args()
    ir = (WORK / "control.ir").read_text()
    p, _ = ea.parse_ir_to_ssa(ir)
    p = ea.canonicalize_ssa(p)
    tags = ea.decompile_semantics(p)
    order = tuple((c//4, m.bit_length()-1, c%4)
                  for _,c,m in (tags[op.dest] for op in p.ops if op.code == "mul"))
    left,right,layer,sym = RECIPES[args.recipe]
    moved, transformed = action_data(sym,layer,order,tags)
    a = sum(op.code == "mul" for op in p.ops[:left])
    b = sum(op.code == "mul" for op in p.ops[:right])
    assert set(moved[a:b]) == set(order[a:b])
    assert not one_cut_equivalent(order, order[:a] + moved[a:b] + order[b:])
    menu = boundary_menu(p,tags,transformed,left,right,args.release_unchanged)
    print("menu", prod(map(len,menu)), "branch sizes", [len(m) for m in menu if len(m)>1],
          flush=True)
    seen = set()
    stats = Counter()
    floor = float("inf")
    best = float("inf")
    for profile in profiles(menu, args.max_deviations):
        stats["profiles"] += 1
        values = iter(profile)
        ops = [ea.SSAOp(op.code, op.dest, tuple(next(values) for _ in op.srcs)) for op in p.ops]
        trace = ea.canonicalize_ssa(ea.SSAProgram(ops, tuple(values)))
        key = tuple((op.code, tuple(sorted(op.srcs))) for op in trace.ops), trace.outputs
        if key in seen:
            continue
        seen.add(key)
        assert ea.verify_classical_ssa(trace)
        stats["distinct"] += 1
        n,d = certified_floor(trace)
        lower = (n+d-1)//d
        floor = min(floor,lower)
        if lower >= 665:
            stats["664 excluded"] += 1
        if lower >= best:
            continue
        location, cost, exact = ea.solve_tier_exact(trace,max_tier=8,time_limit=4)
        if location is not None and cost < best:
            best = cost
            result = ea.emit_ir_from_ssa(trace,location)
            assert ea.verify_and_score_ir(result) == cost
            (WORK / f"routes_{args.recipe}.ir").write_text(result)
            print("witness",cost,lower,exact,stats["profiles"],flush=True)
        if best < 665:
            break
        if stats["distinct"] % 500 == 0:
            print("progress",dict(stats),floor,best,flush=True)
    print("total",dict(stats),"floor",floor,"best",best,flush=True)


if __name__ == "__main__":
    main()
