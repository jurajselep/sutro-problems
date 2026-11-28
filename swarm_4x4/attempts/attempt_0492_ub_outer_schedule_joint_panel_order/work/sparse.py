"""A three-product adjoint on the off-diagonal pair and one diagonal."""
import argparse
from itertools import combinations, product
import json

from block import TileProbe, WORK, score


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--same-indices", action="store_true")
    args = parser.parse_args()
    probe = TileProbe(WORK / "control.ir")
    seen = set()
    best = float("inf")
    changed_best = float("inf")
    sets = list(combinations(range(4), 2))
    for fixed, ids in product("AB", sets):
        inner_sets = (ids,) if args.same_indices else sets
        for inner, flip, line, omit_ix, route in product(
            inner_sets, (False, True), range(4), range(2), ("advance", "home")
        ):
            if not args.same_indices and inner == ids:
                continue
            contracted = inner[::-1] if flip else inner
            omit = ids[omit_ix], contracted[omit_ix]
            pg = probe.build(fixed, ids, (line,), route, contracted=contracted, omit=omit)
            key = tuple(pg.ops), pg.outputs
            if key in seen:
                continue
            seen.add(key)
            cost, exact, ir, peak = score(pg, 1.5)
            changed = pg != probe.base
            data = dict(changed=changed, fixed=fixed, ids=ids, contracted=contracted, line=line,
                        omit=omit, route=route, cost=cost, exact=exact, peak=peak)
            print(json.dumps(data), flush=True)
            if exact and cost < best:
                best = cost
                stem = "sparse-same" if args.same_indices else "sparse-mixed"
                (WORK / f"{stem}.ir").write_text(ir)
                (WORK / f"{stem}.json").write_text(json.dumps(data) + "\n")
            if changed and exact and cost < changed_best:
                changed_best = cost
                stem = "sparse-same-changed" if args.same_indices else "sparse-mixed-changed"
                (WORK / f"{stem}.ir").write_text(ir)
                (WORK / f"{stem}.json").write_text(json.dumps(data) + "\n")
    print("done", len(seen), best, changed_best, flush=True)


if __name__ == "__main__":
    main()
