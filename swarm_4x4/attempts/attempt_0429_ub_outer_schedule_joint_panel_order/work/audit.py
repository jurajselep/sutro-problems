"""Rebuild selected experiments and certify a cutoff by integer replay."""
import argparse
import json

import numpy as np

from probe import Anchor, WORK, ea, score


def integer_floor(pg):
    n, _, _, reads, cliques, peak = ea.extract_liveness_and_cliques(pg)
    # Collapsing every tier >= 8 to an unlimited tier 8 relaxes the problem.
    tiers = 8
    scale = 1_000_000
    rows, cols, capacities = [], [], []
    for clique in cliques:
        for t in range(tiers - 1):
            capacity = 2*t + 1
            if capacity >= len(clique):
                break
            rows.extend([len(capacities)] * len(clique))
            cols.extend(v*tiers + t for v in clique)
            capacities.append(capacity)
    capacity = np.asarray(capacities, dtype=np.int64)
    count = n*tiers
    upper = ea.coo_matrix(
        (np.ones(len(rows), dtype=np.int64), (rows, cols)),
        shape=(len(capacity), count),
    ).tocsc()
    equal = ea.coo_matrix(
        (np.ones(count, dtype=np.int64),
         (np.repeat(np.arange(n), tiers), np.arange(count))),
        shape=(n, count),
    ).tocsc()
    weights = (np.asarray(reads)[:, None] * np.arange(1, tiers+1)).ravel()
    solution = ea.linprog(weights, A_ub=upper, b_ub=capacity,
                          A_eq=equal, b_eq=np.ones(n), bounds=(0, None), method="highs")
    assert solution.success
    prices = np.rint(-solution.ineqlin.marginals * scale).astype(np.int64)
    prices = np.maximum(prices, 0)
    reduced = weights*scale + upper.T @ prices
    numerator = int(reduced.reshape(n, tiers).min(axis=1).sum() - capacity @ prices)
    return (numerator + scale - 1)//scale


def build(anchor, row, control=False):
    return anchor.build(row["pairs"], row["decode"], row["prep"], row["route"], control)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("names", nargs="+")
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--all", action="store_true")
    selection.add_argument("--unresolved", action="store_true")
    args = parser.parse_args()
    anchor = Anchor((WORK/"control.ir").read_text())
    assert integer_floor(anchor.base) <= 665
    for name in args.names:
        if args.all or args.unresolved:
            records = (WORK / (name+".log")).read_text().splitlines()
            rows = [json.loads(line) for line in records if line.startswith("{")]
            floors = []
            for row in rows:
                if args.unresolved and row.get("optimal") is not False:
                    continue
                floor = integer_floor(build(anchor, row))
                floors.append(floor)
                if args.unresolved:
                    print(name, "timed allocation", row, "integer floor", floor, flush=True)
            print(name, "integer replay", len(floors), "min floor", min(floors, default=None),
                  "open at 664", sum(floor <= 664 for floor in floors), flush=True)
        best = json.loads((WORK / (name+"_best.json")).read_text())
        trace = build(anchor, best)
        cost, exact, ir, peak = score(trace, 15)
        assert exact and cost == best["cost"]
        assert ir == (WORK / (name+"_best.ir")).read_text()
        matched = build(anchor, best, control=True)
        control_cost, control_exact, control_ir, _ = score(matched, 15)
        assert control_exact
        (WORK/(name+"_matched.ir")).write_text(control_ir)
        print(name, "witness cost", cost, "peak", peak, "same-cut matched cost",
              control_cost, "witness floor", integer_floor(trace), flush=True)
        print(name, "matching", {str(key): val for key, val in anchor.products.items()
                                 if any(val in pair for pair in best["pairs"])}, flush=True)
        old = anchor.base
        _, birth, end, reads, _, _ = ea.extract_liveness_and_cliques(old)
        for donor, target in best["pairs"]:
            old_op = old.ops[target]
            print("donor", donor, "target", target,
                  "target operands", [(anchor.root[v], birth[v], end[v], reads[v])
                                      for v in old_op.srcs])
        for label, raw in [("dispatch", (WORK/"control.ir").read_text()),
                           ("rewrite", ir), ("matched", control_ir)]:
            pg, addr = ea.parse_ir_to_ssa(raw)
            cost_by_op = {}
            for code in ("mul", "copy", "add", "sub"):
                cost_by_op[code] = sum(ea.addr_cost(addr[s]) for op in pg.ops
                                       if op.code == code for s in op.srcs)
            cost_by_op["exit"] = sum(ea.addr_cost(addr[v]) for v in pg.outputs)
            print(label, cost_by_op, flush=True)


if __name__ == "__main__":
    main()
