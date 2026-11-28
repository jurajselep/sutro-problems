"""Use rational clique prices to certify the exchange sweep at every tier."""
import argparse
from collections import Counter

from exchange import WORK, cases, transform
from exact_alloc import (
    emit_ir_from_ssa, extract_liveness_and_cliques, np, parse_ir_to_ssa,
    solve_tier_exact, verify_and_score_ir,
)
from price_boundary import SCALE, price


def bound(trace):
    rows = []
    status, _, _ = price(trace, check_integer=False, capture=rows.extend)
    if status != "dual":
        return 664
    n, _, _, weights, cliques, _ = extract_liveness_and_cliques(trace)
    cliques = {tuple(c) for c in cliques}
    costs = SCALE * np.asarray(weights, dtype=np.int64)[:, None] * np.arange(1, 10)
    deductions = 0
    for clique, tier, cap, multiplier in rows:
        assert clique in cliques and 0 <= tier < 8
        assert cap == 2 * tier + 1 and multiplier >= 0
        costs[list(clique), tier] += multiplier
        deductions += cap * multiplier
    # Tier 9 is unpriced and represents all higher tiers in the minimum.
    numerator = int(costs.min(axis=1).sum()) - deductions
    return (numerator + SCALE - 1) // SCALE


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=("partial", "quadratic", "endpoints"))
    parser.add_argument("--limit", type=int)
    args = parser.parse_args()
    program, _ = parse_ir_to_ssa((WORK / "control.ir").read_text())
    if args.mode == "partial":
        menu = [p for p in cases(program, True)
                if all(program.ops[v - 32].code == "add" for v in p[:2])
                and p[0] not in program.outputs]
    else:
        menu = cases(program, args.mode == "quadratic")
    print("mode", args.mode, "menu", len(menu), flush=True)
    menu = menu[:args.limit]
    minimum_bound = float("inf")
    best_score = float("inf")
    counts = Counter()
    seen = {}
    for i, plan in enumerate(menu, 1):
        trace = transform(program, plan, "sum")
        _, _, _, weights, cliques, _ = extract_liveness_and_cliques(trace)
        signature = tuple(weights), tuple(sorted(tuple(c) for c in cliques))
        floor = seen.get(signature)
        if floor is None:
            floor = seen[signature] = bound(trace)
            if floor < best_score:
                addresses, score, _ = solve_tier_exact(trace, max_tier=8, time_limit=3)
                if addresses and score < best_score:
                    best_score = score
                    print("best", i, plan, score, "bound", floor, flush=True)
                    for kind in ("sum", "single", "double"):
                        variant = transform(program, plan, kind)
                        assignment, value, _ = solve_tier_exact(variant, max_tier=8, time_limit=3)
                        assert assignment
                        ir = emit_ir_from_ssa(variant, assignment)
                        assert verify_and_score_ir(ir) == value
                        certificate = bound(variant)
                        (WORK / f"{args.mode}-{kind}.ir").write_text(ir)
                        print(kind, value, "bound", certificate, flush=True)
        counts[floor] += 1
        minimum_bound = min(minimum_bound, floor)
        if i % 1000 == 0:
            print("progress", i, len(seen), minimum_bound, best_score, flush=True)
    print("done", sum(counts.values()), len(seen), minimum_bound, best_score,
          sorted(counts.items()), flush=True)


if __name__ == "__main__":
    main()
