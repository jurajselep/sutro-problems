"""Price all address tiers and exhaust form captures for singleton masks."""
import argparse
import ast
from collections import Counter
from itertools import product

from encode import (
    HERE, addr_cost, base, birth, cell_at, emit_ir_from_ssa,
    extract_liveness_and_cliques, make_trace, operand_at, products,
    solve_tier_exact, traces, verify_and_score_ir, versions,
)
from price_boundary import SCALE, price


def unrestricted_bound(trace):
    multipliers = []
    status, lower, _ = price(trace, check_integer=False, capture=multipliers.extend)
    if status != "dual":
        return None
    _, _, _, weights, cliques, _ = extract_liveness_and_cliques(trace)
    valid_cliques = set(map(tuple, cliques))
    costs = [[weight * tier * SCALE for tier in range(1, 10)] for weight in weights]
    rebate = 0
    for clique, tier, capacity, multiplier in multipliers:
        assert clique in valid_cliques and 0 <= tier < 8
        assert capacity == 2 * tier + 1 and multiplier >= 0
        rebate += capacity * multiplier
        for value in clique:
            costs[value][tier] += multiplier
    bound = sum(map(min, costs)) - rebate
    return (bound + SCALE - 1) // SCALE


def capture_choices(spec):
    side, donor, receiver, mask, positions = spec
    if mask.bit_count() != 1:
        return
    k = mask.bit_length() - 1
    deadline = min(products[cell_at(side, receiver, j), mask] for j in positions)
    tags = [operand_at(side, x, k) for x in (donor, receiver)]
    for sources in product(*(versions[tag] for tag in tags)):
        for gap in range(max(birth[src] for src in sources), deadline + 1):
            yield {k: (gap, sources)}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=("full", "partial", "root", "capture"))
    opts = parser.parse_args()
    best = float("inf")
    counts = Counter()
    cases = list(traces("full" if opts.mode == "full" else "partial"))
    if opts.mode == "capture":
        ranked = []
        for line in (HERE / "partial.log").read_text().splitlines():
            spec_text, score, _, _, copies = line.rsplit(" ", 4)
            spec = ast.literal_eval(spec_text)
            if spec[3].bit_count() == 1:
                ranked.append((int(score), int(copies), spec))
        cases = [
            entry[2] for side in ("A", "B")
            for entry in sorted(entry for entry in ranked if entry[2][0] == side)[:10]
        ]
    seen = set()
    for spec in cases:
        if opts.mode == "root" and spec[3] == 15:
            continue
        overrides_to_test = capture_choices(spec) if opts.mode == "capture" else (None,)
        for overrides in overrides_to_test:
            trace = make_trace(*spec, overrides=overrides, root_decode=opts.mode == "root")
            signature = (tuple(trace.ops), trace.outputs)
            if opts.mode == "capture":
                if signature in seen:
                    continue
                seen.add(signature)
            bound = unrestricted_bound(trace)
            counts[bound] += 1
            if bound is not None and bound >= best:
                continue
            allocation, score, exact = solve_tier_exact(trace, max_tier=8, time_limit=2)
            print(spec, overrides, "bound", bound, "score", score, exact, flush=True)
            if allocation and score < best:
                best = score
                ir = emit_ir_from_ssa(trace, allocation)
                assert verify_and_score_ir(ir) == score
                (HERE / f"priced-{opts.mode}.ir").write_text(ir)
    print("count", sum(counts.values()), "min_bound", min(k for k in counts if k is not None),
          "open", counts[None], "best", best, "histogram", sorted((k,n) for k,n in counts.items()
                                                                 if k is not None), flush=True)


if __name__ == "__main__":
    main()
