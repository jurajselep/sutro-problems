"""Replay integer capacity prices, allowing arbitrarily high unpriced tiers."""
import argparse
import ast
from collections import Counter
from itertools import permutations, product, combinations

from shear import (
    base, extract_liveness_and_cliques, make_trace, parse_ir_to_ssa, here,
)
from price_boundary import SCALE, price
from slide import legal_slides, shear_nodes
from sparse import copy_descendants, replica_groups

def unrestricted_bound(trace):
    prices = []
    status, _, _ = price(trace, check_integer=False, capture=prices.extend)
    if status != "dual":
        raise ValueError(f"No candidate capacity prices: {status}")
    count, _, _, weights, cliques, _ = extract_liveness_and_cliques(trace)
    cliques = {tuple(clique) for clique in cliques}
    reduced = [[w * tier * SCALE for tier in range(1, 10)] for w in weights]
    total_price = 0
    for clique, tier, capacity, multiplier in prices:
        assert clique in cliques and 0 <= tier < 8 and capacity == 2 * tier + 1
        assert multiplier >= 0
        total_price += capacity * multiplier
        for v in clique:
            reduced[v][tier] += multiplier
    # Tier 9 and all higher tiers carry zero price. Tier 9 is consequently
    # enough to represent the minimum of their reduced costs for each value.
    certificate = sum(min(reduced[v]) for v in range(count)) - total_price
    return (certificate + SCALE - 1) // SCALE

def logged_masks(mode):
    groups = replica_groups(with_versions=True)
    descendants = copy_descendants()
    for line in (here / f"{mode}.log").read_text().splitlines():
        head, rest = line.split("[", 1)
        body, tail = rest.split("]", 1)
        k, l = map(int, head.split())
        cells = set(ast.literal_eval(f"[{body}]"))
        capture = tail.split()[0]
        rows = tuple(sorted({i for i, _ in cells}))
        cols = tuple(sorted({j for _, j in cells}))
        forbidden = set()
        if mode == "prune":
            for value, mask in groups["A", k] | groups["B", l]:
                if mask <= cells:
                    forbidden.update(descendants[value])
        yield make_trace(rows, cols, k, l, capture, "alive",
                         cells=cells, forbidden=forbidden)

def slide_bounds():
    for name in ("rectangles", "slide"):
        trace, _ = parse_ir_to_ssa((here / f"best-{name}.ir").read_text())
        consumer_counts = Counter(src for op in trace.ops for src in op.srcs)
        plans = set()
        for value, *forms in shear_nodes(trace):
            plans.update((node,) for node in (value, *forms))
            side_nodes = tuple(form for form in forms if consumer_counts[form] == 1)
            if side_nodes:
                plans.add((value, *side_nodes))
        candidates = {tuple(trial.ops): trial for nodes in sorted(plans)
                      for trial in legal_slides(trace, nodes)}
        bounds = [unrestricted_bound(trial) for trial in candidates.values()]
        print(name, "slides", len(bounds), "min", min(bounds), flush=True)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=("latest", "earlier", "witnesses", "sparse", "prune", "slides"))
    options = parser.parse_args()
    if options.mode == "witnesses":
        for name in ("base", "full", "rectangles", "slide", "sparse", "prune"):
            trace = base if name == "base" else parse_ir_to_ssa(
                (here / f"best-{name}.ir").read_text()
            )[0]
            print(name, unrestricted_bound(trace), flush=True)
        return
    if options.mode == "slides":
        slide_bounds()
        return
    if options.mode in ("sparse", "prune"):
        bounds = [unrestricted_bound(trace) for trace in logged_masks(options.mode)]
        print(options.mode, "count", len(bounds), "min", min(bounds), flush=True)
        return
    indices = range(4)
    subsets = [s for size in range(1, 5) for s in combinations(indices, size)]
    counts = Counter()
    for rows, cols, (k, l) in product(subsets, subsets, permutations(indices, 2)):
        trace = make_trace(rows, cols, k, l, options.mode, "alive")
        bound = unrestricted_bound(trace)
        counts[bound] += 1
        if bound <= 674 or sum(counts.values()) % 300 == 0:
            print(rows, cols, k, l, bound, sum(counts.values()), min(counts), flush=True)
    print("count", sum(counts.values()), "min", min(counts),
          "at_or_below_674", sum(n for cost, n in counts.items() if cost <= 674),
          flush=True)

if __name__ == "__main__":
    main()
