"""Compare mixed correction rectangles to classical captures at the same anchors."""
import argparse
import ast
from collections import Counter
from itertools import combinations, product
from rectangle import (
    HERE, BASE, build, emit_ir_from_ssa, solve_tier_exact,
    verify_and_score_ir,
)
from price import unrestricted_bound


def run():
    assert unrestricted_bound(BASE) == 665
    family = Counter()
    best = {}
    projected_wins = 0
    delta = []
    original_min = {}
    projection_min = {}
    unresolved = 0
    for n_rows,n_cols in [(4,3), (2,3), (3,2), (3,3), (4,2), (2,4)]:
        for rows, cols, inner, anchor, decode in product(
                combinations(range(4), n_rows), combinations(range(4),n_cols),
                ((0,3),) if (n_rows,n_cols) == (4,3) else combinations(range(4),2),
                range(2), ("inline","root")):
            config = (rows, cols, inner, anchor, decode, "live", "decode", "sum")
            trace = build(*config)
            projected = build(*config, project=True)
            mixed_lower = unrestricted_bound(trace)
            scope = (n_rows,n_cols)
            family[scope] += 1
            for label, prog, minima in [("mixed", trace, original_min),
                                        ("projection", projected, projection_min)]:
                lower = mixed_lower if label == "mixed" else unrestricted_bound(prog)
                minima[scope] = min(minima.get(scope, 10000),lower)
                incumbent = best.get((label, scope), 10000)
                if lower >= incumbent and label == "mixed":
                    continue
                assignment, score, exact = solve_tier_exact(prog, time_limit=2)
                if assignment is None:
                    unresolved += 1
                    continue
                assert lower <= score, (lower, score, config)
                if label == "projection":
                    projected_wins += score < mixed_lower
                    delta.append(mixed_lower-score)
                if score < incumbent:
                    best[label,scope] = score
                    ir = emit_ir_from_ssa(prog, assignment)
                    assert verify_and_score_ir(ir) == score
                    name = f"{label}-{n_rows}-{n_cols}"
                    (HERE / f"{name}.ir").write_text(ir)
                    (HERE / f"{name}.txt").write_text(repr(config)+"\n")
                    print(f"best {label} {scope} {score} {config}", flush=True)
        print(f"COMPLETE {scope} n={family[scope]} mixed_bound={original_min[scope]} "
              f"mixed_score={best['mixed',scope]} projection_bound={projection_min[scope]} "
              f"projection_score={best['projection',scope]}", flush=True)
    print(f"TOTAL n={sum(family.values())} projection_strict_wins={projected_wins} "
          f"unresolved={unresolved} lower_margin_range={min(delta)}..{max(delta)}", flush=True)


def matched(witness):
    config = ast.literal_eval((HERE / f"{witness}.txt").read_text())
    trace = build(*config, project=True)
    assignment, score, exact = solve_tier_exact(trace, max_tier=8, time_limit=3)
    assert assignment is not None and exact and unrestricted_bound(trace) == score
    ir = emit_ir_from_ssa(trace, assignment)
    assert verify_and_score_ir(ir) == score
    (HERE / "same-footprint-projection.ir").write_text(ir)
    print(f"{score=} {config=}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--matched")
    args = parser.parse_args()
    if args.matched:
        matched(args.matched)
    else:
        run()
