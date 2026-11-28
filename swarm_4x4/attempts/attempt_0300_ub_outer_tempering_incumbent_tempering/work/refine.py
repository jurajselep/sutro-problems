"""Retiming sweep over split mixed-form placement and shared correction birth."""
import argparse
import ast
from itertools import product
from rectangle import (
    HERE, build, emit_ir_from_ssa, solve_tier_exact, verify_and_score_ir,
)


def run(seed, split):
    rows, cols, inners, first_anchor, decode, policy, timing, sign = ast.literal_eval(
        (HERE / f"{seed}.txt").read_text()
    )
    cells = [4*i+j for i,j in product(rows, cols)]
    tag = f"{'split' if split else 'retimed'}-{seed}"
    tried = set()
    best = float("inf")
    best_config = None
    unresolved = 0

    def experiment(anchor, mode, route, correction, forms, moves):
        nonlocal best, best_config, unresolved
        trace = build(rows, cols, inners, anchor, mode, route, timing, sign,
                      moves, form_anchor=forms, correction_timing=correction)
        key = (tuple(trace.ops), trace.outputs)
        if key in tried:
            return
        tried.add(key)
        cutoff = None if best_config is None else best
        address, score, exact = solve_tier_exact(trace, cutoff=cutoff, time_limit=0.6)
        if not exact and (cutoff is None or score < cutoff):
            unresolved += 1
        if address is not None and score < best:
            ir = emit_ir_from_ssa(trace, address)
            assert verify_and_score_ir(ir) == score
            best = score
            best_config = (anchor, mode, route, correction, forms, moves)
            (HERE / f"{tag}.ir").write_text(ir)
            (HERE / f"{tag}.txt").write_text(repr(best_config)+"\n")
            print(f"BEST n={len(tried)} {score=} {best_config=}", flush=True)

    experiment(first_anchor, decode, policy, None, None, {})
    modes = ("row-first", "column-first") if split else ("inline", "root")
    for anchor, mode, route, forms, (row, col) in product(
            range(2), modes, ("cheap", "latest", "live"),
            (None, (0,1), (1,0)), product(("early","mixed","decode"), repeat=2)):
        experiment(anchor, mode, route, (row,col), forms, {})
    if split and len(cells) == 6:
        for mask, mode in product(range(1 << len(cells)), modes):
            anchors = {cell:(mask >> index) & 1 for index,cell in enumerate(cells)}
            experiment(anchors, mode, policy, None, None, {})
    print(f"GRID n={len(tried)} {best=} {unresolved=}", flush=True)

    for _ in range(3):
        previous = best
        for cell in cells:
            anchor, mode, route, correction, forms, moves = best_config
            if isinstance(anchor, int):
                anchor = dict.fromkeys(cells, anchor)
            for new_anchor, offset in product(range(2), (-12,-8,-4,-2,0,2,4,8,12)):
                experiment(anchor | {cell:new_anchor}, mode, route, correction, forms,
                           moves | {cell:offset})
        if previous == best:
            break
    print(f"FINAL n={len(tried)} {best=} {unresolved=}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("seed")
    parser.add_argument("--split", action="store_true")
    args = parser.parse_args()
    run(args.seed, args.split)
