"""Slide transformed product/form pairs as units across legal liveness cuts."""
import argparse
from collections import Counter
from pathlib import Path

from shear import (
    SSAProgram, canonicalize_ssa, emit_ir_from_ssa, parse_ir_to_ssa,
    solve_tier_exact, verify_and_score_ir,
)

def shear_nodes(trace):
    linear = set(range(32))
    formed = set()
    affected = []
    for op in trace.ops:
        if op.code != "mul" and all(src in linear for src in op.srcs):
            linear.add(op.dest)
            if op.code in ("add", "sub"):
                formed.add(op.dest)
        if op.code == "mul" and formed.intersection(op.srcs):
            affected.append((op.dest, *sorted(formed.intersection(op.srcs))))
    return affected

def legal_slides(trace, nodes):
    selected = set(nodes)
    moved = [op for op in trace.ops if op.dest in selected]
    kept = [op for op in trace.ops if op.dest not in selected]
    needed = {src for op in moved for src in op.srcs} - selected
    lo = 0
    hi = len(kept)
    for slot, op in enumerate(kept):
        if op.dest in needed:
            lo = slot + 1
        if selected.intersection(op.srcs):
            hi = min(hi, slot)
    for slot in range(lo, hi + 1):
        ops = kept[:slot] + moved + kept[slot:]
        if ops != trace.ops:
            yield canonicalize_ssa(SSAProgram(ops, trace.outputs))

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("ir", type=Path)
    parser.add_argument("output", type=Path)
    opts = parser.parse_args()
    text = opts.ir.read_text()
    best_prog, _ = parse_ir_to_ssa(text)
    best = verify_and_score_ir(text)
    opts.output.write_text(text)
    for turn in range(4):
        start = best_prog
        consumers = Counter(src for op in start.ops for src in op.srcs)
        legal = 0
        plans = set()
        for value, *forms in shear_nodes(start):
            plans.update((node,) for node in (value, *forms))
            movable = tuple(form for form in forms if consumers[form] == 1)
            if movable:
                plans.add((value, *movable))
        seen = set()
        for nodes in sorted(plans):
            for trial in legal_slides(start, nodes):
                key = tuple(trial.ops)
                if key in seen:
                    continue
                seen.add(key)
                legal += 1
                assignment, cost, exact = solve_tier_exact(
                    trial, cutoff=best, max_tier=8, time_limit=1
                )
                if assignment and cost < best:
                    best_prog, best = trial, cost
                    text = emit_ir_from_ssa(best_prog, assignment)
                    assert verify_and_score_ir(text) == best
                    opts.output.write_text(text)
                    print(turn, "improved", best, exact, nodes, flush=True)
        print(turn, "tried", legal, "best", best, flush=True)
        if start is best_prog:
            break

if __name__ == "__main__":
    main()
