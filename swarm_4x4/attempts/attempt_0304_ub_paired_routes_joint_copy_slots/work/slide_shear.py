"""Exhaustively slide each of two shear instructions, with its dependencies fixed."""
import argparse
from collections import Counter
from pathlib import Path

from align_shear import emit, floor
from output_shear import ea

WORK = Path(__file__).resolve().parent


def shear_nodes(trace):
    linear = set(range(32))
    nodes = {}
    for op in trace.ops:
        if op.code == "copy" and op.srcs[0] in linear:
            linear.add(op.dest)
        if op.code == "add" and all(s in linear for s in op.srcs):
            linear.add(op.dest)
            nodes["form"] = op.dest
        if op.code == "sub":
            nodes["correction"] = op.dest
    assert nodes.keys() == {"form", "correction"}
    return nodes


def slides(trace, node):
    rest = [op for op in trace.ops if op.dest != node]
    moving = next(op for op in trace.ops if op.dest == node)
    positions = {op.dest: i for i, op in enumerate(rest)}
    left = max((positions.get(v, -1) + 1 for v in moving.srcs), default=0)
    right = min((i for i, op in enumerate(rest) if node in op.srcs), default=len(rest))
    for cut in range(left, right+1):
        ops = rest[:cut] + [moving] + rest[cut:]
        yield cut, ea.canonicalize_ssa(ea.SSAProgram(ops, trace.outputs))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="enumerate paired positions on expanded witness")
    args = parser.parse_args()
    starts = ("expanded",) if args.full else ("expanded", "prefix", "align", "donor")
    orderings = [("form", "correction")]
    if not args.full:
        orderings.append(("correction", "form"))
    witness = "full_slide.ir" if args.full else "slide.ir"
    metrics = Counter()
    seen = set()
    best = float("inf")
    min_bound = float("inf")
    for seed in starts:
        base, _ = ea.parse_ir_to_ssa((WORK/(seed+".ir")).read_text())
        for first, second in orderings:
            intermediates = []
            for cut, trace in slides(base, shear_nodes(base)[first]):
                bound = 0 if args.full else floor(trace)
                intermediates.append((bound, cut, trace))
                metrics["first_positions"] += 1
            if not args.full:
                intermediates = sorted(intermediates, key=lambda row: row[:2])[:4]
            for _, first_cut, intermediate in intermediates:
                for second_cut, trace in slides(intermediate, shear_nodes(intermediate)[second]):
                    signature = tuple(trace.ops), trace.outputs
                    if signature in seen:
                        continue
                    seen.add(signature)
                    bound = floor(trace)
                    min_bound = min(min_bound, bound)
                    metrics["distinct"] += 1
                    metrics["excluded_664"] += bound > 664
                    if bound >= best:
                        continue
                    best = emit(trace, witness, bound)
                    print("best", best, bound, seed, (first, first_cut), (second, second_cut),
                          flush=True)
    print("summary", dict(metrics), "minimum floor", min_bound, "best", best, flush=True)


if __name__ == "__main__":
    main()
