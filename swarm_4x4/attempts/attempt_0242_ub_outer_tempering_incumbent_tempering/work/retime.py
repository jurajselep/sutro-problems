"""Retiming neighborhoods around donor/receiver cancellation chains."""
import argparse
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path

from encode import (
    HERE, SSAProgram, canonicalize_ssa, emit_ir_from_ssa, extract_liveness_and_cliques,
    parse_ir_to_ssa, solve_tier_exact, verify_and_score_ir,
)
from extend import unrestricted_bound


def packets(trace):
    lookup = {op.dest: op for op in trace.ops}
    for decode in (op for op in trace.ops if op.code == "sub"):
        left, donor = map(lookup.get, decode.srcs)
        if left.code != "mul" or donor.code != "mul":
            continue
        form, = [lookup[src] for src in left.srcs
                 if src in lookup and lookup[src].code == "add"]
        parent = next((op for op in trace.ops if decode.dest in op.srcs), None)
        nodes = [form, left, donor, decode]
        if parent:
            nodes.append(parent)
        for size in range(1, len(nodes) + 1):
            for subset in combinations(nodes, size):
                for ordering in permutations(subset):
                    if all(src not in {later.dest for later in ordering[i+1:]}
                           for i, node in enumerate(ordering) for src in node.srcs):
                        yield ordering


def slides(trace, packet):
    values = {op.dest for op in packet}
    rest = [op for op in trace.ops if op.dest not in values]
    positions = {op.dest: index for index, op in enumerate(rest)}
    earliest = max((positions.get(src, -1) + 1 for op in packet for src in op.srcs),
                   default=0)
    latest = next((index for index, op in enumerate(rest)
                   if any(src in values for src in op.srcs)), len(rest))
    for gap in range(earliest, latest + 1):
        yield canonicalize_ssa(SSAProgram(rest[:gap] + list(packet) + rest[gap:], trace.outputs))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    opts = parser.parse_args()
    seed = opts.input.read_text()
    base, _ = parse_ir_to_ssa(seed)
    best = verify_and_score_ir(seed)
    seen = set()
    histogram = Counter()
    unique_traces = set()
    for packet in packets(base):
        for trial in slides(base, packet):
            sig = (tuple(trial.ops), trial.outputs)
            if sig in unique_traces:
                continue
            unique_traces.add(sig)
            _, _, _, reads, cliques, _ = extract_liveness_and_cliques(trial)
            sig = (tuple(reads), tuple(sorted(map(tuple, cliques))))
            if sig in seen:
                continue
            seen.add(sig)
            bound = unrestricted_bound(trial)
            histogram[bound] += 1
            if bound is not None and bound >= best:
                continue
            allocation, score, exact = solve_tier_exact(trial, max_tier=8, time_limit=2)
            print([node.code for node in packet], "bound", bound, "score", score, exact, flush=True)
            if allocation and score < best:
                best = score
                ir = emit_ir_from_ssa(trial, allocation)
                assert verify_and_score_ir(ir) == score
                opts.output.write_text(ir)
    print("unique_traces", len(unique_traces), "unique_liveness", len(seen),
          "min_bound", min(k for k in histogram if k is not None),
          "open", histogram[None], "best", best, flush=True)


if __name__ == "__main__":
    main()
