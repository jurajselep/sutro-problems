"""Exact-tier descent on the adjoint reductions and regenerated stage positions."""
from collections import Counter, defaultdict
import random
import time
import sys
from pathlib import Path

from adjoint import (WORK, SSAProgram, parse_ir_to_ssa, canonicalize_ssa, measure)
from exact_alloc import rebuild_reduction_trees, decompile_semantics, verify_and_score_ir

def alternatives(program):
    ops = program.ops
    positions = {op.dest: i for i, op in enumerate(ops)}
    readers = defaultdict(list)
    for i, op in enumerate(ops):
        for s in op.srcs:
            readers[s].append(i)
    for idx, op in enumerate(ops):
        if op.code == "mul":
            continue
        first = max((positions.get(v, -1) for v in op.srcs)) + 1
        last = min(readers.get(op.dest, [len(ops)])) - 1
        for gap in range(max(first, idx-12), min(last, idx+12)+1):
            if gap != idx:
                reordered = ops.copy()
                reordered.insert(gap, reordered.pop(idx))
                yield (op.code, idx, gap), SSAProgram(reordered, program.outputs)
    semantics = decompile_semantics(program)
    quadratic_copy = {semantics[op.dest][1] for op in ops
                      if op.code == "copy" and semantics[op.dest][0] == "C"}
    for output in range(16):
        if output in quadratic_copy:
            continue
        for tree in range(15):
            for delays in ((0,0,0), (0,0,4), (0,2,0), (2,0,0)):
                yield ("tree", output, tree, delays), rebuild_reduction_trees(
                    program, {output: (tree, *delays)})

def run(path, seconds):
    program, _ = parse_ir_to_ssa(path.read_text())
    rng = random.Random(11704)
    start = time.monotonic()
    best = verify_and_score_ir(path.read_text())
    seen = set()
    counts = Counter()
    while time.monotonic() - start < seconds:
        trials = list(alternatives(program))
        rng.shuffle(trials)
        winner = None
        for desc, candidate in trials:
            if time.monotonic() - start > seconds:
                break
            candidate = canonicalize_ssa(candidate)
            signature = tuple(candidate.ops), candidate.outputs
            if signature in seen:
                continue
            seen.add(signature)
            counts[desc[0]] += 1
            score, exact, ir = measure(candidate, .25, best)
            if ir and score < best:
                best = score
                winner = candidate
                (WORK / "retime_best.ir").write_text(ir)
                print("BEST", score, exact, desc, flush=True)
        if winner is None:
            break
        program = winner
    print("DONE", best, dict(counts), flush=True)

if __name__ == "__main__":
    run(Path(sys.argv[1]), float(sys.argv[2]))
