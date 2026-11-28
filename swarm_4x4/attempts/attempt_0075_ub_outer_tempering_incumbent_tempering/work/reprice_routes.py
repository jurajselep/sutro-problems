"""Enumerate alternate SSA routes for existing aliases on native search traces."""
import argparse
from collections import defaultdict
from pathlib import Path
from time import monotonic

from exact_alloc import (
    SSAOp, SSAProgram, canonicalize_ssa, decompile_semantics, emit_ir_from_ssa,
    parse_ir_to_ssa, solve_tier_exact, verify_and_score_ir,
)


def variants(program, addresses):
    tags = decompile_semantics(program)
    aliases = defaultdict(list)
    for value, tag in tags.items():
        if tag[0] in ("A", "B"):
            aliases[tag].append(value)
    edits = defaultdict(list)
    for i, op in enumerate(program.ops):
        for j, prior in enumerate(op.srcs):
            for source in aliases.get(tags[prior], []):
                if source != prior and source < op.dest:
                    # Rank alternatives by home-cost distance, but also allow extension
                    # of a cheaper replica beyond its current physical overwrite.
                    edits[tags[prior]].append((i, j, source, abs(addresses[source] - addresses[prior])))
    edits = {tag: sorted(values, key=lambda e: e[3]) for tag, values in edits.items()}

    def change(selected):
        ops = list(program.ops)
        for i, j, source, _ in selected:
            op = ops[i]
            srcs = list(op.srcs)
            srcs[j] = source
            ops[i] = SSAOp(op.code, op.dest, tuple(srcs))
        return canonicalize_ssa(SSAProgram(ops, program.outputs))

    for values in edits.values():
        for edit in values:
            yield change([edit])
    for tag, values in edits.items():
        for i, first in enumerate(values):
            for second in values[i + 1:]:
                if first[:2] != second[:2]:
                    yield change([first, second])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("seconds", type=float)
    parser.add_argument("inputs", type=Path, nargs="+")
    args = parser.parse_args()
    started = monotonic()
    cache = set()
    paths = sorted(args.inputs, key=lambda p: verify_and_score_ir(p.read_text()))
    best = 665
    checked = exact = 0
    # Round-robin single changes and then paired changes over distinct schedule traces.
    traces = set()
    pending = []
    for path in paths:
        prog, addresses = parse_ir_to_ssa(path.read_text())
        key = repr(prog)
        if key in traces:
            continue
        traces.add(key)
        pending.append((path, variants(prog, addresses)))
    while pending and monotonic() - started < args.seconds:
        next_round = []
        for path, choices in pending:
            if monotonic() - started >= args.seconds:
                break
            prog = next(choices, None)
            if prog is None:
                continue
            next_round.append((path, choices))
            key = repr(prog)
            if key in cache:
                continue
            cache.add(key)
            assignment, score, optimal = solve_tier_exact(prog, max_tier=8, time_limit=0.45)
            checked += 1
            exact += optimal
            print(path, score, "optimal" if optimal else "unproved", flush=True)
            if assignment is not None and score < best:
                best = score
                ir = emit_ir_from_ssa(prog, assignment)
                assert verify_and_score_ir(ir) == score
                temp = args.output.with_suffix(".tmp")
                temp.write_text(ir)
                temp.replace(args.output)
                print("best", best, "seconds", monotonic() - started, "checked", checked, flush=True)
        pending = next_round
    print("DONE seconds", monotonic() - started, "checked", checked, "optimal", exact, "best", best)


if __name__ == "__main__":
    main()
