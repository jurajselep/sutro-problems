"""Replace two incumbent input captures by alternating additive decodes."""
from collections import Counter, defaultdict
from pathlib import Path
import argparse
import sys

WORK = Path(__file__).resolve().parent
sys.path.insert(0, str(next(WORK.parent.parent.glob("attempt_0097*/work"))))
from exact_alloc import (
    SSAOp, SSAProgram, canonicalize_ssa, emit_ir_from_ssa,
    parse_ir_to_ssa, solve_tier_exact, verify_and_score_ir,
)


def analyze(program):
    owner = {v: v for v in range(32)}
    born = {v: -1 for v in range(32)}
    last = defaultdict(lambda: -1)
    captures = []
    for step, op in enumerate(program.ops):
        for source in op.srcs:
            last[source] = step
        if op.code == "copy":
            owner[op.dest] = owner[op.srcs[0]]
            born[op.dest] = step
            captures.append(step)
    return owner, born, last, captures


def build(program, first, second, gap, u, v, anchor, mode):
    x = program.ops[first].dest
    y = program.ops[second].dest
    parity = 32 + len(program.ops)
    ops = []
    for step, op in enumerate(program.ops):
        if step == gap and mode == "parity":
            ops.append(SSAOp("add", parity, (u, v)))
        if step == first:
            op = (SSAOp("sub", x, (parity, anchor)) if mode == "parity"
                  else SSAOp("copy", x, (u,)))
        if step == second:
            op = (SSAOp("sub", y, (parity, x)) if mode == "parity"
                  else SSAOp("copy", y, (anchor,)))
        ops.append(op)
    return canonicalize_ssa(SSAProgram(ops, program.outputs))


def cases(program, wide):
    owner, born, last, captures = analyze(program)
    replicas = defaultdict(list)
    for value, scalar in owner.items():
        replicas[scalar].append(value)
    cases = []
    for first in captures:
        for second in captures:
            if second <= first:
                continue
            x, y = (program.ops[i].dest for i in (first, second))
            if owner[x] == owner[y]:
                continue
            for u in replicas[owner[x]]:
                for v in replicas[owner[y]]:
                    earliest = max(born[u], born[v]) + 1
                    latest = min(first, last[u], last[v])
                    if earliest > latest:
                        continue
                    for anchor in replicas[owner[y]]:
                        if born[anchor] >= first:
                            continue
                        if wide:
                            gaps = range(earliest, latest+1)
                        else:
                            gaps = sorted({earliest, latest})
                            if last[anchor] + 2 < first:
                                continue
                        for gap in gaps:
                            distance = max(0, second-last[x])
                            cases.append((distance, second-first, first, second, gap, u, v, anchor))
    return sorted(cases)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--wide", action="store_true")
    parser.add_argument("--limit", type=int)
    parser.add_argument("--prefix", default="quick")
    args = parser.parse_args()
    control = (WORK / "control.ir").read_text()
    program, _ = parse_ir_to_ssa(control)
    assignment, value, optimal = solve_tier_exact(program, max_tier=8, time_limit=3)
    assert assignment and value == verify_and_score_ir(control) == 665 and optimal
    menu = cases(program, args.wide)
    print("control", value, "menu", len(menu), flush=True)
    seen = set()
    stats = Counter()
    best = 10**9
    for _, _, *case in menu:
        trial = build(program, *case, "parity")
        key = tuple(trial.ops), trial.outputs
        if key in seen:
            continue
        seen.add(key)
        solution, score, exact = solve_tier_exact(trial, max_tier=8, time_limit=2,
                                                  cutoff=None if best == 10**9 else best)
        stats["solved" if solution and exact else "screened" if score >= best and score < 10**9
              else "unresolved"] += 1
        if solution and score < best:
            ir = emit_ir_from_ssa(trial, solution)
            assert verify_and_score_ir(ir) == score
            (WORK / f"{args.prefix}.ir").write_text(ir)
            paired = build(program, *case, "classical")
            a2, s2, e2 = solve_tier_exact(paired, max_tier=8, time_limit=3)
            if a2:
                paired_ir = emit_ir_from_ssa(paired, a2)
                assert verify_and_score_ir(paired_ir) == s2
                (WORK / f"{args.prefix}-paired.ir").write_text(paired_ir)
            print("best", len(seen), case, score, exact, "paired", s2, e2, flush=True)
            best = score
        if args.limit is not None and len(seen) >= args.limit:
            break
    print("done", len(seen), dict(stats), best, flush=True)


if __name__ == "__main__":
    main()
