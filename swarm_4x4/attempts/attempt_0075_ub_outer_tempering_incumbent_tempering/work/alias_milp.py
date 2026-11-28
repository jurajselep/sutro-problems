"""Joint exact tier coloring and routing for two input tags on a fixed native schedule."""
import argparse
from collections import Counter, defaultdict
from pathlib import Path
from random import Random
from time import monotonic

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import coo_matrix, vstack

from exact_alloc import (
    SSAOp, SSAProgram, canonicalize_ssa, decompile_semantics, emit_ir_from_ssa,
    parse_ir_to_ssa, solve_tier_exact, verify_and_score_ir, extract_liveness_and_cliques,
)


def solve(program, tags, selected, seconds, cutoff):
    n, birth, end, reads, _, _ = extract_liveness_and_cliques(program)
    gap_limit = len(program.ops) + 1
    optional = {op.dest for op in program.ops if op.code == "copy" and tags[op.dest] in selected}
    members = {v for v, tag in tags.items() if tag in selected}
    aliases = defaultdict(list)
    for v in sorted(members):
        aliases[tags[v]].append(v)
    dynamic_ends = {v: {birth[v] + 1} for v in members}
    uses = {}
    for step, op in enumerate(program.ops, 1):
        for j, source in enumerate(op.srcs):
            if source in members:
                alternatives = [v for v in aliases[tags[source]] if birth[v] < step]
                uses[step, j] = alternatives
                for v in alternatives:
                    dynamic_ends[v].add(step)

    rows, cols, data = [], [], []
    n_ub = 8 * gap_limit
    rhs_ub = [2 * (t + 1) - 1 for _ in range(gap_limit) for t in range(8)]
    rhs_eq = []
    objective = []

    def write(row, column, coefficient):
        rows.append(row)
        cols.append(column)
        data.append(coefficient)

    # First collect constraints as tagged rows so capacity and equalities can be
    # supplied separately to HiGHS's LP relaxation.
    extra_ub = []
    equalities = []
    intervals = defaultdict(list)
    for v in range(n):
        alternatives = sorted(dynamic_ends[v]) if v in members else [max(birth[v] + 1, end[v])]
        value_cols = []
        for length in alternatives:
            for tier in range(1, 9):
                column = len(objective)
                objective.append(0 if v in members else tier * reads[v])
                value_cols.append(column)
                intervals[v, tier].append((length, column))
                for gap in range(birth[v] + 1, length + 1):
                    write((gap - 1) * 8 + tier - 1, column, 1)
        if v in optional:
            extra_ub.append(([(col, 1) for col in value_cols], 1))
        else:
            equalities.append(([(col, 1) for col in value_cols], 1))

    route_columns = {}
    for (step, j), alternatives in uses.items():
        candidates = []
        for v in alternatives:
            for tier in range(1, 9):
                col = len(objective)
                objective.append(tier)
                candidates.append((col, v))
                covered = [(ic, -1) for length, ic in intervals[v, tier] if length >= step]
                extra_ub.append(([(col, 1), *covered], 0))
        route_columns[step, j] = candidates
        dest = program.ops[step - 1].dest
        eq = [(col, 1) for col, _ in candidates]
        if dest in optional:
            eq.extend((col, -1) for tier in range(1, 9) for _, col in intervals[dest, tier])
        equalities.append((eq, int(dest not in optional)))

    for terms, rhs in extra_ub:
        for col, weight in terms:
            write(n_ub, col, weight)
        rhs_ub.append(rhs)
        n_ub += 1
    for terms, rhs in equalities:
        row = n_ub + len(rhs_eq)
        for col, weight in terms:
            write(row, col, weight)
        rhs_eq.append(rhs)
    cost = np.asarray(objective, dtype=float)
    matrix = coo_matrix((data, (rows, cols)), shape=(n_ub + len(rhs_eq), len(cost))).tocsc()
    model_start = monotonic()
    lp = linprog(cost, A_ub=matrix[:n_ub], b_ub=rhs_ub, A_eq=matrix[n_ub:],
                 b_eq=rhs_eq, bounds=(0, 1), method="highs")
    if not lp.success:
        return f"LP_{lp.status}", None
    if lp.fun > cutoff + 1e-6:
        return f"LP_EXCLUDED[{lp.fun:.5f}]", None
    integral = np.max(np.abs(lp.x - np.rint(lp.x))) <= 1e-6
    if integral:
        chosen = lp.x
        status = "LP_FEASIBLE"
    else:
        m = vstack([matrix, coo_matrix(cost.reshape(1, -1))], format="csc")
        lo = np.r_[np.full(n_ub, -np.inf), rhs_eq, -np.inf]
        hi = np.r_[rhs_ub, rhs_eq, cutoff]
        result = milp(cost, integrality=np.ones(len(cost)), bounds=Bounds(0, 1),
                      constraints=LinearConstraint(m, lo, hi),
                      options={"time_limit": max(0.05, seconds - (monotonic() - model_start))})
        if result.x is None:
            return f"MIP_{result.status}[{lp.fun:.5f}]", None
        status, chosen = f"MIP_FEASIBLE_{result.status}", result.x
    ops = []
    for step, op in enumerate(program.ops, 1):
        if op.dest in optional and not any(
            chosen[col] > 0.5 for t in range(1, 9) for _, col in intervals[op.dest, t]
        ):
            continue
        sources = tuple(
            next(v for col, v in route_columns[step, j] if chosen[col] > 0.5)
            if (step, j) in route_columns else source for j, source in enumerate(op.srcs)
        )
        ops.append(SSAOp(op.code, op.dest, sources))
    routed = canonicalize_ssa(SSAProgram(ops, program.outputs))
    assignment, score, _ = solve_tier_exact(routed, max_tier=8, time_limit=2)
    if score > cutoff or assignment is None:
        raise RuntimeError(f"Physical recoloring failed to recover feasible cutoff {cutoff}: {score}")
    ir = emit_ir_from_ssa(routed, assignment)
    assert verify_and_score_ir(ir) == score
    return status, ir


def add_alternate_slots(program, tags, selected, rng):
    slots = defaultdict(list)
    for tag in sorted(selected):
        home = next(v for v in range(32) if tags[v] == tag)
        existing = [i for i, op in enumerate(program.ops)
                    if op.code == "copy" and tags[op.dest] == tag]
        readers = [i for i, op in enumerate(program.ops)
                   if op.code == "mul" and any(tags[src] == tag for src in op.srcs)]
        cuts = {k for i in existing + readers for k in (i - 1, i, i + 1)
                if 0 <= k < len(program.ops)} - set(existing)
        if cuts:
            slots[rng.choice(sorted(cuts))].append(home)
    ops = []
    remap = {v: v for v in range(32)}
    for i, op in enumerate(program.ops):
        for source in slots[i]:
            ops.append(SSAOp("copy", 32 + len(ops), (source,)))
        dest = 32 + len(ops)
        remap[op.dest] = dest
        ops.append(SSAOp(op.code, dest, tuple(remap[src] for src in op.srcs)))
    return SSAProgram(ops, tuple(remap[v] for v in program.outputs))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("seed", type=int)
    parser.add_argument("output", type=Path)
    parser.add_argument("seconds", type=float)
    parser.add_argument("inputs", type=Path, nargs="+")
    parser.add_argument("--cutoff", type=int, default=664)
    parser.add_argument("--retime", action="store_true")
    args = parser.parse_args()
    rng = Random(args.seed)
    start = monotonic()
    paths = args.inputs[:]
    rng.shuffle(paths)
    paths.sort(key=lambda path: verify_and_score_ir(path.read_text()))
    pools = []
    seen = set()
    for path in paths:
        program, _ = parse_ir_to_ssa(path.read_text())
        key = repr(program)
        if key in seen:
            continue
        seen.add(key)
        tags = decompile_semantics(program)
        copies = Counter(tags[op.dest] for op in program.ops
                         if op.code == "copy" and tags[op.dest][0] in ("A", "B"))
        ranked = list(copies)
        rng.shuffle(ranked)
        ranked.sort(key=lambda tag: copies[tag], reverse=True)
        pools.append((path, program, tags, ranked))
    outcomes = Counter()
    best = args.cutoff + 1
    for turn in range(5):
        for path, program, tags, ranked in pools:
            seconds = min(1.2, args.seconds - (monotonic() - start))
            if seconds <= 0.1:
                break
            selected = set(ranked[2 * turn:2 * turn + 2])
            if not selected:
                continue
            if args.retime:
                problem = add_alternate_slots(program, tags, selected, rng)
                status, ir = solve(problem, decompile_semantics(problem), selected, seconds, best - 1)
            else:
                status, ir = solve(program, tags, selected, seconds, best - 1)
            outcomes[status.split("[")[0]] += 1
            print(path, sorted(selected), status, flush=True)
            if ir:
                best = verify_and_score_ir(ir)
                temp = args.output.with_suffix(".tmp")
                temp.write_text(ir)
                temp.replace(args.output)
                print("BEST", best, flush=True)
        else:
            continue
        break
    print("DONE seconds", monotonic() - start, "outcomes", dict(outcomes), "best", best, flush=True)


if __name__ == "__main__":
    main()
