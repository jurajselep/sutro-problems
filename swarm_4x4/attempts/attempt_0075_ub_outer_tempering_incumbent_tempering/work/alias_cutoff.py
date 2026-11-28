"""Try an exact score cutoff with joint optional-copy routing on sampled schedules."""
import argparse
from collections import defaultdict, Counter
from pathlib import Path
from random import Random
from time import monotonic

from ortools.sat.python import cp_model

from exact_alloc import (
    SSAOp, SSAProgram, addr_cost, canonicalize_ssa, color_tiers_fast, decompile_semantics,
    emit_ir_from_ssa, extract_liveness_and_cliques, parse_ir_to_ssa, verify_and_score_ir,
)


def solve(program, address, tags, selected, cutoff, seconds):
    variables, births, ends, reads, _, _ = extract_liveness_and_cliques(program)
    exit_step = len(program.ops) + 1
    model = cp_model.CpModel()
    max_tier = 8
    members = {v for v, tag in tags.items() if tag in selected}
    optional = {op.dest for op in program.ops if op.code == "copy" and op.dest in members}
    tiers = [[model.NewBoolVar(f"v{v}t{t}") for t in range(1, max_tier + 1)]
             for v in range(variables)]
    present = {v: model.NewBoolVar(f"copy{v}") for v in sorted(optional)}
    aliases = {tag: sorted(v for v in members if tags[v] == tag) for tag in selected}
    last_reads = defaultdict(list)
    route_choice = {}
    charge = []
    for v in range(variables):
        model.Add(sum(tiers[v]) == present.get(v, 1))
        for t, flag in enumerate(tiers[v], 1):
            model.AddHint(flag, int(t == addr_cost(address[v])))
        if v in optional:
            model.AddHint(present[v], 1)
        if v not in members:
            charge.extend(reads[v] * t * flag for t, flag in enumerate(tiers[v], 1))

    for i, op in enumerate(program.ops, 1):
        for slot, source in enumerate(op.srcs):
            if source not in members:
                continue
            routes = []
            for v in aliases[tags[source]]:
                if births[v] >= i:
                    continue
                for t, tier in enumerate(tiers[v], 1):
                    flag = model.NewBoolVar(f"p{i}s{slot}v{v}t{t}")
                    model.AddImplication(flag, tier)
                    model.AddHint(flag, int(v == source and t == addr_cost(address[v])))
                    last_reads[v].append(i * flag)
                    charge.append(t * flag)
                    routes.append((flag, v))
            model.Add(sum(flag for flag, _ in routes) == present.get(op.dest, 1))
            route_choice[i, slot] = routes

    intervals = [[] for _ in range(max_tier)]
    for v in range(variables):
        start = births[v]
        if v in members:
            finish = model.NewIntVar(start + 1, exit_step, f"end{v}")
            model.AddMaxEquality(finish, [start + 1, *last_reads[v]])
            span = model.NewIntVar(1, exit_step - start, f"span{v}")
            model.Add(span == finish - start)
        else:
            finish = max(start + 1, ends[v])
            span = finish - start
        for t, flag in enumerate(tiers[v]):
            iv = model.NewOptionalIntervalVar(start, span, finish, flag, f"iv{v}t{t + 1}")
            intervals[t].append(iv)
    for t, values in enumerate(intervals, 1):
        model.AddCumulative(values, [1] * len(values), 2 * t - 1)
    model.Add(sum(charge) <= cutoff)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_search_workers = 1
    status = solver.Solve(model)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return solver.StatusName(status), None

    ops = []
    live_tiers = [next(t for t, flag in enumerate(tiers[v], 1) if solver.Value(flag))
                  for v in range(32)]
    for i, op in enumerate(program.ops, 1):
        if op.dest in present and not solver.Value(present[op.dest]):
            continue
        sources = tuple(
            next(v for flag, v in route_choice[i, j] if solver.Value(flag))
            if (i, j) in route_choice else source for j, source in enumerate(op.srcs)
        )
        ops.append(SSAOp(op.code, op.dest, sources))
        live_tiers.append(next(t for t, flag in enumerate(tiers[op.dest], 1) if solver.Value(flag)))
    # Compact SSA identifiers while retaining any live-but-unread writes.
    remap = {v: v for v in range(32)}
    remap.update((op.dest, 32 + i) for i, op in enumerate(ops))
    rebuilt = SSAProgram(
        [SSAOp(op.code, remap[op.dest], tuple(remap[s] for s in op.srcs)) for op in ops],
        tuple(remap[v] for v in program.outputs),
    )
    n, b, e, r, _, _ = extract_liveness_and_cliques(rebuilt)
    assignment = color_tiers_fast(n, b, e, r, live_tiers)
    ir = emit_ir_from_ssa(rebuilt, assignment)
    assert verify_and_score_ir(ir) <= cutoff
    return solver.StatusName(status), ir


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("seed", type=int)
    parser.add_argument("output", type=Path)
    parser.add_argument("seconds", type=float)
    parser.add_argument("inputs", type=Path, nargs="+")
    args = parser.parse_args()
    rng = Random(args.seed)
    start = monotonic()
    remaining = args.inputs[:]
    rng.shuffle(remaining)
    pools = []
    seen = set()
    for path in remaining:
        ir = path.read_text()
        program, address = parse_ir_to_ssa(ir)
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
        pools.append((path, program, address, tags, ranked))
    outcomes = Counter()
    for turn in range(3):
        for path, program, address, tags, ranked in pools:
            seconds = min(1.5, args.seconds - (monotonic() - start))
            if seconds <= 0.1:
                break
            selected = set(ranked[2 * turn:2 * turn + 2])
            if not selected:
                continue
            status, ir = solve(program, address, tags, selected, 664, seconds)
            outcomes[status] += 1
            print(path, sorted(selected), status, flush=True)
            if ir:
                args.output.write_text(ir)
                print("BEST", verify_and_score_ir(ir), flush=True)
                break
        else:
            continue
        break
    print("DONE seconds", monotonic() - start, "outcomes", dict(outcomes), flush=True)


if __name__ == "__main__":
    main()
