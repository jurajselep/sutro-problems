"""Exact per-tier evaluation of persistent-sum input exchanges."""
import argparse
from collections import Counter
from itertools import combinations, groupby
from pathlib import Path
import sys

WORK = Path(__file__).resolve().parent
SWARM = WORK.parents[2]
sys.path.insert(0, str(next((SWARM / "attempts").glob("attempt_0075_*/work"))))
import exact_alloc as ea

ea.TIER_CAPS_8 = tuple(2 * tier - 1 for tier in range(1, 100))
base, _ = ea.parse_ir_to_ssa((WORK / "control.ir").read_text())
root = dict(enumerate(range(32)))
copies = Counter()
for op in base.ops:
    if op.code == "copy":
        root[op.dest] = root[op.srcs[0]]
        copies[root[op.dest]] += 1


def pair_blocks(pair):
    blocks = [[]]
    for index, op in enumerate(base.ops):
        if op.code != "mul":
            continue
        used = {root[v] for v in op.srcs}.intersection(pair)
        if len(used) == 2:
            blocks.append([])
        elif used:
            blocks[-1].append((next(iter(used)), index))
    return [[(key, tuple(index for _, index in group))
             for key, group in groupby(block, key=lambda request: request[0])]
            for block in blocks]


def rewrite(pair, runs, variant="exchange", lead=0, first_route="home", handoff=False):
    """Replace just the selected consecutive runs. Dead copies then disappear."""
    initial, reads = runs[0]
    start = reads[0]
    positions = {index: value for value, indices in runs for index in indices}
    boundaries = {indices[0] for _, indices in runs[1:]}
    next_id = 32 + len(base.ops)
    backup = next_id
    stage = initial
    decoded = {}
    sources = pair
    if first_route == "incumbent":
        def available(value):
            uses = [(i, v) for i, op in enumerate(base.ops) if i >= start-lead
                    for v in op.srcs if root.get(v) == value and v < 32+start-lead]
            return min(uses, default=(0, value))[1]
        sources = tuple(available(value) for value in pair)
        stage = sources[pair.index(initial)]
    ops = []
    for index, op in enumerate(base.ops):
        if index == start-lead and variant == "exchange":
            ops.append(ea.SSAOp("add", backup, sources))
            next_id += 1
        if index in boundaries:
            if variant == "exchange":
                ops.append(ea.SSAOp("sub", next_id, (backup, stage)))
            else:
                ops.append(ea.SSAOp("copy", next_id, (positions[index],)))
            stage = next_id
            decoded[positions[index]] = (stage, index)
            next_id += 1
        if index in positions:
            op = ea.SSAOp(op.code, op.dest, tuple(
                stage if root.get(v) == positions[index] else v for v in op.srcs))
        elif handoff and index > runs[-1][1][-1]:
            def inherited(source):
                recovery = decoded.get(root.get(source))
                if recovery is None:
                    return source
                value, birth = recovery
                # Preserve captures made after this recovery and forward their sources.
                return value if source < 32 + birth else source
            op = ea.SSAOp(op.code, op.dest, tuple(map(inherited, op.srcs)))
        ops.append(op)
    return ea.canonicalize_ssa(ea.SSAProgram(ops, base.outputs))


def evaluate(trace, limit):
    peak = ea.extract_liveness_and_cliques(trace)[-1]
    tiers = (peak + 2) // 2
    allocation, score, exact = ea.solve_tier_exact(trace, max_tier=tiers, time_limit=limit)
    if allocation:
        ir = ea.emit_ir_from_ssa(trace, allocation)
        assert ea.verify_and_score_ir(ir) == score
        return score, exact, ir
    return None, exact, None


def jobs(mode):
    domains = []
    for pair in combinations(range(32), 2):
        blocks = pair_blocks(pair)
        if (len(blocks) > 1) != (mode == "barrier"):
            continue
        domains.extend((pair, runs) for runs in blocks if len(runs) >= 3)
    domains.sort(key=lambda row: (-sum(copies[v] for v in row[0]), len(row[1]), row[0]))
    for pair, runs in domains:
        if mode == "pilot" and sum(copies[v] for v in pair) < 4:
            continue
        if mode in ("pilot", "full"):
            yield pair, runs, 0, "home"
            continue
        for first in range(len(runs)):
            for stop in range(first + 3, len(runs) + 1):
                selected = runs[first:stop]
                first_read = selected[0][1][0]
                for lead in (0, 1, 3):
                    if lead > first_read:
                        continue
                    for route in ("home", "incumbent"):
                        if mode == "barrier" or (first, stop, lead, route) != (0, len(runs), 0, "home"):
                            yield pair, selected, lead, route


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=("pilot", "full", "windows", "handoff", "barrier"))
    parser.add_argument("--limit", type=float, default=0.8)
    args = parser.parse_args()
    control, exact, _ = evaluate(base, 5)
    assert exact and control == 665
    outcomes = Counter()
    seen = set()
    best = float("inf")
    handoff = args.mode == "handoff"
    for pair, runs, lead, route in jobs("windows" if handoff else args.mode):
        trace = rewrite(pair, runs, lead=lead, first_route=route, handoff=handoff)
        if handoff and trace == rewrite(pair, runs, lead=lead, first_route=route):
            continue
        signature = tuple(trace.ops)
        if signature in seen:
            continue
        seen.add(signature)
        score, exact, ir = evaluate(trace, args.limit)
        outcomes[(score, exact)] += 1
        print(pair, runs, lead, route, score, exact, flush=True)
        if exact and score is not None and score < best:
            best = score
            (WORK / f"{args.mode}_best.ir").write_text(ir)
            (WORK / f"{args.mode}_best.txt").write_text(repr((pair, runs, lead, route, score)) + "\n")
    print("summary", sorted(outcomes.items(), key=repr), flush=True)


if __name__ == "__main__":
    main()
