"""Exact allocation of localized alternating cross-matrix shifts."""
import argparse
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path
import sys

WORK = Path(__file__).resolve().parent
sys.path.insert(0, str(next(WORK.parent.parent.glob("attempt_0244*/work"))))
from shear import certified_floor, ea


def describe(program):
    root = {v: v for v in range(32)}
    born = {}
    versions = defaultdict(list)
    terms = {}
    for index, op in enumerate(program.ops):
        born[op.dest] = index
        if op.code == "copy":
            root[op.dest] = root[op.srcs[0]]
            versions[root[op.dest]].append((index, op.dest))
        if op.code == "mul":
            left, right = sorted(op.srcs, key=root.__getitem__)
            i, k = divmod(root[left], 4)
            l, j = divmod(root[right] - 16, 4)
            assert k == l
            terms[i, j, k] = index, (left, right)
    assert len(terms) == 64
    return root, born, versions, terms


def transform(program, description, case, placements):
    root, born, versions, terms = description
    i, j, k, l, side, sign = case
    pair = [terms[i, j, coordinate] for coordinate in (k, l)]
    insertions = defaultdict(list)
    replace = {}
    for member, (index, operands) in enumerate(pair):
        fixed_root = root[pair[1-member][1][1-side]]
        changed_source = operands[side]
        gap, source = placements[member]
        other_source = next((v for b, v in reversed(versions[fixed_root]) if b < gap), fixed_root)
        assert born.get(source, -1) < gap <= index
        new_value = 32 + len(program.ops) + member
        opcode = "add" if member == sign else "sub"
        insertions[gap].append(ea.SSAOp(opcode, new_value, (source, other_source)))
        new_operands = list(operands)
        new_operands[side] = new_value
        replace[index] = ea.SSAOp("mul", program.ops[index].dest, tuple(new_operands))
    operations = []
    for index, op in enumerate(program.ops):
        operations.extend(insertions[index])
        operations.append(replace.get(index, op))
    live = set(program.outputs)
    retained = []
    for op in reversed(operations):
        if op.dest in live:
            retained.append(op)
            live.update(op.srcs)
    return ea.canonicalize_ssa(ea.SSAProgram(list(reversed(retained)), program.outputs))


def candidates(program, description, mode):
    root, born, versions, terms = description
    for i, j in product(range(4), repeat=2):
        for k, l in combinations(range(4), 2):
            for side, sign in product(range(2), repeat=2):
                case = i, j, k, l, side, sign
                menus = []
                for coordinate in (k, l):
                    index, operands = terms[i, j, coordinate]
                    source = operands[side]
                    source_root = root[source]
                    latest = next((v for b, v in reversed(versions[source_root]) if b < index), source_root)
                    options = [(index, latest)]
                    if mode == "handoff":
                        options.extend([(index, source), (index, source_root)])
                        if source in born:
                            capture = born[source]
                            parent = program.ops[capture].srcs[0]
                            options.extend([(capture, parent), (index, parent)])
                        for earlier in range(max(0, index - 12), index):
                            if source in program.ops[earlier].srcs:
                                options.append((earlier + 1, source))
                    menus.append(tuple(dict.fromkeys(options)))
                for placements in product(*menus):
                    yield case, placements


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("probe", "handoff"))
    mode = parser.parse_args().mode
    control_text = (WORK / "control.ir").read_text()
    assert ea.verify_and_score_ir(control_text) == 665
    control, _ = ea.parse_ir_to_ssa(control_text)
    description = describe(control)
    metrics = Counter()
    seen = set()
    best = float("inf")
    minimum = float("inf")
    with (WORK / f"{mode}.tsv").open("w") as log:
        for case, placements in candidates(control, description, mode):
            trace = transform(control, description, case, placements)
            signature = tuple(trace.ops)
            if signature in seen:
                metrics["duplicate"] += 1
                continue
            seen.add(signature)
            num, den = certified_floor(trace)
            floor = (num + den - 1) // den
            minimum = min(minimum, floor)
            metrics["priced"] += 1
            metrics["excluded_664"] += floor > 664
            copies = sum(op.code == "copy" for op in trace.ops)
            print(case, placements, copies, floor, num, den, sep="\t", file=log, flush=True)
            if floor < best:
                layout, cost, optimal = ea.solve_tier_exact(trace, max_tier=8, time_limit=4)
                metrics["allocated"] += 1
                if layout and cost < best:
                    ir = ea.emit_ir_from_ssa(trace, layout)
                    assert ea.verify_and_score_ir(ir) == cost
                    best = cost
                    (WORK / f"{mode}.ir").write_text(ir)
                    print("best", cost, "floor", floor, "optimal", optimal, case, placements, copies, flush=True)
    print("summary", dict(metrics), "minimum floor", minimum, "best", best, flush=True)


if __name__ == "__main__":
    main()
