"""Price fixed-copy ADD/MUL commutations at the archived ADD join."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import sys

WORK = Path(__file__).resolve().parent
ATTEMPTS = WORK.parents[1]
ARCHIVE = next(ATTEMPTS.glob("attempt_0555*")) / "work"
sys.path.insert(0, str(next(ATTEMPTS.glob("attempt_0244*")) / "work"))
from shear import certified_floor, ea


def load(path):
    return ea.parse_ir_to_ssa(path.read_text())[0]


def semantic_steps(program):
    tags = ea.decompile_semantics(program)
    return [(op.code, tags[op.dest], tuple(sorted(tags[v] for v in op.srcs)))
            for op in program.ops]


def locate_add(program, left, right):
    steps = semantic_steps(program)
    lt, rt = semantic_steps(left), semantic_steps(right)
    return [i for i, (code, _, _) in enumerate(steps)
            if code == "add" and steps[:i] == lt[:i]
            and steps[i+1:] == rt[len(rt)-len(steps)+i+1:]]


def permitted(ops):
    available = set(range(32))
    for op in ops:
        if any(v not in available for v in op.srcs):
            return False
        available.add(op.dest)
    return True


def orderings(program, seam, radius, slide, diamond):
    for neighbor in range(max(0, seam-radius), min(len(program.ops), seam+radius+1)):
        if program.ops[neighbor].code != "mul":
            continue
        moves = ["swap"] if not slide else ["swap", "move_add", "move_mul"]
        if diamond:
            earlier, later = sorted((seam, neighbor))
            between = program.ops[earlier+1:later]
            for sides in product((False, True), repeat=len(between)):
                before = [op for op, side in zip(between, sides) if not side]
                after = [op for op, side in zip(between, sides) if side]
                head = program.ops[:earlier] + before
                tail = after + program.ops[later+1:]
                first, second = program.ops[earlier], program.ops[later]
                original = head + [first, second] + tail
                reversed_order = head + [second, first] + tail
                if permitted(original) and permitted(reversed_order):
                    yield seam, neighbor, "diamond", reversed_order
            continue
        for move in moves:
            ops = list(program.ops)
            if move == "swap":
                ops[seam], ops[neighbor] = ops[neighbor], ops[seam]
            elif move == "move_add":
                ops.insert(neighbor, ops.pop(seam))
            else:
                ops.insert(seam, ops.pop(neighbor))
            if permitted(ops):
                yield seam, neighbor, move, ops


def run(limit, radius, slide, diamond, archive):
    path = archive / f"addition-{limit}.ir"
    assert ea.verify_and_score_ir(path.read_text()) == 665
    program = load(path)
    seams = locate_add(program, load(archive / "parent-0.ir"), load(archive / "parent-1.ir"))
    print("seams (zero-based)", [(i, semantic_steps(program)[i]) for i in seams], flush=True)
    assert seams
    seam_file = archive / "seam.txt"
    if seam_file.exists():
        original = int(seam_file.read_text())
        assert original in seams
        seams = [original]
    counts = Counter()
    best = 10**9
    seen = set()
    for seam in seams:
        for _, neighbor, move, ops in orderings(program, seam, radius, slide, diamond):
            order = tuple(op.dest for op in ops)
            if order in seen:
                continue
            seen.add(order)
            trace = ea.canonicalize_ssa(ea.SSAProgram(ops, program.outputs))
            numerator, denominator = certified_floor(trace)
            floor = -(-numerator // denominator)
            counts[f"bound {floor}"] += 1
            if floor > max(665, min(best, 680)):
                continue
            assignment, cost, exact = ea.solve_tier_exact(trace, max_tier=8, time_limit=5)
            counts["optimal" if exact else "MILP unresolved"] += 1
            print(seam, neighbor, move, "certificate", floor, "integer", cost, exact, flush=True)
            if assignment is not None and cost < best:
                ir = ea.emit_ir_from_ssa(trace, assignment)
                assert ea.verify_and_score_ir(ir) == cost
                best = cost
                (WORK / f"best-{limit}-{radius}{'-diamond' if diamond else ''}.ir").write_text(ir)
                candidate = WORK.parent / "candidate/best_4x4.ir"
                if cost < ea.verify_and_score_ir(candidate.read_text()):
                    candidate.write_text(ir)
    print("distinct", len(seen), "best witness", best, "counts", sorted(counts.items()), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=24740)
    parser.add_argument("--radius", type=int, default=12)
    parser.add_argument("--slide", action="store_true")
    parser.add_argument("--diamond", action="store_true")
    parser.add_argument("--archive", type=Path, default=ARCHIVE)
    args = parser.parse_args()
    run(args.limit, args.radius, args.slide, args.diamond, args.archive)
