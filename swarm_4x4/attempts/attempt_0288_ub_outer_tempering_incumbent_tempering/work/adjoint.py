"""Pull back the B leg and repack the resulting products across panel seams."""
from collections import defaultdict
from pathlib import Path
import random
import sys
import time

WORK = Path(__file__).resolve().parent
sys.path.insert(0, str(next(WORK.parent.parent.glob("attempt_0097*/work"))))
from exact_alloc import (
    SSAOp, SSAProgram, parse_ir_to_ssa, emit_ir_from_ssa, solve_tier_exact,
    verify_classical_ssa,
)


def pullback(program):
    origin = dict(enumerate(range(32)))
    for op in program.ops:
        if op.code == "copy" and op.srcs[0] in origin:
            origin[op.dest] = origin[op.srcs[0]]
    cotangents = defaultdict(list)
    for index, value in enumerate(program.outputs):
        cotangents[value].append(index)
    terms = []
    for op in reversed(program.ops):
        for out in cotangents.pop(op.dest, ()):
            if op.code in ("copy", "add"):
                for source in op.srcs:
                    cotangents[source].append(out)
                continue
            assert op.code == "mul"
            a, b = sorted(origin[source] for source in op.srcs)
            i, k = divmod(a, 4)
            assert a < 16 <= b and b == 16 + 4*k + out % 4 and i == out // 4
            # A[i,k] Y[i,j] is a contribution to dB[k,j].
            terms.append((4*k+i, 16+out, b-16))
    assert not cotangents and len(terms) == len(set(terms)) == 64
    return terms


def lower(terms, gap, minimum, tail, balance):
    uses = defaultdict(list)
    for slot, (a, b, _) in enumerate(terms):
        uses[a].append(slot)
        uses[b].append(slot)
    captures = defaultdict(list)
    for source, slots in uses.items():
        groups = []
        for slot in slots:
            if not groups or slot - groups[-1][-1] > gap:
                groups.append([])
            groups[-1].append(slot)
        for group in groups:
            if len(group) >= minimum and (tail or group[0] > 0):
                captures[group[0]].append((source, group))

    ops = []
    replicas = {}
    pending = [[] for _ in range(16)]
    def emit(code, *sources):
        dest = 32 + len(ops)
        ops.append(SSAOp(code, dest, sources))
        return dest

    seen = [0]*16
    for slot, (a, b, out) in enumerate(terms):
        for source, group in captures[slot]:
            replica = emit("copy", source)
            for read in group:
                replicas[source, read] = replica
        values = pending[out]
        values.append(emit("mul", replicas.get((a, slot), a), replicas.get((b, slot), b)))
        seen[out] += 1
        if (balance >> out) & 1 and seen[out] >= 3:
            if seen[out] == 4:
                first, third, fourth = values
                values[:] = [emit("add", first, emit("add", third, fourth))]
        elif len(values) == 2:
            values[:] = [emit("add", *values)]
    return SSAProgram(ops, tuple(value for value, in pending))


def pack(terms, phase, mode, seam):
    panels = []
    for inner in phase:
        panel = [t for t in terms if t[0] % 4 == inner]
        if mode & 1:
            panel.sort(key=lambda t: t[2] % 4)
        if mode & 2:
            panel.sort(key=lambda t: t[2] // 4)
        panels.append(panel)
    # Pull the next panel's corresponding row strip across the seam
    # while the current strip still has products outstanding.
    for left, right in zip(panels, panels[1:]):
        if seam:
            left[-seam:-seam] = right[:seam]
            del right[:seam]
    return [term for panel in panels for term in panel]


def main(seconds):
    begin = time.monotonic()
    rng = random.Random(288)
    original, _ = parse_ir_to_ssa((WORK / "incumbent.ir").read_text())
    codes = [op.code for op in original.ops if op.code != "copy"]
    terms = pullback(original)
    best = 10000
    trials = 0
    pending = iter((tuple(range(4)), mode, seam, gap, 2, True, balance)
                   for seam in (2, 1, 3, 4, 0) for mode in (0, 3, 1, 2)
                   for gap in (3, 5, 1) for balance in (0, 0x8421))
    while time.monotonic()-begin < seconds:
        state = next(pending, None)
        if state is None:
            state = (rng.sample(range(4), 4), rng.randrange(4), rng.randrange(1, 7),
                     rng.randrange(1, 9), rng.choice((2, 2, 3)), bool(rng.randrange(2)),
                     rng.choice((0, 0, rng.getrandbits(16))))
        phase, mode, seam, gap, minimum, tail, balance = state
        program = lower(pack(terms, phase, mode, seam), gap, minimum, tail, balance)
        if codes == [op.code for op in program.ops if op.code != "copy"]:
            continue
        assert verify_classical_ssa(program)
        assignment, score, exact = solve_tier_exact(
            program, max_tier=7, time_limit=0.4, cutoff=best if best < 10000 else None)
        trials += 1
        if assignment is not None and score < best:
            best = score
            ir = emit_ir_from_ssa(program, assignment)
            if trials == 1:
                (WORK / "first.ir").write_text(ir)
            (WORK / "seam_best.tmp").write_text(ir)
            (WORK / "seam_best.tmp").replace(WORK / "seam_best.ir")
            print("best", trials, score, exact, state, flush=True)
    print("done", trials, best, flush=True)


if __name__ == "__main__":
    main(float(sys.argv[1]))
