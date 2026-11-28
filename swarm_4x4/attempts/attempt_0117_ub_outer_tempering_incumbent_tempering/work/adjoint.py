"""Derive the B/output adjoint of the frozen classical SSA contraction."""
from collections import defaultdict
from pathlib import Path
from itertools import groupby
import sys

WORK = Path(__file__).resolve().parent
sys.path.insert(0, str(next(WORK.parent.parent.glob("attempt_0097*/work"))))
from exact_alloc import (SSAOp, SSAProgram, parse_ir_to_ssa, verify_classical_ssa,
                         solve_tier_exact, emit_ir_from_ssa, canonicalize_ssa)

def derive(text):
    """Return (old gate, new left, new right, new output) for each product."""
    original, _ = parse_ir_to_ssa(text)
    nodes = {op.dest: op for op in original.ops}
    cotangent = dict(zip(original.outputs, range(16)))
    terms = []
    for op in reversed(original.ops):
        if op.dest not in cotangent:
            continue
        seed = cotangent[op.dest]
        if op.code in ("copy", "add"):
            for arg in op.srcs:
                assert arg not in cotangent
                cotangent[arg] = seed
            continue
        assert op.code == "mul"
        a, b = op.srcs
        while a in nodes:
            assert nodes[a].code == "copy"
            a, = nodes[a].srcs
        while b in nodes:
            assert nodes[b].code == "copy"
            b, = nodes[b].srcs
        a, b = sorted((a, b))
        assert a < 16 <= b
        assert a // 4 == seed // 4 and a % 4 == (b - 16) // 4
        # dB = A^T Y. Lay out A^T as the first input and Y as the second.
        terms.append((op.dest, 4 * (a % 4) + a // 4, 16 + seed, b - 16))
    assert len(terms) == 64
    return terms

def lower(terms, routes=(), balance=False):
    """Accumulate adjoint contributions, then materialize selected use partitions."""
    ops = []
    outputs = [[] for _ in range(16)]
    plan = defaultdict(list)
    for value, anchor, uses in routes:
        assert anchor <= min(uses)
        plan[anchor].append((value, uses))
    aliases = {}
    def emit(code, *args):
        dest = 32 + len(ops)
        ops.append(SSAOp(code, dest, args))
        return dest
    for pos, (_, left, right, output) in enumerate(terms):
        for value, uses in plan[pos]:
            alias = emit("copy", aliases.get((value, pos), value))
            aliases.update(((value, use), alias) for use in uses)
        product = emit("mul", aliases.get((left, pos), left),
                       aliases.get((right, pos), right))
        pending = outputs[output]
        pending.append(product)
        if len(pending) == 2 and not balance:
            pending[:] = [emit("add", *pending)]
        if len(pending) == 4:
            p, q, r, s = pending
            pending[:] = [emit("add", emit("add", p, q), emit("add", r, s))]
    return canonicalize_ssa(SSAProgram(ops, tuple(v for v, in outputs)))

def run_routes(terms, side, min_run):
    routes = []
    for _, group in groupby(enumerate(terms), lambda item: item[1][side]):
        group = list(group)
        positions = tuple(p for p, _ in group)
        if len(positions) >= min_run:
            routes.append((group[0][1][side], positions[0], positions))
    return routes

def measure(program, limit=2, cutoff=None):
    assignment, cost, exact = solve_tier_exact(program, max_tier=7,
                                                time_limit=limit, cutoff=cutoff)
    if assignment is None:
        return cost, exact, None
    assert verify_classical_ssa(program)
    return cost, exact, emit_ir_from_ssa(program, assignment)

if __name__ == "__main__":
    original = (WORK / "incumbent.ir").read_text()
    terms = derive(original)
    best = 10000
    for name, terms in [("reverse", terms), ("forward", terms[::-1])]:
        for balance in (False, True):
            for mode, routes in [
                ("bare", []), ("left", run_routes(terms, 1, 2)),
                ("right", run_routes(terms, 2, 2)),
                ("both", run_routes(terms, 1, 2) + run_routes(terms, 2, 2)),
            ]:
                program = lower(terms, routes, balance)
                score, exact, ir = measure(program)
                original_ops, _ = parse_ir_to_ssa(original)
                assert [o.code for o in program.ops if o.code != "copy"] != [
                    o.code for o in original_ops.ops if o.code != "copy"]
                if ir:
                    (WORK / f"{name}_{balance}_{mode}.ir").write_text(ir)
                if ir and score < best:
                    best = score
                    (WORK / "probe_best.ir").write_text(ir)
                print(name, balance, mode, score, exact, flush=True)
