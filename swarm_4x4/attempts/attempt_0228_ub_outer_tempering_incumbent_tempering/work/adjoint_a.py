"""Reverse the A/output leg, then schedule cotangent products and captures."""
from collections import defaultdict
from pathlib import Path
import sys

WORK = Path(__file__).resolve().parent
sys.path.insert(0, str(next(WORK.parent.parent.glob("attempt_0097*/work"))))
from exact_alloc import (
    SSAOp, SSAProgram, parse_ir_to_ssa, emit_ir_from_ssa, solve_tier_exact,
    verify_classical_ssa,
)


def transpose(prog):
    origins = {i: i for i in range(32)}
    for op in prog.ops:
        if op.code == 'copy' and op.srcs[0] in origins:
            origins[op.dest] = origins[op.srcs[0]]
    credits = defaultdict(list)
    for index, out in enumerate(prog.outputs):
        credits[out].append(index)
    terms = []
    for op in reversed(prog.ops):
        for y in credits.pop(op.dest, ()):
            if op.code in ('add', 'copy'):
                for src in op.srcs:
                    credits[src].append(y)
            else:
                assert op.code == 'mul'
                a, b = sorted(origins[src] for src in op.srcs)
                assert a < 16 <= b
                k, j = divmod(b - 16, 4)
                assert a % 4 == k and y // 4 == a // 4 and y % 4 == j
                # dA=Y B^T, so the second input is laid out as B^T.
                terms.append((y, 16 + 4*j + k, a))
    assert not credits and len(set(terms)) == len(terms) == 64
    return terms


def capture_runs(terms, gap, minimum, chain):
    positions = defaultdict(list)
    for pos, (left, right, _) in enumerate(terms):
        positions[left].append(pos)
        positions[right].append(pos)
    captures = []
    for source, slots in positions.items():
        groups = [[slots[0]]]
        for pos in slots[1:]:
            if pos - groups[-1][-1] > gap:
                groups.append([])
            groups[-1].append(pos)
        for group in groups:
            if len(group) >= minimum:
                captures.append((source, group[0], tuple(group), chain))
    return captures


def lower(terms, captures, balanced):
    ops = []
    pending = [[] for _ in range(16)]
    plan = defaultdict(list)
    for source, anchor, slots, chain in captures:
        plan[anchor].append((source, slots, chain))
    routed = {}
    previous = {}
    def emit(code, *srcs):
        dest = 32 + len(ops)
        ops.append(SSAOp(code, dest, srcs))
        return dest
    seen = [0] * 16
    for pos, (left, right, out) in enumerate(terms):
        for source, slots, chain in plan[pos]:
            copy = emit('copy', previous.get(source, source) if chain else source)
            previous[source] = copy
            for slot in slots:
                routed[source, slot] = copy
        product = emit('mul', routed.get((left, pos), left), routed.get((right, pos), right))
        values = pending[out]
        values.append(product)
        seen[out] += 1
        if out in balanced:
            if seen[out] == 2:
                values[:] = [emit('add', *values)]
            elif seen[out] == 4:
                first, third, fourth = values
                values[:] = [emit('add', first, emit('add', third, fourth))]
        elif len(values) == 2:
            values[:] = [emit('add', *values)]
    return SSAProgram(ops, tuple(v for v, in pending))


def measure(prog, limit=1, cutoff=None):
    assign, score, exact = solve_tier_exact(prog, max_tier=7, time_limit=limit, cutoff=cutoff)
    if assign is not None:
        assert verify_classical_ssa(prog)
        return score, exact, emit_ir_from_ssa(prog, assign)
    return score, exact, None


def main():
    original, _ = parse_ir_to_ssa((WORK / 'incumbent.ir').read_text())
    terms = transpose(original)
    incumbent_codes = [op.code for op in original.ops if op.code != 'copy']
    orders = {
        'reverse': terms,
        'adjoint-panel': sorted(terms, key=lambda term: term[0] % 4),
        'row-pair-weave': sorted(terms, key=lambda term: (term[0] % 4, term[0] // 8)),
    }
    best = 10000
    for name, order in orders.items():
        for gap, minimum, chain in [(2, 2, False), (4, 3, False), (8, 2, True)]:
            captures = capture_runs(order, gap, minimum, chain)
            for balanced in (frozenset(), frozenset(range(0, 16, 3))):
                prog = lower(order, captures, balanced)
                assert incumbent_codes != [op.code for op in prog.ops if op.code != 'copy']
                score, exact, ir = measure(prog)
                print(name, gap, minimum, chain, len(balanced), len(captures), score, exact, flush=True)
                if ir is not None and score < best:
                    best = score
                    (WORK / 'probe_best.ir').write_text(ir)


if __name__ == '__main__':
    main()
