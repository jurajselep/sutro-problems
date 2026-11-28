from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path
import os
import random
import sys

HERE = Path(__file__).resolve().parent
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
sys.path.insert(0, str(next(HERE.parent.parent.glob("attempt_0009*/work"))))
import exact_alloc as ea


def graph(program):
    children = defaultdict(list)
    root = {v: v for v in range(32)}
    for op in program.ops:
        root[op.dest] = root[op.srcs[0]] if op.code == 'copy' else op.dest
        for arg, source in enumerate(op.srcs):
            children[source].append((op.dest, arg))
    for v in program.outputs:
        children[v].append((32 + len(program.ops), 0))
    return root, children


def pairs(program):
    root, users = graph(program)
    copies = [op.dest for op in program.ops if op.code == 'copy']
    for a, b in combinations(copies, 2):
        if root[a] == root[b] and max(v for v, _ in users[a]) > b:
            yield a, b


def rewrite(program, a, b, gap, source, order=None):
    ops = []
    order = order or range(32, 32 + len(program.ops))
    for idx, v in enumerate(order):
        if idx == gap:
            ops.append(ea.SSAOp('copy', a, (source,)))
        if v not in (a, b):
            op = program.ops[v - 32]
            ops.append(ea.SSAOp(op.code, v, tuple(a if s == b else s for s in op.srcs)))
    return valid(ops, program.outputs)


def valid(ops, outputs):
    seen = set(range(32))
    for op in ops:
        if not all(s in seen for s in op.srcs):
            return
        seen.add(op.dest)
    if all(v in seen for v in outputs):
        return ea.canonicalize_ssa(ea.SSAProgram(ops, outputs))


def moves(program, order=None):
    root, users = graph(program)
    order = list(order or range(32, 32 + len(program.ops)))
    index = {v: i for i, v in enumerate(order)}
    for a, b in pairs(program):
        consumers = [v for v, _ in users[a] + users[b] if v not in (a, b)]
        first = min(index.get(v, len(order)) for v in consumers)
        for source in root:
            if root[source] != root[a] or source in (a, b):
                continue
            earliest = index.get(source, -1) + 1
            for gap in range(earliest, first + 1):
                yield a, b, gap, source, first


def check(program, cutoff):
    physical, score, exact = ea.solve_tier_exact(program, cutoff=cutoff, time_limit=2)
    if physical:
        ir = ea.emit_ir_from_ssa(program, physical)
        assert ea.verify_and_score_ir(ir) == score
        return score, ir, exact
    return score, None, exact


def probe():
    for name in ('control', 'twin'):
        program, _ = ea.parse_ir_to_ssa((HERE / f'{name}.ir').read_text())
        root, uses = graph(program)
        print(name, 'verified', ea.verify_and_score_ir((HERE / f'{name}.ir').read_text()),
              'pairs', [(root[a], a, b, uses[a], uses[b]) for a,b in pairs(program)], flush=True)
        scores = Counter()
        seen = set()
        for a, b, gap, source, first in moves(program):
            if gap < first - 2:
                continue
            proposal = rewrite(program, a, b, gap, source)
            if proposal is None or tuple(proposal.ops) in seen:
                continue
            seen.add(tuple(proposal.ops))
            score, ir, exact = check(proposal, 690)
            scores[score, exact] += 1
            if ir and score == min(s for s, _ in scores):
                print('witness', name, score, a,b,gap,source, flush=True)
                (HERE / f'{name}_coalesced.ir').write_text(ir)
        print('probe', name, dict(scores), flush=True)


if __name__ == '__main__':
    probe()
