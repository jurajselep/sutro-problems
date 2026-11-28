"""Enumerate elementary free-index encodings with donor reductions."""
import argparse
import sys
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(next(HERE.glob("../../attempt_0097*/work"))))
from exact_alloc import (
    SSAOp, SSAProgram, addr_cost, canonicalize_ssa, decompile_semantics,
    emit_ir_from_ssa, extract_liveness_and_cliques, parse_ir_to_ssa,
    solve_tier_exact, verify_and_score_ir,
)

base, physical = parse_ir_to_ssa((HERE / "control.ir").read_text())
sem = decompile_semantics(base)
_, birth, end, _, _, _ = extract_liveness_and_cliques(base)
versions = defaultdict(list)
partials = {}
products = {}
for value, tag in sem.items():
    if tag[0] != "C":
        versions[tag].append(value)
    else:
        _, cell, mask = tag
        partials[cell, mask] = value
for slot, op in enumerate(base.ops):
    if op.code == "mul":
        _, cell, mask = sem[op.dest]
        products[cell, mask] = slot


def cell_at(side, index, orthogonal):
    return index * 4 + orthogonal if side == "A" else orthogonal * 4 + index


def operand_at(side, index, inner):
    return (side, index, inner) if side == "A" else (side, inner, index)


def supply(tag, gap, policy):
    return min(
        (v for v in versions[tag] if birth[v] <= gap),
        key=lambda v: (end[v] <= gap, addr_cost(physical[v]), -end[v])
        if policy == "live" else (addr_cost(physical[v]), -end[v]),
    )


def traces(mode):
    for side, donor, receiver in ((side, d, r)
                                 for side in ("A", "B")
                                 for d, r in permutations(range(4), 2)):
        for mask in ([15] if mode == "full" else range(1, 16)):
            eligible = [
                j for j in range(4)
                if all((cell_at(side, x, j), mask) in partials
                       for x in (donor, receiver))
            ]
            subsets = [tuple(range(4))] if mode == "full" else [
                subset for size in range(1, len(eligible) + 1)
                for subset in combinations(eligible, size)
                if mask != 15 or size != 4
            ]
            for columns in subsets:
                yield side, donor, receiver, mask, columns


def make_trace(side, donor, receiver, mask, columns, mode="live", overrides=None,
               root_decode=False, project=None):
    inserted = defaultdict(list)
    replace_mul = {}
    replace_partial = {}
    receiver_reads = {}
    form_values = set()
    next_value = 32 + len(base.ops)

    def insert(gap, code, srcs):
        nonlocal next_value
        value = next_value
        next_value += 1
        inserted[gap].append(SSAOp(code, value, srcs))
        return value

    for k in range(4):
        if not mask & (1 << k):
            continue
        slots = [products[cell_at(side, receiver, j), 1 << k] for j in columns]
        tags = [operand_at(side, x, k) for x in (donor, receiver)]
        gap = min(slots)
        if overrides and k in overrides:
            gap, sources = overrides[k]
        else:
            sources = tuple(supply(tag, gap, mode) for tag in tags)
        form = insert(gap, "add", sources)
        receiver_reads[form] = sources[1]
        form_values.add(form)
        replace_mul.update(dict.fromkeys(slots, form))

    for j in columns:
        left = partials[cell_at(side, receiver, j), 15 if root_decode else mask]
        right = partials[cell_at(side, donor, j), mask]
        gap = max(birth[left], birth[right])
        replace_partial[left] = insert(gap, "sub", (left, right))
        receiver_reads[replace_partial[left]] = left

    # If a donor arrives later than a receiver's original parent operation,
    # delay that parent and its ancestors until the decoded child is ready.
    new_ops = []
    ready = set(range(32))
    pending = []

    def flush():
        while pending:
            for index, op in enumerate(pending):
                if all(src in ready for src in op.srcs):
                    new_ops.append(op)
                    ready.add(op.dest)
                    pending.pop(index)
                    break
            else:
                return

    for slot in range(len(base.ops) + 1):
        pending.extend(inserted[slot])
        flush()
        if slot == len(base.ops):
            break
        op = base.ops[slot]
        srcs = tuple(replace_partial.get(src, src) for src in op.srcs)
        if slot in replace_mul:
            srcs = tuple(replace_mul[slot] if sem[src][0] == side else src for src in srcs)
        pending.append(SSAOp(op.code, op.dest, srcs))
        flush()
    assert not pending
    outputs = tuple(replace_partial.get(value, value) for value in base.outputs)
    if project is not None:
        keep_form, keep_decode = project
        redirects = {}
        projected = []
        for op in new_ops:
            if op.dest in receiver_reads:
                source = receiver_reads[op.dest]
                keep = keep_form if op.dest in form_values else keep_decode
                if not keep:
                    redirects[op.dest] = redirects.get(source, source)
                    continue
                op = SSAOp("copy", op.dest, (source,))
            projected.append(SSAOp(op.code, op.dest,
                                   tuple(redirects.get(src, src) for src in op.srcs)))
        new_ops = projected
        outputs = tuple(redirects.get(value, value) for value in outputs)
    return canonicalize_ssa(SSAProgram(new_ops, outputs))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=("full", "partial"))
    opts = parser.parse_args()
    _, control, exact = solve_tier_exact(base, max_tier=8, time_limit=2)
    assert control == 665 and exact
    best = float("inf")
    for spec in traces(opts.mode):
        trace = make_trace(*spec)
        allocation, score, exact = solve_tier_exact(
            trace, max_tier=8, time_limit=2,
            cutoff=None if opts.mode == "full" else best,
        )
        counts = Counter(op.code for op in trace.ops)
        print(repr(spec), score, exact, bool(allocation), counts["copy"], flush=True)
        if allocation and score < best:
            best = score
            ir = emit_ir_from_ssa(trace, allocation)
            assert verify_and_score_ir(ir) == score
            (HERE / f"best-{opts.mode}.ir").write_text(ir)


if __name__ == "__main__":
    main()
