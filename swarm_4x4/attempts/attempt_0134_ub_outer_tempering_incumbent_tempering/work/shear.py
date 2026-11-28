"""Splice shared elementary shears into an incumbent SSA trace."""
import argparse
import re
import sys
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path.insert(0, str(next(here.glob("../../attempt_0097*/work"))))
from exact_alloc import (
    SSAOp, SSAProgram, addr_cost, canonicalize_ssa, decompile_semantics,
    emit_ir_from_ssa, extract_liveness_and_cliques, parse_ir_to_ssa,
    solve_tier_exact, verify_and_score_ir,
)

base, physical = parse_ir_to_ssa((here.parent / "candidate/best_4x4.ir").read_text())
semantics = decompile_semantics(base)
_, birth, end, _, _, _ = extract_liveness_and_cliques(base)
versions = defaultdict(list)
for value, tag in semantics.items():
    if tag[0] in ("A", "B"):
        versions[tag].append(value)
products = {}
for slot, op in enumerate(base.ops):
    if op.code == "mul":
        _, cell, mask = semantics[op.dest]
        products[cell // 4, mask.bit_length() - 1, cell % 4] = slot

def supply(tag, slot, routing, forbidden=()):
    available = [v for v in versions[tag] if birth[v] <= slot and v not in forbidden]
    if routing == "alive":
        live = [v for v in available if end[v] > slot]
        if live:
            available = live
    return min(available, key=lambda v: (addr_cost(physical[v]), -end[v]))

def form_specs(rows, cols, k, l, cells=None):
    cells = set(product(rows, cols)) if cells is None else cells
    for i in rows:
        yield ("A", i), "add", (("A", i, k), ("A", i, l)), min(
            products[i, k, j] for j in cols if (i, j) in cells
        )
    for j in cols:
        yield ("B", j), "sub", (("B", l, j), ("B", k, j)), min(
            products[i, l, j] for i in rows if (i, j) in cells
        )

def make_trace(rows, cols, k, l, capture, routing, overrides=None, cells=None, forbidden=()):
    new_ops = []
    inserted = defaultdict(list)
    forms = {}
    for key, opcode, tags, deadline in form_specs(rows, cols, k, l, cells):
        if overrides and key in overrides:
            deadline, srcs = overrides[key]
        else:
            if capture == "earlier":
                slots = range(max(0, deadline - 24), deadline + 1)
                deadline = min(
                    slots,
                    key=lambda s: (
                        sum(addr_cost(physical[supply(t, s, routing, forbidden)]) for t in tags),
                        -s,
                    ),
                )
            srcs = tuple(supply(t, deadline, routing, forbidden) for t in tags)
        value = 32 + len(base.ops) + len(forms)
        inserted[deadline].append(SSAOp(opcode, value, srcs))
        forms[key] = value
    replacements = {}
    for i, j in (product(rows, cols) if cells is None else sorted(cells)):
        replacements[products[i, k, j]] = ("A", forms["A", i])
        replacements[products[i, l, j]] = ("B", forms["B", j])
    for slot, op in enumerate(base.ops):
        new_ops.extend(inserted[slot])
        if slot in replacements:
            side, value = replacements[slot]
            op = SSAOp(op.code, op.dest, tuple(
                value if semantics[s][0] == side else s for s in op.srcs
            ))
        new_ops.append(op)
    return canonicalize_ssa(SSAProgram(new_ops, base.outputs))

def retime():
    records = {}
    for mode in ("rectangles", "early"):
        for line in (here / f"{mode}.log").read_text().splitlines():
            match = re.fullmatch(
                r"(\(.*?\)) (\(.*?\)) (\d) (\d) (?:bound|excluded|cost) (\d+) (?:False|True) (\d+)",
                line,
            )
            if match is None:
                continue
            row, col, k, l, cost, copies = match.groups()
            rows = tuple(map(int, re.findall(r"\d", row)))
            cols = tuple(map(int, re.findall(r"\d", col)))
            spec = rows, cols, int(k), int(l)
            records[spec] = min(records.get(spec, (10**9, 99)), (int(cost), int(copies)))
    rank = sorted(records, key=lambda spec: records[spec])
    targets = rank[:8]
    targets.extend([spec for spec in rank if records[spec][1] < 25][:4])
    global_best = float("inf")
    for spec in dict.fromkeys(targets):
        overrides = {}
        start = make_trace(*spec, "latest", "alive")
        assignment, best, exact = solve_tier_exact(start, max_tier=8, time_limit=2)
        assert exact and assignment
        witness = emit_ir_from_ssa(start, assignment)
        before = best
        visits = 0
        for key, _, tags, deadline in form_specs(*spec):
            selected = None
            for operands in product(*(versions[tag] for tag in tags)):
                for slot in range(max(birth[src] for src in operands), deadline + 1):
                    trial = overrides | {key: (slot, operands)}
                    trace = make_trace(*spec, "latest", "alive", trial)
                    assignment, cost, _ = solve_tier_exact(
                        trace, cutoff=best, max_tier=8, time_limit=1
                    )
                    visits += 1
                    if assignment and cost < best:
                        best = cost
                        witness = emit_ir_from_ssa(trace, assignment)
                        selected = (slot, operands)
            if selected is not None:
                overrides[key] = selected
        print(spec, before, best, visits, overrides, flush=True)
        if best < global_best:
            global_best = best
            assert verify_and_score_ir(witness) == best
            (here / "best-retime.ir").write_text(witness)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=("full", "rectangles", "early", "retime"))
    opts = parser.parse_args()
    if opts.mode == "retime":
        retime()
        return
    all_indices = tuple(range(4))
    if opts.mode == "full":
        rectangles = [(all_indices, all_indices)]
    else:
        subsets = [r for n in range(1, 5) for r in combinations(all_indices, n)]
        rectangles = list(product(subsets, repeat=2))
        rectangles.sort(key=lambda rc: (len(rc[0]) + len(rc[1]), rc))
    control, score, exact = solve_tier_exact(base, max_tier=8, time_limit=2)
    assert control is not None and score == 665 and exact
    best = float("inf")
    for (rows, cols), (k, l) in product(rectangles, permutations(all_indices, 2)):
        candidate = make_trace(
            rows, cols, k, l, "earlier" if opts.mode == "early" else "latest", "alive"
        )
        assignment, cost, exact = solve_tier_exact(
            candidate, max_tier=8,
            cutoff=None if opts.mode == "full" else best,
            time_limit=1,
        )
        counts = Counter(op.code for op in candidate.ops)
        print(rows, cols, k, l, "cost" if assignment else "excluded", cost, exact,
              counts["copy"], flush=True)
        if assignment is not None and cost < best:
            ir = emit_ir_from_ssa(candidate, assignment)
            assert verify_and_score_ir(ir) == cost
            (here / f"best-{opts.mode}.ir").write_text(ir)
            best = cost

if __name__ == "__main__":
    main()
