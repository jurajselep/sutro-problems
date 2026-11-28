"""Test rank-preserving inner-index shears on fixed arithmetic traces."""
import argparse
from collections import defaultdict
from itertools import combinations, permutations, product
from pathlib import Path
import sys

WORK = Path(__file__).resolve().parent
SWARM = WORK.parents[2]
sys.path.insert(0, str(next((SWARM / "attempts").glob("attempt_0075_*/work"))))
import exact_alloc as ea

ea.TIER_CAPS_8 = tuple(2 * t - 1 for t in range(1, 100))


class Anchor:
    def __init__(self, path):
        self.raw = path.read_text()
        self.base, self.addresses = ea.parse_ir_to_ssa(self.raw)
        self.birth = {i: -1 for i in range(32)}
        self.last = defaultdict(lambda: -1)
        self.family = {i: i for i in range(32)}
        self.members = {i: [i] for i in range(32)}
        self.products = {}
        for pos, op in enumerate(self.base.ops):
            self.birth[op.dest] = pos
            for source in op.srcs:
                self.last[source] = pos
            if op.code == "copy" and op.srcs[0] in self.family:
                original = self.family[op.srcs[0]]
                self.family[op.dest] = original
                self.members[original].append(op.dest)
            if op.code == "mul":
                a, b = sorted(self.family[source] for source in op.srcs)
                i, k = divmod(a, 4)
                kb, j = divmod(b - 16, 4)
                assert k == kb
                self.products[i, k, j] = pos
        assert len(self.products) == 64

    def source(self, original, cut, route):
        if route == "home":
            return original
        return min(
            (v for v in self.members[original] if self.birth[v] < cut),
            key=lambda v: (self.last[v] < cut, ea.addr_cost(self.addresses[v]), -self.last[v]),
        )

    def shear(self, p, q, rows, cols, placement, route, projected=False):
        groups = defaultdict(list)
        for i, j in product(rows, cols):
            groups["sub", 16 + 4*p+j, 16 + 4*q+j].append(self.products[i, p, j])
            groups["add", 4*i+q, 4*i+p].append(self.products[i, q, j])
        insert = defaultdict(list)
        replacement = {}
        next_id = 32 + len(self.base.ops)
        for (code, original, partner), uses in groups.items():
            by_replica = defaultdict(list)
            for pos in uses:
                replaced = next(v for v in self.base.ops[pos].srcs if self.family[v] == original)
                by_replica[replaced].append(pos)
            if placement == "shared":
                subgroups = [(original, uses)]
            else:
                subgroups = by_replica.items()
            for replica, positions in subgroups:
                cut = min(positions)
                if placement == "capture" and replica >= 32:
                    cut = self.birth[replica]
                sources = (self.source(original, cut, route), self.source(partner, cut, route))
                preparation = (
                    ea.SSAOp("copy", next_id, sources[:1])
                    if projected else ea.SSAOp(code, next_id, sources)
                )
                insert[cut].append(preparation)
                for pos in positions:
                    replacement[pos] = original, next_id
                next_id += 1
        return self.rewrite(insert, replacement)

    def opposed(self, p, q, axis, line, mask, crosses=range(4), split_control=False):
        insert = defaultdict(list)
        replacement = {}
        next_id = 32 + len(self.base.ops)
        if axis == "B":
            entry = lambda k: 16 + 4*k + line
        else:
            entry = lambda k: 4*line + k

        def prepare(code, original, partner, cut):
            nonlocal next_id
            sources = (self.source(original, cut, "live"),)
            if code != "copy":
                sources += (self.source(partner, cut, "live"),)
            result = next_id
            next_id += 1
            insert[cut].append(ea.SSAOp(code, result, sources))
            return result

        first_use = {p: len(self.base.ops), q: len(self.base.ops)}
        for cross in crosses:
            pivot, other = (p, q) if mask & (1 << cross) else (q, p)
            i, j = (cross, line) if axis == "B" else (line, cross)
            sum_use = self.products[i, pivot, j]
            diff_use = self.products[i, other, j]
            first_use[pivot] = min(first_use[pivot], sum_use)
            if axis == "B":
                original, partner = 4*i + other, 4*i + pivot
            else:
                original, partner = 16 + 4*other + j, 16 + 4*pivot + j
            diff_value = prepare("copy" if split_control else "sub",
                                 original, partner, diff_use)
            replacement[diff_use] = original, diff_value
            replacement[sum_use] = entry(pivot), pivot

        if split_control:
            shared = {k: prepare("copy", entry(k), entry(k), first_use[k]) for k in (p, q)}
        else:
            prepared = prepare("add", entry(p), entry(q), min(first_use.values()))
            shared = {p: prepared, q: prepared}
        replacement = {pos: (original, shared.get(value, value))
                       for pos, (original, value) in replacement.items()}
        return self.rewrite(insert, replacement)

    def rewrite(self, insert, replacement):
        operations = []
        for pos, op in enumerate(self.base.ops):
            operations.extend(insert[pos])
            if pos in replacement:
                original, changed = replacement[pos]
                op = ea.SSAOp(op.code, op.dest, tuple(
                    changed if self.family[v] == original else v for v in op.srcs))
            operations.append(op)
        return ea.canonicalize_ssa(ea.SSAProgram(operations, self.base.outputs))


def allocate(trace, limit):
    peak = ea.extract_liveness_and_cliques(trace)[-1]
    # Tier t can absorb every interval using any tier >=t once it holds the whole peak.
    tiers = (peak + 2) // 2
    alloc, score, exact = ea.solve_tier_exact(trace, max_tier=tiers, time_limit=limit)
    return alloc, score, exact, peak


def project_physical(ir):
    """Remove mixed-operand reads without changing the physical writes."""
    inputs, ops, outputs = ea.mm._parse(ir)
    linear = set(inputs)
    projected = [",".join(map(str, inputs))]
    dropped_cost = 0
    for code, addresses in ops:
        dst, *sources = addresses
        assert len(sources) == (1 if code == "copy" else 2)
        linear_inputs = all(source in linear for source in sources)
        if code in ("add", "sub") and linear_inputs:
            dropped_cost += ea.addr_cost(sources[1])
            code = "copy"
            sources.pop()
        if code == "copy" and linear_inputs:
            linear.add(dst)
        else:
            linear.discard(dst)
        projected.append(f"{code} " + ",".join(map(str, [dst, *sources])))
    projected.append(",".join(map(str, outputs)))
    return "\n".join(projected) + "\n", dropped_cost


def cases(mode):
    full = tuple(range(4))
    if mode == "probe":
        yield 3, 2, full, (0,), "shared", "live"
        return
    if mode in ("opposed-probe", "opposed"):
        if mode == "opposed-probe":
            yield 2, 3, "B", 0, 0b0011
        else:
            for (p, q), axis, line, mask in product(
                combinations(full, 2), ("A", "B"), full, range(1, 15)
            ):
                yield p, q, axis, line, mask
        return
    if mode in ("strips", "captures"):
        rectangles = [(full, (j,)) for j in full] + [((i,), full) for i in full]
    elif mode == "cells":
        rectangles = [((i,), (j,)) for i, j in product(full, repeat=2)]
    else:
        pairs = list(combinations(full, 2))
        rectangles = list(product(pairs, pairs))
    variants = {
        "strips": [("shared", "live")],
        "captures": [("capture", "live"), ("shared", "home")],
        "cells": [("shared", "live"), ("capture", "live")],
        "squares": [("shared", "live"), ("capture", "live")],
    }[mode]
    for (p, q), (rows, cols), (placement, route) in product(
        permutations(full, 2), rectangles, variants
    ):
        yield p, q, rows, cols, placement, route


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=(
        "probe", "strips", "captures", "cells", "squares", "opposed-probe", "opposed",
    ))
    ap.add_argument("--anchor", type=Path, default=WORK / "control.ir")
    ap.add_argument("--label")
    ap.add_argument("--paired", action="store_true")
    ap.add_argument("--physical-check", action="store_true")
    args = ap.parse_args()
    opposed = args.mode.startswith("opposed")
    if opposed and args.physical_check:
        ap.error("opposed pivots have no common physical projection")
    label = args.label or args.mode
    anchor = Anchor(args.anchor)
    print("control", ea.verify_and_score_ir(anchor.raw), flush=True)
    best = float("inf")
    best_control = float("inf")
    seen = set()
    for case in cases(args.mode):
        trace = (anchor.opposed if opposed else anchor.shear)(*case)
        key = tuple(trace.ops)
        if key in seen:
            continue
        seen.add(key)
        alloc, score, exact, peak = allocate(trace, 2)
        improved = alloc and score < best
        if alloc:
            ir = ea.emit_ir_from_ssa(trace, alloc)
            assert ea.verify_and_score_ir(ir) == score
            if args.physical_check:
                projection, dropped = project_physical(ir)
                assert dropped > 0 and ea.verify_and_score_ir(projection) == score - dropped
            if improved:
                best = score
                (WORK / f"{label}_best.ir").write_text(ir)
                if args.physical_check:
                    (WORK / f"{label}_projected.ir").write_text(projection)
        copies = sum(op.code == "copy" for op in trace.ops)
        print("trace", case, "copies", copies, "peak", peak, "score", score, "exact", exact,
              flush=True)
        if args.paired:
            control = (anchor.opposed(*case, split_control=True) if opposed
                       else anchor.shear(*case, projected=True))
            control_alloc, control_score, control_exact, _ = allocate(control, 2)
            if control_alloc:
                control_ir = ea.emit_ir_from_ssa(control, control_alloc)
                assert ea.verify_and_score_ir(control_ir) == control_score
                if exact and control_exact and not opposed:
                    preparations = sum(op.code in ("add", "sub") for op in trace.ops) - 48
                    assert control_score <= score - preparations, case
                if improved:
                    (WORK / f"{label}_matched.ir").write_text(control_ir)
                if control_score < best_control:
                    best_control = control_score
                    (WORK / f"{label}_best_control.ir").write_text(control_ir)
            print("matched", case, "score", control_score, "exact", control_exact, flush=True)
    print("summary", len(seen), best, flush=True)
    if args.paired:
        print("best_control", best_control, flush=True)


if __name__ == "__main__":
    main()
