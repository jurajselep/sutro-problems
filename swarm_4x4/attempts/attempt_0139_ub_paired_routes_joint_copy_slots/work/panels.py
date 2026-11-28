"""Transpose square restrictions of an incumbent's linear maps."""
import argparse
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
from time import monotonic

from adjoint import HERE, ea


def dependencies(program):
    aliases = {i: i for i in range(32)}
    products = {}
    for op in program.ops:
        if op.code == "copy":
            aliases[op.dest] = aliases[op.srcs[0]]
        elif op.code == "mul":
            a, b = sorted(aliases[src] for src in op.srcs)
            row, k = divmod(a, 4)
            inner, col = divmod(b - 16, 4)
            assert k == inner
            products[row, k, col] = op.dest
        else:
            assert op.code == "add"
    assert len(products) == 64
    return aliases, products


def restrictions(products, sizes, fibers=1, support="full"):
    for fixed in ("B", "A"):
        for group in combinations(range(4), fibers):
            for size in sizes:
                for k_set in combinations(range(4), size):
                    for out_set in combinations(range(4), size):
                        for out_tuple in permutations(out_set):
                            forward = dict(zip(k_set, out_tuple))
                            inverse = dict(zip(out_tuple, k_set))
                            if fixed == "B":
                                terms = {
                                    products[independent, k, out]:
                                    products[independent, inverse[out], forward[k]]
                                    for independent in group for k in k_set for out in out_set
                                }
                            else:
                                terms = {
                                    products[out, k, independent]:
                                    products[forward[k], inverse[out], independent]
                                    for independent in group for k in k_set for out in out_set
                                }
                            if support == "orbit":
                                # An off-diagonal pair and a fixed point are
                                # closed under the restricted transpose.
                                diagonal = sorted(v for v in terms if v == terms[v])
                                pairs = sorted((v, partner) for v, partner in terms.items() if v < partner)
                                supports = (sorted((*pair, v)) for pair in pairs for v in diagonal)
                            else:
                                supports = (sorted(terms),)
                            for slots in supports:
                                yield (fixed, group, k_set, out_tuple, tuple(slots)), dict(
                                    zip(slots, (terms[v] for v in reversed(slots)))
                                )


def rewrite(program, aliases, mapping, routing="incumbent", reduction="old"):
    original = {op.dest: op for op in program.ops}
    available = set(range(32))
    latest = {i: i for i in range(32)}
    operations = []
    delayed = []
    panel_sums = {}
    leaf_to_output = {}
    replaced_adds = set()
    split_outputs = set()
    arrival_counts = Counter()
    next_value = 32 + len(program.ops)

    def leaves(value):
        if original[value].code == "mul":
            return {value}
        return set().union(*(leaves(src) for src in original[value].srcs))

    if reduction != "old":
        for out in program.outputs:
            all_leaves = leaves(out)
            if all_leaves & mapping.keys():
                leaf_to_output.update(dict.fromkeys(all_leaves, out))
                if reduction == "split" and all_leaves - mapping.keys():
                    split_outputs.add(out)
                stack = [out]
                while stack:
                    add = stack.pop()
                    if original[add].code == "add":
                        replaced_adds.add(add)
                        stack.extend(original[add].srcs)

    def append(op):
        assert op.dest not in available and all(s in available for s in op.srcs)
        operations.append(op)
        available.add(op.dest)

    def stage(value):
        if value not in available:
            op = original[value]
            assert op.code == "copy"
            stage(op.srcs[0])
            append(op)
        return value

    for op in program.ops:
        if op.code == "copy":
            if routing != "jit":
                stage(op.dest)
            latest[aliases[op.dest]] = op.dest
        elif op.code == "mul":
            target = mapping.get(op.dest, op.dest)
            operands = original[target].srcs
            if target in mapping:
                if routing == "incumbent":
                    operands = tuple(
                        src if src in available else latest[aliases[src]]
                        for src in operands
                    )
                elif routing == "recent":
                    operands = tuple(latest[aliases[src]] for src in operands)
                elif routing == "root":
                    operands = tuple(aliases[src] for src in operands)
            if routing in ("pull", "jit"):
                operands = tuple(stage(src) for src in operands)
            append(ea.SSAOp("mul", target, operands))
            if target in leaf_to_output:
                out = leaf_to_output[target]
                group = out in split_outputs and target in mapping
                key = (out, group)
                arrival_counts[out] += 1
                if key in panel_sums:
                    final = arrival_counts[out] == 4
                    dest = out if final and out not in split_outputs else next_value
                    append(ea.SSAOp("add", dest, (panel_sums[key], target)))
                    next_value += 1
                    panel_sums[key] = dest
                else:
                    panel_sums[key] = target
                if arrival_counts[out] == 4 and out in split_outputs:
                    append(ea.SSAOp("add", out, (panel_sums[out, False], panel_sums[out, True])))
        elif op.dest not in replaced_adds:
            delayed.append(op)
        kept = []
        for add in delayed:
            if all(src in available for src in add.srcs):
                append(add)
            else:
                kept.append(add)
        delayed = kept
    assert not delayed
    return ea.canonicalize_ssa(ea.SSAProgram(operations, program.outputs))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seeds", nargs="*", type=Path, default=[HERE / "frozen.ir"])
    parser.add_argument("--sizes", type=int, nargs="+", default=[2, 3, 4])
    parser.add_argument("--fibers", type=int, default=1)
    parser.add_argument("--support", choices=("full", "orbit"), default="full")
    parser.add_argument("--routing", choices=("incumbent", "recent", "root", "pull", "jit"), nargs="+",
                        default=["incumbent", "recent", "root"])
    parser.add_argument("--reduction", choices=("old", "chain", "split"), nargs="+", default=["old"])
    parser.add_argument("--seconds", type=float, default=150)
    args = parser.parse_args()
    start = monotonic()
    best = 10000
    seen = set()
    for seed in args.seeds:
        program, _ = ea.parse_ir_to_ssa(seed.read_text())
        aliases, products = dependencies(program)
        assert rewrite(program, aliases, {}) == program
        counts = Counter()
        for panel, mapping in restrictions(products, args.sizes, args.fibers, args.support):
            if all(slot == target for slot, target in mapping.items()):
                counts["identity"] += 1
                continue
            for routing, reduction in product(args.routing, args.reduction):
                if monotonic() - start >= args.seconds:
                    print("timeout", seed.name, dict(counts), flush=True)
                    return
                trace = rewrite(program, aliases, mapping, routing, reduction)
                key = (tuple(trace.ops), trace.outputs)
                if key in seen:
                    counts["duplicate"] += 1
                    continue
                seen.add(key)
                allocation, cost, exact = ea.solve_tier_exact(
                    trace, max_tier=8, cutoff=best, time_limit=2,
                )
                counts["exact" if exact else "other"] += 1
                if allocation and cost < best:
                    ir = ea.emit_ir_from_ssa(trace, allocation)
                    assert ea.verify_and_score_ir(ir) == cost
                    best = cost
                    (HERE / f"panel_f{args.fibers}_{args.support}_{args.reduction[0]}_{best}.ir").write_text(ir)
                    print("best", best, exact, seed.name, panel, routing, reduction, flush=True)
                    if best < 665 and exact:
                        return
        print(seed.name, dict(counts), "best", best, flush=True)


if __name__ == "__main__":
    main()
