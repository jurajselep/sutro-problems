"""Enumerate two-sided rank-one replacements in a fixed outer-product trace."""
import argparse
from collections import Counter
from itertools import permutations
from pathlib import Path
import sys

WORK = Path(__file__).resolve().parent
ATTEMPTS = WORK.parents[1]
sys.path.insert(0, str(next(ATTEMPTS.glob("attempt_0075*/work"))))
import exact_alloc as ea


def variants(program, k_values, broad):
    semantics = ea.decompile_semantics(program)
    positions = {op.dest: pos for pos, op in enumerate(program.ops)}
    products = {
        (tag[1] // 4, tag[1] % 4, tag[2].bit_length() - 1): op
        for op in program.ops if op.code == "mul"
        for tag in [semantics[op.dest]]
    }
    assert len(products) == 64
    for (i, j, k), target in products.items():
        if k not in k_values:
            continue
        target_pos = positions[target.dest]
        for ii in range(4):
            for jj in range(4):
                if ii == i or jj == j:
                    continue
                others = [products[ii, jj, k], products[ii, j, k], products[i, jj, k]]
                if any(positions[other.dest] >= target_pos for other in others):
                    continue
                # Read each side's pure value from the replica already used by
                # the corresponding earlier product. Its SSA lifetime can extend.
                pivot = others[0]
                sources = {
                    tag: tuple(next(v for v in op.srcs if semantics[v][0] == tag)
                               for op in (target, pivot))
                    for tag in ("A", "B")
                }
                earliest = {
                    side: max(positions.get(source, -1) for source in pair) + 1
                    for side, pair in sources.items()
                }
                cuts = [(target_pos, target_pos), (max(earliest.values()),)*2]
                if broad:
                    cuts.extend([(earliest["A"], target_pos), (target_pos, earliest["B"]),
                                 (earliest["A"], earliest["B"])])
                for cuts_ab in dict.fromkeys(cuts):
                    for site in ("before_consumer", "after_final"):
                        orders = permutations(others) if broad else [others]
                        for order in orders:
                            yield (
                                (i, j, k, ii, jj, cuts_ab, site, tuple(o.dest for o in order)),
                                replace(program, target, sources, cuts_ab, site, order),
                            )


def replace(program, target, sources, cuts, site, order):
    a_sum, b_sum, first, second, third = range(32 + len(program.ops), 37 + len(program.ops))
    inserts = list(zip(cuts, (ea.SSAOp("add", a_sum, sources["A"]),
                              ea.SSAOp("add", b_sum, sources["B"]))))
    out_idx = next(i for i, v in enumerate(program.outputs)
                   if v in descendants_of(program, target.dest))
    outgoing = list(program.outputs)
    final = outgoing[out_idx]
    ops = []
    consumer = next(op.dest for op in program.ops if target.dest in op.srcs)
    repair_src = target.dest if site == "before_consumer" else final
    for index, op in enumerate(program.ops):
        ops.extend(new for cut, new in inserts if cut == index)
        if op.dest == target.dest:
            op = ea.SSAOp("mul", target.dest, (a_sum, b_sum))
        if site == "before_consumer" and op.dest == consumer:
            ops.extend(repair(repair_src, (first, second, third), order))
        if site == "before_consumer" and target.dest in op.srcs:
            op = ea.SSAOp(op.code, op.dest, tuple(third if v == target.dest else v for v in op.srcs))
        ops.append(op)
        if site == "after_final" and op.dest == final:
            ops.extend(repair(repair_src, (first, second, third), order))
            outgoing[out_idx] = third
    return ea.canonicalize_ssa(ea.SSAProgram(ops, tuple(outgoing)))


def descendants_of(program, value):
    """Return the original product and every value whose definition uses it."""
    descendants = {value}
    for op in program.ops:
        if any(src in descendants for src in op.srcs):
            descendants.add(op.dest)
    return descendants


def repair(source, destinations, order):
    for dest, pivot in zip(destinations, order):
        yield ea.SSAOp("sub", dest, (source, pivot.dest))
        source = dest


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("anchor", type=Path)
    parser.add_argument("--all-k", action="store_true")
    parser.add_argument("--broad", action="store_true")
    parser.add_argument("--name", default="pilot")
    args = parser.parse_args()

    original = args.anchor.read_text()
    program, _ = ea.parse_ir_to_ssa(original)
    addresses, score, exact = ea.solve_tier_exact(program, time_limit=5)
    reference = ea.verify_and_score_ir(original)
    assert exact and addresses and ea.verify_and_score_ir(ea.emit_ir_from_ssa(program, addresses)) == score
    print("control", reference, "optimum", score, flush=True)
    results = Counter()
    seen = set()
    best = 10**9
    k_values = range(4) if args.all_k else [3]
    for key, changed in variants(program, k_values, args.broad):
        fingerprint = (tuple(changed.ops), changed.outputs)
        if fingerprint in seen:
            continue
        seen.add(fingerprint)
        addresses, score, exact = ea.solve_tier_exact(
            changed, max_tier=7, time_limit=1.0,
        )
        if addresses:
            ir = ea.emit_ir_from_ssa(changed, addresses)
            assert ea.verify_and_score_ir(ir) == score
            if score < best:
                best = score
                (WORK / f"rectangle-{args.name}.ir").write_text(ir)
                print("new best", score, exact, key, flush=True)
        status = "exact" if exact else "open"
        results[status, score] += 1
        print("case", len(seen), status, score, key, flush=True)
    print("summary", len(seen), dict(sorted(results.items())), "witness", best, flush=True)


if __name__ == "__main__":
    main()
