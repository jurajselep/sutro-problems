"""Three-channel basis change, with the unchanged products in archive order."""
import argparse
from itertools import combinations, permutations, product
from pathlib import Path
import json
import sys

WORK = Path(__file__).resolve().parent
ATTEMPTS = WORK.parents[1]
sys.path.insert(0, str(next(ATTEMPTS.glob("attempt_0075*/work"))))
import exact_alloc as ea
sys.path.insert(0, str(next(ATTEMPTS.glob("attempt_0429*/work"))))
from audit import integer_floor


def rewrite(base, rows, cols, support, order, batch=None, pure_control=False):
    semantics = ea.decompile_semantics(base)
    channels = dict(zip(support, order))
    ops = []
    # Replicas introduced by unchanged instructions are available at their old slots.
    pure = {semantics[i]: i for i in range(32)}
    prepared = {}
    fresh = 32 + len(base.ops)

    def emit(code, left, right):
        nonlocal fresh
        result = fresh
        fresh += 1
        ops.append(ea.SSAOp(code, result, (left, right)))
        return result

    def prepare(side, lane, channel):
        key = side, lane, channel
        if key in prepared:
            return prepared[key]

        def orig(index):
            k = support[index]
            tag = (side, lane, k) if side == "A" else (side, k, lane)
            return pure[tag]

        if side == "A":
            if channel == 0:
                value = emit("add", orig(0), orig(1))
            elif channel == 1:
                value = emit("add", orig(1), orig(2))
            elif (side, lane, 1) in prepared:
                value = emit("add", orig(0), prepared[side, lane, 1])
            else:
                value = emit("add", prepare(side, lane, 0), orig(2))
        else:
            if channel == 0:
                value = emit("sub", orig(1), orig(2))
            elif channel == 1:
                value = emit("sub", orig(1), orig(0))
            elif (side, lane, 1) in prepared:
                value = emit("sub", orig(2), prepared[side, lane, 1])
            else:
                value = emit("sub", orig(0), prepare(side, lane, 0))
        prepared[key] = value
        return value

    scheduled = base.ops
    if batch is not None:
        cut, moved = batch
        moved_set = set(moved)
        scheduled = [op for i, op in enumerate(base.ops[:cut]) if i not in moved_set]
        scheduled.extend(base.ops[i] for i in moved)
        scheduled.extend(op for i, op in enumerate(base.ops[cut:], cut) if i not in moved_set)

    for op in scheduled:
        tag = semantics[op.dest]
        if op.code == "copy" and tag[0] in {"A", "B"}:
            pure[tag] = op.dest
        if op.code == "mul":
            _, out, mask = tag
            row, col = divmod(out, 4)
            k = mask.bit_length() - 1
            if row in rows and col in cols and k in channels:
                channel = channels[k]
                srcs = ((pure["A", row, k], pure["B", k, col]) if pure_control
                        else (prepare("A", row, channel), prepare("B", col, channel)))
                op = ea.SSAOp("mul", op.dest, srcs)
        ops.append(op)
    return ea.canonicalize_ssa(ea.SSAProgram(ops, base.outputs))


def run(args):
    best = float("inf")
    seen = set()
    for anchor in args.anchors:
        raw = anchor.read_text()
        print("control", anchor, ea.verify_and_score_ir(raw), flush=True)
        base, _ = ea.parse_ir_to_ssa(raw)
        if args.broad or args.full_width:
            groups = [(i,) for i in range(4)] + list(combinations(range(4), 2))
            rectangles = (product(groups, groups) if not args.full_width else
                          [(g, tuple(range(4))) for g in groups] +
                          [(tuple(range(4)), g) for g in groups])
            patches = ((r, c, k) for r, c in rectangles for k in combinations(range(4), 3))
        else:
            patches = [((1, 2), (0, 1), (1, 2, 3))]
        for rows, cols, support in patches:
            for order in permutations(range(3)):
                pg = rewrite(base, rows, cols, support, order)
                signature = (tuple(pg.ops), pg.outputs)
                if signature in seen:
                    continue
                seen.add(signature)
                key = [anchor.name, rows, cols, support, order]
                floor = integer_floor(pg)
                record = {"case": key, "floor": floor}
                if not (args.broad or args.full_width) or floor <= best:
                    peak = ea.extract_liveness_and_cliques(pg)[-1]
                    # The integer floor also covers addresses in higher tiers.
                    tiers = 7 if peak <= 49 else 8
                    assert peak <= tiers**2
                    mapping, cost, exact = ea.solve_tier_exact(
                        pg, max_tier=tiers, time_limit=2,
                    )
                    record.update(cost=cost, exact=exact, peak=peak)
                    if mapping:
                        ir = ea.emit_ir_from_ssa(pg, mapping)
                        assert ea.verify_and_score_ir(ir) == cost
                        if cost < best:
                            best = cost
                            (WORK / (args.name + "-best.ir")).write_text(ir)
                            (WORK / (args.name + "-best.json")).write_text(
                                json.dumps(record) + "\n",
                            )
                print(json.dumps(record), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("anchors", nargs="+", type=Path)
    scope = parser.add_mutually_exclusive_group()
    scope.add_argument("--broad", action="store_true")
    scope.add_argument("--full-width", action="store_true")
    parser.add_argument("--name", default="pilot")
    run(parser.parse_args())
