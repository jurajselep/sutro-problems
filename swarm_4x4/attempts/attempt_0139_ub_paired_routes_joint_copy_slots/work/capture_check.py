"""Check whether two existing captures can remove the best panel's cost gap."""
import argparse
from collections import defaultdict
from itertools import product

from panels import HERE, ea


def trials(trace):
    roots = (19, 23)  # B[0,3] and B[1,3]
    captures = tuple(
        next(op for op in trace.ops if op.code == "copy" and op.srcs == (root,))
        for root in roots
    )
    remainder = [op for op in trace.ops if op not in captures]
    first_use = [
        next(i for i, op in enumerate(remainder) if capture.dest in op.srcs)
        for capture in captures
    ]
    for gaps in product(*(range(i + 1) for i in first_use)):
        before = defaultdict(list)
        for capture, gap in zip(captures, gaps):
            before[gap].append(capture)
        # The captures read different original inputs. They commute when
        # emitted in one gap, so check both orderings for their live tiers.
        for reverse in range(2 if gaps[0] == gaps[1] else 1):
            ops = []
            for i, op in enumerate(remainder):
                pair = before.get(i, ())
                ops.extend(reversed(pair) if reverse else pair)
                ops.append(op)
            yield gaps, reverse, ea.canonicalize_ssa(ea.SSAProgram(ops, trace.outputs))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certify", action="store_true")
    args = parser.parse_args()
    trace, _ = ea.parse_ir_to_ssa((HERE / "panel_672.ir").read_text())
    cases = trials(trace)
    if args.certify:
        from certify_panels import lower_bound

        floors = [lower_bound(trial) for _, _, trial in cases]
        print("trials", len(floors), "integer lower bound", min(floors))
        return
    best = 672
    checked = 0
    for gaps, reverse, trial in cases:
        placement, cost, exact = ea.solve_tier_exact(
            trial, max_tier=8, cutoff=best, time_limit=2
        )
        checked += 1
        if placement and cost < best:
            ir = ea.emit_ir_from_ssa(trial, placement)
            assert ea.verify_and_score_ir(ir) == cost
            best = cost
            (HERE / f"capture_{best}.ir").write_text(ir)
            print("best", best, gaps, reverse, exact, flush=True)
    print("trials", checked, "best", best, flush=True)


if __name__ == "__main__":
    main()
