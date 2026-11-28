"""Screen the smallest strips sharing a mixed operand across opposite pivots."""
from itertools import combinations, product

from audit_cutoff import certificate
from inner_shear import Anchor, WORK, allocate, ea


def main():
    anchor = Anchor(WORK / "control.ir")
    full = tuple(range(4))
    rankings = []
    for (p, q), axis, line, crosses, pivot_user in product(
        combinations(full, 2), ("A", "B"), full, combinations(full, 2), (0, 1)
    ):
        case = p, q, axis, line, 1 << crosses[pivot_user], crosses
        lower = certificate(anchor.opposed(*case))
        rankings.append((lower, case))
        print("bound", lower, case, flush=True)

    rankings.sort()
    print("screened", len(rankings), "minimum", rankings[0][0],
          "unresolved_at_664", sum(bound <= 664 for bound, _ in rankings), flush=True)
    best = float("inf")
    for lower, case in rankings:
        if lower >= best:
            break
        trace = anchor.opposed(*case)
        coloring, score, exact, _ = allocate(trace, 2)
        print("exact_check", lower, case, score, exact, flush=True)
        if not coloring:
            continue
        ir = ea.emit_ir_from_ssa(trace, coloring)
        assert ea.verify_and_score_ir(ir) == score
        if score < best:
            best = score
            (WORK / "opposed-pairs_best.ir").write_text(ir)
            control = anchor.opposed(*case, split_control=True)
            control_coloring, control_score, control_exact, _ = allocate(control, 2)
            if control_coloring:
                control_ir = ea.emit_ir_from_ssa(control, control_coloring)
                assert ea.verify_and_score_ir(control_ir) == control_score
                (WORK / "opposed-pairs_matched.ir").write_text(control_ir)
            print("best_and_matched", case, best, control_score, control_exact, flush=True)
    print("summary", best, flush=True)


if __name__ == "__main__":
    main()
