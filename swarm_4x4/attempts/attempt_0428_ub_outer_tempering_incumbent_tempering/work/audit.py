"""Use integer capacity prices to certify rotating parity at all address tiers."""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import argparse
import sys

from parity import (
    WORK, build, cases, parse_ir_to_ssa, solve_tier_exact, emit_ir_from_ssa,
    verify_and_score_ir,
)

sys.path.insert(0, str(next(WORK.parent.parent.glob("attempt_0368*/work"))))
from bounds import price_bound
from exact_alloc import extract_liveness_and_cliques

CONTROL, _ = parse_ir_to_ssa((WORK / "control.ir").read_text())


def round_trip(program, cap):
    _, _, _, weights, cliques, _ = extract_liveness_and_cliques(program)
    bound = price_bound(weights, cliques)
    if bound > cap:
        return bound, None, True
    assignment, score, exact = solve_tier_exact(program, max_tier=8, time_limit=4)
    if not assignment:
        return bound, None, False
    ir = emit_ir_from_ssa(program, assignment)
    assert bound <= score == verify_and_score_ir(ir)
    return bound, (score, ir, exact), score == bound


def jobs(items, cap):
    results = []
    for case in items:
        program = build(CONTROL, *case, "parity")
        results.append((case, *round_trip(program, cap)))
    return results


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--workers", type=int, default=2)
    args = parser.parse_args()
    menu = [tuple(case) for _, _, *case in cases(CONTROL, wide=True)]
    batch = 32
    counts = Counter()
    best = 675
    smallest = 10**9
    completed = 0
    with ProcessPoolExecutor(args.workers) as pool:
        chunks = [menu[i:i+batch] for i in range(0, len(menu), batch)]
        for results in pool.map(jobs, chunks, [674]*len(chunks)):
            for case, bound, witness, closed in results:
                completed += 1
                smallest = min(bound, smallest)
                counts[bound] += 1
                if witness is not None:
                    score, ir, exact = witness
                    if score < best:
                        best = score
                        (WORK / "wide.ir").write_text(ir)
                        print("witness", case, score, "exact 8 tiers", exact, flush=True)
                if not closed:
                    print("open", case, bound, None if witness is None else witness[0], flush=True)
            if completed % (batch*16) == 0:
                print("progress", completed, "of", len(menu), "min bound", smallest,
                      "best", best, flush=True)
    print("done", completed, "min bound", smallest, "best", best,
          "histogram", sorted(counts.items()), flush=True)


if __name__ == "__main__":
    main()
