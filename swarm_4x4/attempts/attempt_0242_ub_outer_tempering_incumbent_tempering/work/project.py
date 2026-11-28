"""Measure the classical copy traces induced by the encoding."""
from collections import Counter
from itertools import chain

from encode import (
    HERE, emit_ir_from_ssa, extract_liveness_and_cliques, make_trace,
    solve_tier_exact, traces, verify_and_score_ir,
)
from extend import unrestricted_bound


def main():
    best = 665
    tried = Counter()
    seen = set()
    for spec in chain(traces("full"), traces("partial")):
        for keep in ((True, True), (True, False), (False, False)):
            trace = make_trace(*spec, project=keep)
            _, _, _, reads, cliques, _ = extract_liveness_and_cliques(trace)
            sig = (tuple(reads), tuple(sorted(map(tuple, cliques))))
            if sig in seen:
                continue
            seen.add(sig)
            bound = unrestricted_bound(trace)
            tried[bound] += 1
            if bound is not None and bound >= best:
                continue
            allocation, score, exact = solve_tier_exact(trace, max_tier=8, time_limit=2)
            print(spec, keep, "bound", bound, "score", score, exact, flush=True)
            if allocation:
                ir = emit_ir_from_ssa(trace, allocation)
                assert verify_and_score_ir(ir) == score
                if score < best:
                    best = score
                    (HERE / "best-projection.ir").write_text(ir)
    print("unique_liveness", len(seen), "min_bound", min(k for k in tried if k is not None),
          "open_at_664", tried[None], "best_with_control", best, flush=True)


if __name__ == "__main__":
    main()
