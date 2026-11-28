"""Probe the R16+R25 hypothesis on verified fixed straight-line programs.

The normal immutable evaluator is the authority for a program claim. Here a
one-hot interval allocation estimates the smallest possible chosen cut cost on
each witness's fixed SSA order. Only integer optima are printed as exact.
"""
from pathlib import Path
import hashlib
import sys

root = Path(__file__).resolve().parents[4]
swarm = root / "swarm_4x4"
sys.path.insert(0, str(next((swarm / "attempts").glob("attempt_0009_*")) / "work"))
import exact_alloc as alloc


def main():
    read = set()
    traces = set()
    tests = sorted((swarm / "attempts").glob("attempt_*/candidate/best_4x4.ir"))
    for f in tests:
        aid = int(f.parts[-3].split("_")[1])
        if aid > 79:
            continue
        ir = f.read_text()
        key = hashlib.sha256(ir.encode()).digest()
        if key in read:
            continue
        read.add(key)
        obj, actual = alloc.parse_ir_to_ssa(ir)
        shape = (tuple((item.code, item.srcs) for item in obj.ops), obj.outputs)
        if shape in traces:
            continue
        traces.add(shape)
        score = alloc.verify_and_score_ir(ir)
        n, _, _, reads, _, peak = alloc.extract_liveness_and_cliques(obj)
        metric = sum(r * ((actual[i] > 16) + (actual[i] > 25)) for i, r in enumerate(reads))
        # Spacing of 1 per tier yields reads + R16+R25. Extra unrestricted
        # tiers have a strictly worse objective than the third tier.
        alloc.TIER_CAPS_8 = (16, 9, n, n, n, n, n, n)
        _, estimate, exact = alloc.solve_tier_exact(obj, need_assignment=False, max_tier=8, time_limit=1)
        print(f"attempt={aid} witness_cost={score} actual={metric} optimized={estimate-sum(reads)} "
              f"exact={exact} peak={peak}", flush=True)
    print(f"unique_witnesses={len(read)} unique_schedules={len(traces)}")


if __name__ == "__main__":
    main()
