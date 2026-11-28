"""Exact per-tier cutoff checks on native traces, with reusable rational duals."""
import argparse
from collections import Counter
import itertools
from pathlib import Path
import random
import sys
import time

from audit import records
from score import score_4x4

swarm = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(next((swarm / "attempts").glob("attempt_0328*")) / "work"))
from bridge import Prices, liveness, signature, emit_ir_from_ssa
from exact_alloc import parse_ir_to_ssa


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("archive", type=Path)
    parser.add_argument("root", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--limit", type=int)
    parser.add_argument("--seconds", type=float, default=120)
    parser.add_argument("--random", action="store_true")
    args = parser.parse_args()
    rng = random.Random(517)
    root, _ = parse_ir_to_ssa(args.root.read_text())
    root_prices = Prices(root)
    print("incumbent_lp", root_prices.lp, flush=True)
    started = time.monotonic()
    data = records(args.archive)
    if args.random:
        data = list(data)
        rng.shuffle(data)
    counts = Counter()
    seen = set()
    best = 665
    for ident, native, ir in itertools.islice(data, args.limit):
        assert score_4x4(ir) == native
        prog, _ = parse_ir_to_ssa(ir)
        sig = signature(prog)
        if sig in seen:
            counts["duplicate"] += 1
            continue
        seen.add(sig)
        tier_data = liveness(prog)
        if root_prices.bound(*tier_data) > 664:
            counts["reused_dual"] += 1
        else:
            mapping, cost, state = Prices(prog).solve_cutoff(664)
            counts[state] += 1
            if mapping is not None:
                child = emit_ir_from_ssa(prog, mapping)
                assert score_4x4(child) == cost
                if cost < best:
                    best = cost
                    args.output.write_text(child)
                    print("EXIT", ident, native, cost, flush=True)
        if len(seen) % 500 == 0:
            print(len(seen), dict(counts), round(time.monotonic() - started, 2), flush=True)
        if time.monotonic() - started >= args.seconds:
            break
    print("DONE", len(seen), dict(counts), "best", best, flush=True)


if __name__ == "__main__":
    main()
