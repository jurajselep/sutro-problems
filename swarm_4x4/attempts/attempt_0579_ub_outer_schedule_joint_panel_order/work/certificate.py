"""Replay LP capacity prices as integer lower bounds for unrestricted tiers."""
import argparse
from collections import Counter
from pathlib import Path
import sys


from rectangle import ATTEMPTS, ea, variants

# Reuse the prior lane's checked price extraction and integer replay. It
# relaxes the capacity constraint at tier 8 and charges tier 8 for all higher
# addresses, so its result bounds the unrestricted optimization.
sys.path.insert(0, str(next(ATTEMPTS.glob("attempt_0429*/work"))))
from audit import integer_floor


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("anchors", nargs="+", type=Path)
    parser.add_argument("--broad", action="store_true")
    parser.add_argument("--all-k", action="store_true")
    args = parser.parse_args()
    seen = set()
    for anchor in args.anchors:
        program, _ = ea.parse_ir_to_ssa(anchor.read_text())
        print("control", anchor, integer_floor(program), flush=True)
        counts = Counter()
        for key, changed in variants(program, range(4) if args.all_k else [3], args.broad):
            fingerprint = (tuple(changed.ops), changed.outputs)
            if fingerprint in seen:
                continue
            seen.add(fingerprint)
            floor = integer_floor(changed)
            counts[floor] += 1
            print("bound", floor, key, flush=True)
        if counts:
            print("summary", sum(counts.values()), min(counts), max(counts),
                  "bounds <= 664", sum(n for bound, n in counts.items() if bound <= 664),
                  flush=True)


if __name__ == "__main__":
    main()
