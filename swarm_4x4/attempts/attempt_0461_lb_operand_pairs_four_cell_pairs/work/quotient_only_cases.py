"""Retest the comparison against the quotient without using the event budget."""
from collections import defaultdict
import json
from pathlib import Path
import sys

from isotropic_probe import ANCHORS, ROOT, stage_events, tier, triples


def main():
    results = json.loads((ROOT / "work/isotropic.json").read_text())
    comparison = json.loads((ROOT / "work/restriction_comparison.json").read_text())
    queries = {}
    for path in sorted(ANCHORS.glob("anchor-*.json")):
        data = json.loads(path.read_text())
        pools = defaultdict(set)
        for options, (_, a, b) in zip(stage_events(data, "retimed"), data["products"], strict=True):
            pools[tuple(sorted((tier(a), tier(b))))].update(options)
        for label, cuts in results.items():
            if not label.startswith(path.stem + " "):
                continue
            for row, cut in enumerate(cuts):
                cmp = comparison[label][row]
                if cmp["coordinate_representatives"] is not None:
                    continue
                if cut["quotient"] >= cut["budget"] and cmp["dimension_search"] == "proved":
                    continue
                omitted = tuple(map(tuple, cut["omitted"]))
                queries.setdefault((path.stem, omitted, cut["quotient"]), []).append((label, row))
        for i, ((anchor, omitted, ceiling), consumers) in enumerate(queries.items()):
            if anchor != path.stem:
                continue
            pairs = set().union(*(pool for s, pool in pools.items() if s not in omitted))
            dimension = max(32, max((x.bit_length() for pair in pairs for x in pair), default=0))
            planes = triples(pairs)
            print(i, dimension, ceiling, len(planes))
            for plane in planes:
                print(*plane)
    (ROOT / "work/quotient_only_cases.json").write_text(json.dumps([
        dict(anchor=anchor, omitted=omitted, ceiling=ceiling, consumers=consumers)
        for (anchor, omitted, ceiling), consumers in queries.items()
    ], indent=2))


if __name__ == "__main__":
    main()
