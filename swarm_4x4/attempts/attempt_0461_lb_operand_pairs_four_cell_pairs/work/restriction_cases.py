"""Generate one dimension-ceiling query per saved pair pool and ceiling."""
from collections import defaultdict
import json

from isotropic_probe import ANCHORS, ROOT, stage_events, tier, triples


def main():
    results = json.loads((ROOT / "work/isotropic.json").read_text())
    queries = {}
    for path in sorted(ANCHORS.glob("anchor-*.json")):
        data = json.loads(path.read_text())
        events = stage_events(data, "retimed")
        pools = defaultdict(set)
        for options, (_, a, b) in zip(events, data["products"], strict=True):
            pools[tuple(sorted((tier(a), tier(b))))].update(options)
        for label, cuts in results.items():
            if not label.startswith(path.stem + " "):
                continue
            for row, cut in enumerate(cuts):
                omitted = tuple(map(tuple, cut["omitted"]))
                for mode, ceiling in (("both", max(cut["quotient"], cut["budget"])),
                                      ("budget", cut["budget"])):
                    queries.setdefault((path.stem, omitted, ceiling), []).append((label, row, mode))
        for i, ((anchor, omitted, ceiling), consumers) in enumerate(queries.items()):
            if anchor != path.stem:
                continue
            pairs = set().union(*(pool for s, pool in pools.items() if s not in omitted))
            dimension = max(32, max((x.bit_length() for pair in pairs for x in pair), default=0))
            planes = triples(pairs)
            print(i, dimension, ceiling, len(planes))
            for plane in planes:
                print(*plane)
    (ROOT / "work/restriction_cases.json").write_text(json.dumps([
        dict(anchor=anchor, omitted=omitted, ceiling=ceiling, consumers=consumers)
        for (anchor, omitted, ceiling), consumers in queries.items()
    ], indent=2))


if __name__ == "__main__":
    main()
