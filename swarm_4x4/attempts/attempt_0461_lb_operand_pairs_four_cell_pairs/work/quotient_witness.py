"""Verify dimension witnesses and measure the actual restricted character ranks."""
import json
import sys

from compare import all_labelings
from isotropic_probe import ANCHORS, ROOT, character_rows, rank_bound, residual_pairs, span, stage_events, tier


def main():
    cases = json.loads((ROOT / "work/quotient_only_cases.json").read_text())
    data = {}
    measurements = []
    rows = []
    for path in ANCHORS.glob("anchor-*.json"):
        anchor = json.loads(path.read_text())
        events = stage_events(anchor, "retimed")
        signatures = [tuple(sorted((tier(a), tier(b)))) for _, a, b in anchor["products"]]
        data[path.stem] = (all_labelings(path), list(zip(signatures, events, strict=True)))
    for line in (ROOT / "work/quotient_only_witness.log").read_text().splitlines():
        index, status, nodes, *forms = line.split()
        if status != "feasible-dimension":
            continue
        case = cases[int(index)]
        basis = span(map(int, forms))
        labels, events = data[case["anchor"]]
        omitted = set(map(tuple, case["omitted"]))
        kept = set().union(*(options for signature, options in events if signature not in omitted))
        assert not residual_pairs(kept, basis)
        for label, cut in case["consumers"]:
            required, character = rank_bound(labels[label], basis)
            rows.append(character_rows(labels[label], basis))
            measurements.append(dict(label=label, cut=cut, quotient=case["ceiling"],
                rank_bound=required, character=character, killing_forms=[v for _, v in basis]))
    if "--rows" in sys.argv:
        (ROOT / "work/quotient_witness_manifest.json").write_text(json.dumps(measurements, indent=2))
        for i, matrices in enumerate(rows):
            print(i)
            for matrix in matrices:
                print(*matrix)
    else:
        print(json.dumps(measurements, indent=2))


if __name__ == "__main__":
    main()
