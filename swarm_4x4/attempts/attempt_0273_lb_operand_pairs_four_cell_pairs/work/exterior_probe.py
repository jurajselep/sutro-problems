"""Joint GF(2) quotient test over the complete quadratic coefficient space."""
from collections import defaultdict
from itertools import combinations
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
PRIOR = next(ROOT.parent.glob("attempt_0237_*/work"))
ANCHORS = next(ROOT.parent.glob("attempt_0227_*/work"))
sys.dont_write_bytecode = True
sys.path.insert(0, str(PRIOR))
from slice_hall import physical_control, stage_events

COORDS = {pair: k for k, pair in enumerate(combinations(range(34), 2))}


def support(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def wedge(a, b):
    value = 0
    for i in support(a):
        for j in support(b):
            if i != j:
                value ^= 1 << COORDS[min(i, j), max(i, j)]
    return value


def insert(pivots, vector):
    while vector:
        i = vector.bit_length() - 1
        if i not in pivots:
            pivots[i] = vector
            return True
        vector ^= pivots[i]
    return False


def outputs(labels):
    return [sum(wedge(1 << labels[4*i+k], 1 << labels[16+4*k+j])
                for k in range(4))
            for i in range(4) for j in range(4)]


def analyse(events, target, signatures):
    groups = defaultdict(list)
    for event, signature in zip(events, signatures, strict=True):
        groups[signature].append(event)
    entries = []
    for key, group in sorted(groups.items()):
        basis = {}
        for options in set(group):
            for a, b in options:
                insert(basis, wedge(a, b))
        entries.append((key, len(group), tuple(basis.values())))
    # Include all events first, then unions of all but at least one class.
    full_mask = (1 << len(entries)) - 1
    cuts = []
    for mask in range(full_mask, -1, -1):
        basis = {}
        outside = 0
        omitted = []
        for k, (key, count, vectors) in enumerate(entries):
            if mask >> k & 1:
                for vector in vectors:
                    insert(basis, vector)
            else:
                outside += count
                omitted.append(key)
        span = len(basis)
        missing = [i for i, vector in enumerate(target) if insert(basis, vector)]
        cuts.append(dict(span=span, quotient=len(missing), outside=outside, omitted=omitted,
                         independent_outputs=missing, deficit=len(missing)-outside))
    return dict(full=cuts[0], strongest=max(cuts, key=lambda c: c["deficit"]), cuts=len(cuts))


def tier(a):
    return int(a > 4) + int(a > 9)


def main():
    standard = list(range(32))
    control = physical_control(ROOT / "candidate/best_4x4.ir")
    results = {"665 control": analyse(control, outputs(standard), [(0, 0)]*len(control))}
    assert results["665 control"]["full"]["quotient"] == 0
    labels = json.loads((PRIOR / "relabel.json").read_text())
    cover = json.loads((PRIOR / "cover.json").read_text())["anchor-176 retimed"][1]
    hall_labels = [block_a[i] for i in range(4) for block_a, _ in cover]
    hall_labels += [j for _, block_b in cover for j in block_b]
    for path in sorted(ANCHORS.glob("anchor-*.json")):
        data = json.loads(path.read_text())
        sigs = [tuple(sorted((tier(a), tier(b)))) for _, a, b in data["products"]]
        for mode in ("fixed", "same-tier", "retimed"):
            name = f"{path.stem} {mode}"
            events = stage_events(data, mode)
            assert all((u | v).bit_length() <= 34 for opts in events for u, v in opts)
            results[name] = analyse(events, outputs(standard), sigs)
            if name in labels:
                results[name + " relabeled"] = analyse(events, outputs(labels[name]["labels"]), sigs)
            if name == "anchor-176 retimed":
                results[name + " Hall"] = analyse(events, outputs(hall_labels), sigs)
    print(json.dumps(results, indent=2))
    for name, result in results.items():
        print(name, result["full"]["span"], result["full"]["quotient"],
              result["strongest"], file=sys.stderr)


if __name__ == "__main__":
    main()
