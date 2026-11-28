"""Close otherwise undecided rank ceilings by constructing quotient generators."""
from itertools import combinations
import json

from compare import all_labelings, quotient_rows
from isotropic_probe import ANCHORS, DIM, ROOT, insert, reduce_form, stage_events, tier, wedge


def kernel_images(columns, target):
    """Images of all combinations whose residue modulo the target is zero."""
    elimination = {}
    for i, original in enumerate(columns):
        residue = reduce_form(original, target)
        selectors = 1 << i
        while residue:
            pivot = residue.bit_length() - 1
            if pivot not in elimination:
                elimination[pivot] = residue, original, selectors
                break
            row, value, mask = elimination[pivot]
            residue ^= row
            original ^= value
            selectors ^= mask
        else:
            if original:
                yield original, selectors


def search(basis, target):
    coordinate_residue = [
        [reduce_form(wedge(1 << i, 1 << j), basis) for j in range(DIM)]
        for i in range(DIM)
    ]
    generators = {}
    witnesses = []
    for support in [(i,) for i in range(DIM)] + list(combinations(range(DIM), 2)):
        a = sum(1 << i for i in support)
        columns = coordinate_residue[support[0]]
        if len(support) == 2:
            columns = [x ^ y for x, y in zip(columns, coordinate_residue[support[1]])]
        for image, b in kernel_images(columns, target):
            assert image == reduce_form(wedge(a, b), basis)
            assert not reduce_form(image, target)
            if insert(generators, image):
                witnesses.append((a, b))
            if len(generators) == len(target):
                return witnesses
    return None


def main():
    cases = json.loads((ROOT / "work/quotient_only_cases.json").read_text())
    open_ids = [
        int(line.split()[0]) for line in (ROOT / "work/quotient_only.log").read_text().splitlines()
        if line.split()[1] != "proved"
    ]
    data = {}
    for path in ANCHORS.glob("anchor-*.json"):
        anchor = json.loads(path.read_text())
        events = stage_events(anchor, "retimed")
        signatures = [tuple(sorted((tier(a), tier(b)))) for _, a, b in anchor["products"]]
        data[path.stem] = (all_labelings(path), list(zip(signatures, events, strict=True)))
    result = {}
    for i in open_ids:
        case = cases[i]
        labels, events = data[case["anchor"]]
        omitted = set(map(tuple, case["omitted"]))
        kept = set().union(*(options for signature, options in events if signature not in omitted))
        for name, index in case["consumers"]:
            basis, target = quotient_rows(kept, labels[name])
            witnesses = search(basis, target)
            result[f"{name} | cut {index}"] = witnesses
            print(name, index, "resolved" if witnesses else "open", flush=True)
    (ROOT / "work/wedge_representatives.json").write_text(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
