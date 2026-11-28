"""Compare exterior and symmetric product spans on saved tier-pair pools."""
from collections import defaultdict
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
OLD = next(ROOT.parent.glob("attempt_0273_*/work"))
sys.path.insert(0, str(OLD))
from exterior_probe import ANCHORS, COORDS, PRIOR, insert, outputs, physical_control, stage_events, tier, wedge

SHIFT = len(COORDS)  # number of off-diagonal coordinates on 34 formal inputs


def polynomial(a, b):
    return wedge(a, b) ^ ((a & b) << SHIFT)


def quotient(basis, targets):
    basis = basis.copy()
    return sum(insert(basis, target) for target in targets)


def build_cuts(events, signatures):
    pools = defaultdict(set)
    counts = defaultdict(int)
    for options, signature in zip(events, signatures, strict=True):
        pools[signature].update(options)
        counts[signature] += 1
    cuts = []
    classes = sorted(pools)
    groups = []
    for signature in classes:
        exterior, symmetric = {}, {}
        for a, b in sorted(pools[signature]):
            insert(exterior, wedge(a, b))
            insert(symmetric, polynomial(a, b))
        groups.append((exterior, symmetric))
    for mask in range(1 << len(classes)):
        exterior, symmetric = {}, {}
        outside = []
        for i, signature in enumerate(classes):
            if mask >> i & 1:
                for span, group in zip((exterior, symmetric), groups[i], strict=True):
                    for vector in group.values():
                        insert(span, vector)
            else:
                outside.append(signature)
        cuts.append((tuple(outside), sum(counts[s] for s in outside), exterior, symmetric))
    return cuts


def coupling_codimension(exterior, symmetric):
    square_projection = {}
    for vector in symmetric.values():
        insert(square_projection, vector >> SHIFT)
    return len(exterior) + len(square_projection) - len(symmetric)


def measure(cuts, targets):
    return [
        dict(omitted=missing, omitted_events=count, exterior_rank=len(ext), symmetric_rank=len(sym),
             coupling_codimension=coupling_codimension(ext, sym),
             exterior_deficit=quotient(ext, targets) - count,
             symmetric_deficit=quotient(sym, targets) - count)
        for missing, count, ext, sym in cuts
    ]


def controls():
    # x(x+y) gives xy under polarization but also forces x².
    target = wedge(1, 2)
    checks = measure(build_cuts([((1, 3),)], [(0, 0)]), [target])
    assert [checks[-1][k] for k in ('exterior_deficit', 'symmetric_deficit')] == [0, 1]
    checks = measure(build_cuts([((1, 3),), ((1, 1),)], [(0, 0)] * 2), [target])
    assert checks[-1]['symmetric_deficit'] == 0


def main():
    controls()
    labels = json.loads((PRIOR / "relabel.json").read_text())
    result = {}
    control = physical_control(ROOT / "candidate/best_4x4.ir")
    result["665 control"] = measure(build_cuts(control, [(0, 0)] * len(control)), outputs(range(32)))
    assert result["665 control"][-1]['symmetric_deficit'] == 0
    rank_labels = json.loads((OLD / "quotient_relabels.json").read_text())
    for path in sorted(ANCHORS.glob("anchor-*.json")):
        data = json.loads(path.read_text())
        sigs = [tuple(sorted((tier(a), tier(b)))) for _, a, b in data["products"]]
        name = f"{path.stem} retimed"
        cuts = build_cuts(stage_events(data, "retimed"), sigs)
        result[name] = measure(cuts, outputs(range(32)))
        if name in labels:
            result[name + " relabeled"] = measure(cuts, outputs(labels[name]["labels"]))
        result[name + " quotient-search labels"] = measure(cuts, outputs(rank_labels[path.stem]["labels"]))
    cover = json.loads((PRIOR / "cover.json").read_text())
    for name, entry in cover.items():
        status, blocks, *_ = entry
        if status != "feasible" or not name.endswith(" retimed"):
            continue
        data = json.loads((ANCHORS / f"{name.split()[0]}.json").read_text())
        sigs = [tuple(sorted((tier(a), tier(b)))) for _, a, b in data["products"]]
        relabel = [left[i] for i in range(4) for left, _ in blocks]
        relabel += [j for _, right in blocks for j in right]
        if sorted(relabel) == list(range(32)):
            result[name + " cover"] = measure(build_cuts(stage_events(data, "retimed"), sigs), outputs(relabel))
    for name, rows in result.items():
        old = max(row['exterior_deficit'] for row in rows)
        new = max(row['symmetric_deficit'] for row in rows)
        changed = [row for row in rows if row['symmetric_deficit'] > row['exterior_deficit']]
        print(name, 'max deficits', old, new, 'strengthened cuts', len(changed), '/', len(rows),
              'max coupling', max(row['coupling_codimension'] for row in rows), file=sys.stderr)
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
