"""Certify when a common restriction cannot improve the exterior quotient."""
from collections import Counter, defaultdict
from itertools import combinations
import json

from isotropic_probe import ANCHORS, OLD, PRIOR, ROOT, insert, outputs, reduce_form, stage_events, tier, wedge


def quotient_rows(pairs, labels):
    forms = {}
    for a, b in sorted(pairs):
        insert(forms, wedge(a, b))
    basis = sorted(forms.items(), reverse=True)
    target = {}
    for value in outputs(labels):
        insert(target, reduce_form(value, basis))
    return basis, sorted(target.items(), reverse=True)


def representatives(basis, target):
    """Find coordinate wedges whose images span the full target quotient."""
    pivots = {}
    reps = []
    for i, j in combinations(range(34), 2):
        residue = reduce_form(wedge(1 << i, 1 << j), basis)
        if residue and not reduce_form(residue, target) and insert(pivots, residue):
            reps.append((i, j))
        if len(reps) == len(target):
            return reps
    return None


def all_labelings(path):
    saved = json.loads((PRIOR / "relabel.json").read_text())
    cover = json.loads((PRIOR / "cover.json").read_text())
    searched = json.loads((OLD / "quotient_relabels.json").read_text())
    name = f"{path.stem} retimed"
    identity = list(range(32))
    labels = {name: identity, name + " quotient-search labels": searched[path.stem]["labels"]}
    if name in saved:
        labels[name + " relabeled"] = saved[name]["labels"]
    if name in cover and cover[name][0] == "feasible":
        blocks = cover[name][1]
        packed = [x for a, _ in blocks for x in a] + [x for _, b in blocks for x in b]
        if sorted(packed) == identity:
            labels[name + " cover"] = packed
    return labels


def main():
    results = json.loads((ROOT / "work/isotropic.json").read_text())
    queries = json.loads((ROOT / "work/restriction_cases.json").read_text())
    query_statuses = {}
    for line in (ROOT / "work/restriction_cliques.log").read_text().splitlines():
        index, status, _ = line.split()
        for name, row, mode in queries[int(index)]["consumers"]:
            query_statuses[name, row, mode] = status

    proofs = {}
    counts = Counter()
    for path in sorted(ANCHORS.glob("anchor-*.json")):
        data = json.loads(path.read_text())
        pools = defaultdict(set)
        for options, (_, a, b) in zip(stage_events(data, "retimed"), data["products"], strict=True):
            pools[tuple(sorted((tier(a), tier(b))))].update(options)
        for name, labels in all_labelings(path).items():
            proof_rows = []
            for row, result in enumerate(results[name]):
                omitted = tuple(map(tuple, result["omitted"]))
                pairs = set().union(*(pool for s, pool in pools.items() if s not in omitted))
                basis, target = quotient_rows(pairs, labels)
                assert len(target) == result["quotient"]
                reps = representatives(basis, target)
                status = query_statuses[name, row, "both"]
                if reps is not None:
                    counts["coordinate representatives"] += 1
                elif status == "proved":
                    counts["dimension ceiling only"] += 1
                else:
                    counts["unresolved"] += 1
                    print(name, result, status)
                proof_rows.append(dict(omitted=omitted, quotient=result["quotient"], budget=result["budget"],
                                       coordinate_representatives=reps, dimension_search=status))
            proofs[name] = proof_rows
    (ROOT / "work/restriction_comparison.json").write_text(json.dumps(proofs, indent=2))
    print(dict(counts))


if __name__ == "__main__":
    main()
