"""Determine whether the rank-8 common-choice failure is already scalar."""
import json
import sys

sys.dont_write_bytecode = True

from pencil_probe import (
    ANCHORS, ROOT, all_labelings, projected_pencil, reduce_form, span, stage_events,
    support, tier, wedge,
)
from target_search import solve


def main():
    name = sys.argv[1] if len(sys.argv) > 1 else "anchor-168 retimed"
    budget = int(sys.argv[2]) if len(sys.argv) > 2 else 32
    target_rank = int(sys.argv[3]) if len(sys.argv) > 3 else 8
    rows = json.loads((ROOT / "work/pencil_search.json").read_text())[name]
    cut = next(row for row in rows if row["budget"] == budget)
    failed = next(test for test in cut["nonzero"] if test["checked"] > 1 and test["choice"] is None
                  and test["target_rank"] == target_rank)
    path = ANCHORS / f"{name.split()[0]}.json"
    data = json.loads(path.read_text())
    labels = all_labelings(path)[name]
    products = data["products"]
    events = stage_events(data, "retimed")
    omitted = set(map(tuple, cut["omitted"]))
    kill = span(failed["kill"])
    domains = []
    for event, (_, a, b) in zip(events, products, strict=True):
        if tuple(sorted((tier(a), tier(b)))) in omitted:
            options = {wedge(reduce_form(x, kill), reduce_form(y, kill)) for x, y in event}
            domains.append(tuple(sorted(options - {0} or {0})))
    target = span(projected_pencil(labels, kill))
    assert len(target) == failed["target_rank"]
    verified, nodes, complete = solve(domains, target, 300, span, reduce_form, support)
    assert verified is None and complete and nodes == failed["checked"]
    characters = {0}
    for _, row in target:
        characters |= {x ^ row for x in characters}
    results = {}
    for character in sorted(characters - {0}):
        witness, nodes, complete = solve(
            domains, span([character]), 300, span, reduce_form, support
        )
        results[character] = dict(witness=witness, nodes=nodes, complete=complete)
    output = "scalar_audit" if len(sys.argv) == 1 else f"scalar_audit_{name.split()[0]}_{budget}_{target_rank}"
    (ROOT / "work" / f"{output}.json").write_text(json.dumps(results, indent=2) + "\n")
    print("pencil rank", len(target), "scalar targets", len(results),
          "represented", sum(x["witness"] is not None for x in results.values()),
          "excluded", sum(x["witness"] is None and x["complete"] for x in results.values()),
          "unresolved", sum(not x["complete"] for x in results.values()))


if __name__ == "__main__":
    main()
