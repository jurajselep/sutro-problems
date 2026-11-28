"""Locate the first finalized output set with a joint-only local obstruction."""
from collections import Counter
import json
import random
from itertools import combinations

from koszul import HERE, SOURCE, active, bound, combinations_of_three, rank
from separate import activation, scalar_floors

TRACES, = HERE.parent.parent.glob("attempt_0323_*/work/traces448.json")


def first_cuts(trace, tags, floors):
    writes = {dst: index for index, (_, dst, *_)
              in enumerate(trace["events"], start=1)}
    finishes = [writes[address] for address in trace["exits"]]
    product_times = [index for index, (op, *_) in enumerate(trace["events"], start=1)
                     if op == "mul"]
    assert len(product_times) == len(tags)
    rng = random.Random(463)
    units = [1 << i for i in range(16)]
    sparse = units + [x ^ y for x, y in combinations(units, 2)]
    triples = list(combinations(units, 3))
    triples += [(18, 260, 576), (51007, 24955, 13837)]
    triples += [tuple(rng.sample(sparse, 3)) for _ in range(12000)]
    cache = {}
    earliest = None
    earliest_local = None
    for triple in triples:
        if rank(triple) < 3:
            continue
        joint, scalar = bound(triple)
        if scalar >= joint:
            continue
        visible = active(tags, triple)
        if visible >= joint:
            continue
        support = triple[0] | triple[1] | triple[2]
        completed = max(step for i, step in enumerate(finishes) if (support >> i) & 1)
        count = sum(step <= completed for step in finishes)
        for tag, time in zip(tags, product_times):
            assert time <= completed or not active([tag], triple)
        info = dict(finalized=count, instruction=completed, triple=triple,
                    active=visible, required=joint, scalar_sum=scalar)
        if earliest is None or (count, completed) < (earliest["finalized"], earliest["instruction"]):
            earliest = info
        for mask in combinations_of_three(*triple):
            if mask not in cache:
                cache[mask] = sum(activation(mask, tag) for tag in tags)
            if cache[mask] < floors[mask]:
                break
        else:
            if earliest_local is None or (count, completed) < (
                    earliest_local["finalized"], earliest_local["instruction"]):
                earliest_local = info | {"weights": [cache[m] for m in combinations_of_three(*triple)]}
    return earliest, earliest_local


def main():
    paths = json.loads(TRACES.read_text())["paths"]
    tags = json.loads(SOURCE.read_text())["rows"]
    floors = scalar_floors()
    results = []
    for path, row in zip(paths, tags, strict=True):
        assert path["row"] == row["row"]
        early, local = first_cuts(path, row["tags"], floors)
        results.append(dict(row=path["row"], earlier=early, joint_only=local))
    (HERE / "finalization.json").write_text(json.dumps(results, indent=2) + "\n")
    print("Earliest improving cut with a violation:",
          dict(Counter(r["earlier"]["finalized"] if r["earlier"] else None for r in results)))
    print("Earliest violation passing all seven local scalar bounds:",
          dict(Counter(r["joint_only"]["finalized"] if r["joint_only"] else None for r in results)))


if __name__ == "__main__":
    main()
