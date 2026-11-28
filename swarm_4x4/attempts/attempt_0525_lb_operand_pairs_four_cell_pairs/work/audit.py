"""Independent low-pivot replay using pair differences within each coset."""
from collections import defaultdict
from itertools import combinations
import json
import sys

from event_prune import ANCHORS, ROOT, all_labelings, domain, outputs, physical_control, prune, stage_events
from isotropic_probe import tier
from tier_support import test


def low_reduce(v, rows):
    for p, row in sorted(rows.items()):
        if v & p:
            v ^= row
    return v


def low_basis(vectors):
    rows = {}
    for v in vectors:
        v = low_reduce(v, rows)
        if v:
            rows[v & -v] = v
    return rows


def independent(kept, omitted, targets, slack):
    base = low_basis(kept)
    required = [low_reduce(v, base) for v in targets]
    target_basis = low_basis(required)
    buckets = defaultdict(list)
    for v in omitted:
        r = low_reduce(v, base)
        buckets[low_reduce(r, target_basis)].append(r)
    inside = set(buckets.pop(0, []))

    def contains(vectors):
        rows = low_basis(vectors)
        return all(not low_reduce(v, rows) for v in required)

    r = len(target_basis)
    if contains(inside):
        return r, r, len(buckets)
    reps = {key: values[0] for key, values in buckets.items()}
    normalized = {key: {reps[key] ^ v for v in values[1:]} for key, values in buckets.items()}
    for values in normalized.values():
        if contains(inside | values):
            return r, r + 1, len(buckets)
    if slack == 2:
        for x, y in combinations(sorted(buckets), 2):
            z = x ^ y
            if z in buckets and z < y:
                continue
            extra = normalized[x] | normalized[y]
            if z in buckets:
                extra |= normalized[z] | {reps[x] ^ reps[y] ^ reps[z]}
            if len(inside) + len(extra) >= r and contains(inside | extra):
                return r, r + 2, len(buckets)
    return r, r + slack + 1, len(buckets)


def exhaustive_controls(slack):
    for mask in range(1 << 8):
        vectors = [v for v in range(8) if (mask >> v) & 1]
        for target in range(8):
            expected = 4
            for n in range(4):
                if any(not low_reduce(target, low_basis(xs)) for xs in combinations(vectors, n)):
                    expected = n
                    break
            r, k, _ = test([], vectors, [target], slack)
            assert k == min(expected, r + slack + 1)
            assert independent([], vectors, [target], slack)[:2] == (r, k)
    # Rank one and quota one. Two options jointly span the target, but
    # either option on its own has the wrong quadratic coefficients.
    assert prune([[(1, 2), (1, 4)]], [outputs_for_pair()], 2)[0] == "local-membership"


def outputs_for_pair():
    from event_prune import wedge
    return wedge(1, 2) ^ wedge(1, 4)


def incumbent(slack):
    ir = ROOT / "candidate/best_4x4.ir"
    pools = defaultdict(set)
    counts = defaultdict(int)
    all_events = iter(physical_control(ir))
    for line in ir.read_text().splitlines()[1:-1]:
        op, operands = line.split()
        if op == "mul":
            _, a, b = map(int, operands.split(","))
            key = tuple(sorted((tier(a), tier(b))))
            pools[key].update(domain(tuple(next(all_events))))
            counts[key] += 1
    total = 0
    for size in range(1, len(pools) + 1):
        for omit in combinations(pools, size):
            kept = set().union(*(pool for key, pool in pools.items() if key not in omit))
            missing = set().union(*(pools[key] for key in omit))
            target = outputs(list(range(32)))
            a, b, c = test(kept, missing, target, slack)
            assert (a, b, c) == independent(kept, missing, target, slack)
            assert b <= sum(counts[key] for key in omit)
            total += 1
    return total


def main():
    slack = 2 if "--two" in sys.argv else 1
    exhaustive_controls(slack)
    suffix = "_two" if slack == 2 else ""
    rows = json.loads((ROOT / f"work/tier_support{suffix}.json").read_text())
    for path in sorted(ANCHORS.glob("anchor-*.json")):
        data = json.loads(path.read_text())
        pools = defaultdict(set)
        for event, (_, a, b) in zip(stage_events(data, "retimed"), data["products"], strict=True):
            pools[tuple(sorted((tier(a), tier(b))))].update(domain(tuple(event)))
        for name, labels in all_labelings(path).items():
            for row in (r for r in rows if r["name"] == name):
                omit = set(map(tuple, row["omit"]))
                kept = set().union(*(pool for key, pool in pools.items() if key not in omit))
                missing = set().union(*(pools[key] for key in omit))
                assert independent(kept, missing, outputs(labels), slack) == (
                    row["rank"], row["lower"], row["fibers"])
    print("Verified", len(rows), "archive cuts,", incumbent(slack), "incumbent cuts, and 2048 exhaustive controls")


if __name__ == "__main__":
    main()
