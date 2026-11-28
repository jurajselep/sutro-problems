"""Replay the weighted four-major cut and retain shared-partition witnesses."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

WORK = Path(__file__).resolve().parent
ARCHIVE = next(WORK.parents[1].glob("attempt_0167*/work/replay.json"))
INVERSE = json.loads(ARCHIVE.read_text())["inverse"]
CHARACTERS = range(1, 16)
CODES = range(16)


def mask(points):
    return sum(1 << point for point in points)


def odd(x):
    return x.bit_count() % 2


SEEN = [mask(f for f in CHARACTERS if odd(f & t)) for t in CODES]
SUCCESS = [mask(f for f in CHARACTERS if odd(INVERSE[f] & k)) for k in CODES]
assert len(set(SUCCESS)) == 16


def check_tag(cut, tag):
    visible = cut & SEEN[tag]
    options = {visible & ~success for success in SUCCESS}
    exact_pairs = {failure for failure in options if failure.bit_count() == 2}
    pivot = visible & -visible
    right = 0
    for pair in exact_pairs:
        if pair & pivot:
            right |= pair ^ pivot
    left = visible ^ right
    assert not (left & right) and (left | right) == visible
    assert left.bit_count() == right.bit_count() == 3
    assert exact_pairs == {
        (1 << f) | (1 << g)
        for f in CHARACTERS for g in CHARACTERS
        if left >> f & 1 and right >> g & 1
    }
    assert all(failure & left and failure & right for failure in options)
    return left, right


def check_subsets(cut, excess, pools):
    subset = cut
    cases = 0
    while True:
        for tag, _, fail in excess:
            left, right = pools[tag]
            required = (left & subset == left) + (right & subset == right)
            assert required <= (fail & subset).bit_count()
            cases += 1
        if subset == 0:
            return cases
        subset = (subset - 1) & cut


def shared_split_witnesses(cut, excess):
    pair_witnesses = {
        fail: (tag, functional)
        for tag, functional, fail in excess
        if fail.bit_count() == 2
    }
    points = [f for f in CHARACTERS if cut >> f & 1]
    assert set(pair_witnesses) == {mask(pair) for pair in combinations(points, 2)}
    triangle = [
        dict(characters=pair, tag=pair_witnesses[mask(pair)][0],
             functional=pair_witnesses[mask(pair)][1])
        for pair in combinations(points[:3], 2)
    ]
    losses = []
    for size in range(1, len(points)):
        for selected in combinations(points, size):
            if points[0] not in selected:
                continue
            left = mask(selected)
            right = cut ^ left
            tag, functional, fail = next(
                row for row in excess if not (row[2] & left and row[2] & right)
            )
            losses.append(dict(left=left, right=right, tag=tag,
                               functional=functional, failures=fail))
    return triangle, losses


def main():
    by_cut = {}
    profiles = Counter()
    cases = 0
    subset_cases = 0
    for majors in combinations(CHARACTERS, 4):
        major = mask(majors)
        eligible = [
            t for t in CHARACTERS
            if any(SEEN[t] & ~(major | success) == 0 for success in SUCCESS)
        ]
        cut = mask(f for f in CHARACTERS if not (major >> f & 1)
                   and sum(SEEN[t] >> f & 1 for t in eligible) == 2)
        visibility = [(cut & seen).bit_count() for seen in SEEN]
        cap = max(visibility[t] for t in [0, *eligible])
        excess = []
        for tag in CODES:
            for functional, success in enumerate(SUCCESS):
                cases += 1
                if visibility[tag] > cap:
                    assert cap == 4 and visibility[tag] == 6
                    excess.append((tag, functional, cut & SEEN[tag] & ~success))
        if not excess:
            profiles["no excess"] += 1
            continue
        profiles["excess"] += 1
        if cut not in by_cut:
            pools = {tag: check_tag(cut, tag) for tag in {row[0] for row in excess}}
            subset_cases += check_subsets(cut, excess, pools)
            triangle, losses = shared_split_witnesses(cut, excess)
            pair_cap = max((cut & (a | b)).bit_count() for a in SEEN for b in SEEN)
            by_cut[cut] = dict(cut=cut, cap=cap, pair_cap=pair_cap, major_sets=[],
                               triangle=triangle, losses=losses)
        by_cut[cut]["major_sets"].append(dict(majors=majors, eligible=eligible))

    assert cases == 349440
    assert profiles == {"no excess": 1350, "excess": 15}
    entries = list(by_cut.values())
    assert len(entries) == 3
    for entry in entries:
        assert len(entry["losses"]) == 511 and len(entry["major_sets"]) == 5
        print("cut", entry["cut"], "degree-two cap", entry["pair_cap"],
              "refuted splits", len(entry["losses"]), "triangle", entry["triangle"])
    assert subset_cases == 491520
    print(cases, dict(profiles), "subset cases", subset_cases)
    (WORK / "counterexamples.json").write_text(json.dumps(entries, indent=2) + "\n")


if __name__ == "__main__":
    main()
