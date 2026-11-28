"""One physical operand pair and one output tag per event across all blocks."""
from itertools import product
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
WORK = Path(__file__).resolve().parent
PRIOR = next(WORK.parents[1].glob("attempt_0572_*/work"))
sys.path.insert(0, str(PRIOR))
from pencil_probe import (
    ANCHORS, all_labelings, greedy, physical_control, projected_pencil,
    reduce_form, span, stage_events, support, tier, wedge,
)

from target_search import solve as branch_search

WIDTH = 561  # binomial(34, 2)


def pack(blocks):
    return sum(block << (WIDTH * i) for i, block in enumerate(blocks))


def encode(pair, kills):
    a, b = pair
    return pack(wedge(reduce_form(a, kill), reduce_form(b, kill)) for kill in kills)


def masks_for(columns):
    sums = {0: 0}
    for index, col in enumerate(columns):
        sums.update({x ^ col: mask | (1 << index) for x, mask in sums.items()})
    return sums


def recover_masks(columns, targets):
    pivots = {}

    def reduce_tagged(vector, mask):
        while vector and vector.bit_length() in pivots:
            row, tag = pivots[vector.bit_length()]
            vector ^= row
            mask ^= tag
        return vector, mask

    for index, col in enumerate(columns):
        row, tag = reduce_tagged(col, 1 << index)
        if row:
            pivots[row.bit_length()] = row, tag
    results = [reduce_tagged(row, 0) for row in targets]
    assert all(row == 0 for row, _ in results)
    return [mask for _, mask in results]


def blocks_from(retained, signatures):
    pools = {}
    for index, event in retained:
        pools.setdefault(signatures[index], set()).update(event)
    pairs = set().union(*pools.values())
    seeds = [(), (1 << 32, 1 << 33)]
    seeds.extend(tuple(1 << i for i in range(n)) for n in (4, 9))
    for pool in pools.values():
        seeds.extend(tuple(sorted({pair[i] for pair in pool})) for i in (0, 1))
    kills = sorted({greedy(pairs, seed, tie) for seed in seeds for tie in (False, True)})
    assert all(encode(pair, kills) == 0 for pair in pairs)
    return kills


def pooled_pass(columns, targets):
    pooled = span(columns)
    return all(not reduce_form(value, pooled) for value in targets)


def solve(domains, targets, limit=0):
    target = span(targets)
    if not pooled_pass((vector for domain in domains for vector in domain), targets):
        return "pooled exclusion", 0, None, None
    if limit:
        chosen, visits, complete = branch_search(
            [tuple(domain) for domain in domains], target, limit, span, reduce_form, support
        )
        if chosen is None:
            return ("coupled exclusion" if complete else "unresolved"), visits, None, None
        pairs = [domain[v] for domain, v in zip(domains, chosen, strict=True)]
        return "pass", visits, pairs, recover_masks(chosen, targets)
    count = 0
    for count, chosen in enumerate(product(*domains), 1):
        sums = masks_for(chosen)
        if all(row in sums for _, row in target):
            masks = [sums[row] for row in targets]
            return "pass", count, [domain[v] for domain, v in zip(domains, chosen)], masks
    return "coupled exclusion", count, None, None


def replay(pairs, masks, kills, pencils):
    for kill, pencil in zip(kills, pencils, strict=True):
        columns = [encode(pair, [kill]) for pair in pairs]
        for mask, expected in zip(masks, pencil, strict=True):
            actual = 0
            for i, col in enumerate(columns):
                if mask >> i & 1:
                    actual ^= col
            assert actual == expected


def control():
    events = physical_control(WORK.parent / "candidate/best_4x4.ir")
    pairs = [event[0] for event in events]
    target = projected_pencil(range(32), ())
    columns = [wedge(*pair) for pair in pairs]
    assert len(set(columns)) == 64 and all(value.bit_count() == 1 for value in columns)
    masks = [sum(1 << i for i, c in enumerate(columns) if c & row) for row in target]
    replay(pairs, masks, [()], [target])
    # Each block keeps exactly the two variables of one omitted product.
    for omitted in ([0, 1], [3, 29, 63]):
        kills = [span(1 << i for i in range(34) if not ((a | b) >> i & 1))
                 for a, b in (pairs[i] for i in omitted)]
        assert all(not encode(pair, kills) for i, pair in enumerate(pairs) if i not in omitted)
        pencils = [projected_pencil(range(32), kill) for kill in kills]
        small_masks = [sum(((m >> i) & 1) << j for j, i in enumerate(omitted)) for m in masks]
        selected = [pairs[i] for i in omitted]
        replay(selected, small_masks, kills, pencils)
        status, *_ = solve([{encode(pair, kills): pair} for pair in selected],
                           list(map(pack, zip(*pencils))))
        assert status == "pass"


def combine(name, events, cuts):
    # Every cut kills all retained pairs, so encode every event against all
    # blocks and retain a single column and mask bit for that physical event.
    kills = sorted({kill for group, _ in cuts for kill in group})
    pencils_by_kill = {kill: pencil for group, pencils in cuts
                       for kill, pencil in zip(group, pencils, strict=True)}
    pencils = [pencils_by_kill[kill] for kill in kills]
    domains = [{encode(pair, kills): pair for pair in event} for event in events]
    targets = list(map(pack, zip(*pencils)))
    status, checked, pairs, masks = solve(domains, targets, limit=300)
    if pairs is not None:
        assert all(pair in event for pair, event in zip(pairs, events, strict=True))
        replay(pairs, masks, kills, pencils)
    return dict(name=name, cuts=len(cuts), blocks=len(kills), rank=len(span(targets)),
                status=status, checked=checked, pairs=pairs, masks=masks)


def main():
    # Each block's target is attainable on its own, but the sole common
    # physical option has an incompatible coefficient in the second block.
    assert solve([{pack([1, 1]): (1, 2)}], [pack([1, 0])])[0] == "pooled exclusion"
    # The same pair works separately with different tags. The stacked pool
    # spans the target, but realizing it would use both options of one event.
    kills = [span([4]), span([2])]
    synthetic = {encode(pair, kills): pair for pair in [(1, 6), (1, 4)]}
    expected = encode((1, 2), kills)
    assert pooled_pass(synthetic, [expected])
    assert all(pooled_pass([encode((1, 6), [kill])],
                           [encode((1, 2), [kill])]) for kill in kills)
    assert solve([synthetic], [expected])[0] == "coupled exclusion"
    assert solve([synthetic], [expected], limit=10)[0] == "coupled exclusion"
    control()
    extended = "--extended" in sys.argv
    old = json.loads((PRIOR / ("pencil_search.json" if extended else "pencil.json")).read_text())
    rows = []
    combined = []
    for path in sorted(ANCHORS.glob("anchor-*.json")):
        data = json.loads(path.read_text())
        signatures = [tuple(sorted((tier(a), tier(b)))) for _, a, b in data["products"]]
        events = stage_events(data, "retimed")
        for name, labels in all_labelings(path).items():
            passing = []
            for row in old[name]:
                omitted = set(map(tuple, row["omitted"]))
                outside = [i for i, sig in enumerate(signatures) if sig in omitted]
                retained = [(i, e) for i, e in enumerate(events) if i not in outside]
                kills = blocks_from(retained, signatures)
                assert len(kills) == row["restrictions"]
                pencils = [projected_pencil(labels, kill) for kill in kills]
                targets = list(map(pack, zip(*pencils)))
                # Keep zero-target restrictions too. They constrain shared tags.
                domains = [{encode(pair, kills): pair for pair in events[i]} for i in outside]
                status, checked, pairs, masks = solve(
                    domains, targets, limit=300 if extended and len(outside) > 3 else 0
                )
                if pairs is not None:
                    assert all(pair in events[i] for i, pair in zip(outside, pairs, strict=True))
                    replay(pairs, masks, kills, pencils)
                    passing.append((kills, pencils))
                separate_pooled = all(
                    pooled_pass((value >> (WIDTH * j) & ((1 << WIDTH) - 1)
                                 for domain in domains for value in domain), pencil)
                    for j, pencil in enumerate(pencils)
                )
                result = dict(name=name, omitted=row["omitted"], events=outside,
                              restrictions=len(kills), rank=len(span(targets)),
                              separate_pooled=separate_pooled,
                              separate_max_rank=max(map(lambda p: len(span(p)), pencils)),
                              separate_pass=all(r["choice"] is not None for r in row["nonzero"]),
                              separate_exclusion=any(r["choice"] is None and r["checked"] >= 0
                                                     for r in row["nonzero"]),
                              options=list(map(len, domains)), status=status,
                              checked=checked, pairs=pairs, masks=masks)
                rows.append(result)
                print({k: v for k, v in result.items() if k not in ("pairs", "masks")}, flush=True)
            if extended and len(passing) > 1:
                result = combine(name, events, passing)
                combined.append(result)
                print("COMBINED", {k: v for k, v in result.items() if k not in ("pairs", "masks")},
                      flush=True)
    if extended:
        (WORK / "shared_tags_combined.json").write_text(json.dumps(combined, indent=2) + "\n")
    (WORK / ("shared_tags_extended.json" if extended else "shared_tags.json")).write_text(json.dumps(rows, indent=2) + "\n")


if __name__ == "__main__":
    main()
