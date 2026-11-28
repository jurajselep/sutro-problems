"""Produce a tag multiset satisfying the entire scalar spectrum but failing a joint cut."""
import json
import random

from koszul import HERE, STRIPE, active, bound, combinations_of_three, rank, slices


def activation(mask, tag):
    return (mask & tag).bit_count() % 2


def scalar_floors():
    return [4 * rank(slices(mask)) for mask in range(1 << 16)]


def verify(tags, floors):
    return min(sum(activation(mask, tag) for tag in tags) - floor
               for mask, floor in enumerate(floors))


def main():
    floors = scalar_floors()
    stripe = json.loads(STRIPE.read_text())
    assert verify(stripe, floors) == 0
    triple = (18, 260, 576)
    characters = set(combinations_of_three(*triple))
    buckets = [[] for _ in range(8)]
    for tag in range(1, 1 << 16):
        key = sum(activation(mask, tag) << i for i, mask in enumerate(triple))
        buckets[key].append(tag)

    rng = random.Random(463)
    # The 14 visible tags attain every scalar constraint on the pencil.
    # Greedily insert invisible tags to close all remaining scalar deficits.
    visible = [tag for bucket in buckets[1:] for tag in rng.sample(bucket, 2)]
    deficits = {mask: floor - sum(activation(mask, tag) for tag in visible)
                for mask, floor in enumerate(floors) if mask not in characters}
    deficits = {m: d for m, d in deficits.items() if d > 0}
    tags = visible[:]
    while deficits:
        candidates = rng.sample(buckets[0], 32)
        best = max(candidates, key=lambda tag: sum(d * activation(m, tag)
                                                   for m, d in deficits.items()))
        tags.append(best)
        deficits = {m: d - activation(m, best) for m, d in deficits.items()
                    if d > activation(m, best)}
    initial_count = len(tags)
    slack = [sum(activation(mask, tag) for tag in tags) - floor
             for mask, floor in enumerate(floors)]
    for tag in reversed(tags[len(visible):]):
        if any(d == 0 and activation(mask, tag) for mask, d in enumerate(slack)):
            continue
        tags.remove(tag)
        slack = [d - activation(mask, tag) for mask, d in enumerate(slack)]
    assert verify(tags, floors) == 0
    assert active(tags, triple) == 14 < bound(triple)[0]
    result = dict(tags=tags, count=len(tags), initial_count=initial_count,
                  active=14, required=16, triple=triple)
    (HERE / "separating_tags.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
