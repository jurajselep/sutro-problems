"""Label-aware tests and source-edit budget for the product-tag spectrum."""
import json
from collections import Counter
from itertools import permutations

from tag_spectrum import HERE, backward_demands, backward_tags, rank, weights


def forward_write_impacts(events, exits):
    # Each extra formal symbol records which outputs depend on one write.
    values = {}
    for i, (op, dst, sources, *_) in enumerate(events):
        value = 1 << i
        if op != 'mul':
            for a in sources:
                value ^= values.get(a, 0)
        values[dst] = value
    return [sum(((values[a] >> i) & 1) << j for j, a in enumerate(exits))
            for i in range(len(events))]


def main():
    source, = HERE.parent.parent.glob('attempt_0323_*/work/traces448.json')
    records = json.loads(source.read_text())['paths']
    perms = [sum(1 << (4 * i + j) for i, j in enumerate(p))
             for p in permutations(range(4))]
    assert len(perms) == 24 and all(rank(mask) == 4 for mask in perms)

    for j in range(16):
        bit = 1 << j
        avoiding = [p for p in perms if not p & bit]
        containing = [p for p in perms if p & bit]
        assert len(containing) == 6 and len(avoiding) == 18
        assert all(any(p & (1 << k) for p in avoiding) for k in range(16) if k != j)

    # When P=40, replace eight occurrences of the heavy singleton by
    # the four row stripes and the four column stripes.
    witness = [1 << j for j in range(16)] * 2
    witness += [15 << (4 * i) for i in range(4)] + [0x1111 << j for j in range(4)]
    assert all(w >= 4 * rank(mask) for mask, w in enumerate(weights(witness)))

    counts = Counter()
    for rec in records:
        events, exits = rec['events'], rec['exits']
        tags = backward_tags(events, exits)
        counts[len(tags)] += 1
        mult = Counter(tags)
        small = [tag for tag, multiplicity in mult.items() if multiplicity == 2]
        assert len(mult) == 16 and len(small) == 15
        assert all(tag.bit_count() == 1 for tag in mult)
        assert list(sorted(mult.values())) == [2] * 15 + [len(tags) - 30]
        w = backward_demands(events, exits)
        assert w == forward_write_impacts(events, exits)
        assert all(d.bit_count() <= 1 for (op, *_), d in zip(events, w) if op != 'mul')
    assert sum(counts.values()) == 21

    # A permutation avoiding the heavy singleton starts at weight 8.
    # With exactly eight changes each avoiding permutation must see all
    # eight changes as gains. Hence every old edited tag is the heavy
    # singleton. Any permutation containing it then cannot gain weight.
    # It starts at P-24 < 16 whenever P < 40.
    print('At least nine arbitrary tag replacements:',
          sum(v for p, v in counts.items() if p < 40), '/ 21')
    print('Exactly eight suffice for the rank-spectrum test:', counts[40], '/ 21')
    print('At least fifteen nonmultiplication source edits needed: 21 / 21')
    print('Counts by multiplication total:', dict(sorted(counts.items())))
    (HERE / 'stripe_tags.json').write_text(json.dumps(witness) + '\n')


if __name__ == '__main__':
    main()
