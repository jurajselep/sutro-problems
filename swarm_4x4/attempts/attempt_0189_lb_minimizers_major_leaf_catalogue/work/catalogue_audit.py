"""Enumerate all small major sets independently of the kernel's nibble tables."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path


def field_mul(a, b):
    product = 0
    for i in range(4):
        if b & (1 << i):
            product ^= a << i
    while product >= 16:
        product ^= 0b10011 << (product.bit_length() - 5)
    return product


def dot(a, b):
    return (a & b).bit_count() % 2


def main():
    chars = range(1, 16)
    inv = {a: next(b for b in chars if field_mul(a, b) == 1) for a in chars}
    failures = {t: [frozenset(f for f in chars if dot(f,t) and not dot(inv[f],ell))
                    for ell in range(16)] for t in chars}
    classes = Counter()
    full = []
    for n in range(5):
        for major in combinations(chars, n):
            major_set = frozenset(major)
            tags = [t for t, choices in failures.items() if any(q <= major_set for q in choices)]
            annihilators = [f for f in chars if all(not dot(f,t) for t in tags)]
            classes[n,len(tags),len(annihilators)] += 1
            if annihilators:
                assert all(2*sum(dot(f,t) for f in annihilators) <= 1 + len(annihilators) for t in range(16))
            else:
                cut = [f for f in chars if sum(dot(f,t) for t in tags)==2]
                leaf = max(sum(dot(f,t) for f in cut) for t in tags)
                pair = max(sum(dot(f,t) | dot(f,u) for f in cut) for t in range(16) for u in range(16))
                assert (n,len(tags),len(cut),leaf,pair) == (4,5,10,4,9)
                full.append(dict(major=major,tags=tags,cut=cut))
    assert sum(classes.values()) == 1941 and len(full) == 15
    result = dict(major_sets=1941,full_span=len(full),
                  histogram=[dict(major=n,tags=t,annihilators=a,sets=count)
                             for (n,t,a),count in sorted(classes.items())],full=full)
    path=Path(__file__).with_suffix('.json')
    path.write_text(json.dumps(result,indent=2)+'\n')
    print(f"{result['major_sets']} major sets and {len(full)} full-span sets")


if __name__ == '__main__':
    main()
