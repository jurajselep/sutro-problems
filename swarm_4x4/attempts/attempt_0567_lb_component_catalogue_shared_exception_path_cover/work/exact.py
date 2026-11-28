"""Construct and replay integral separating hyperplanes for every rejected orbit."""
from fractions import Fraction
from math import lcm
import json

import numpy as np
from scipy.optimize import linprog
from cover import DUAL, VIS, WORK, permutations


def image(mask, permutation):
    return sum(1 << permutation[s] for s in range(1, 16) if mask >> s & 1)


def columns(high, near):
    low = set(range(1, 16)) - set(high) - set(near)
    low_mask = sum(1 << s for s in low)
    leaf = set()
    inner = set()
    for i, a in enumerate(VIS):
        possible = {a & h & low_mask for h in DUAL}
        if i and a & low_mask in possible:
            leaf.add(a)
        for b in VIS[i:]:
            both = a | b
            wanted = both & low_mask
            if any((wanted ^ (b & h & low_mask)) in possible for h in DUAL):
                inner.add(both)
    result = [(1, is_leaf, *(int(bool(mask & (1 << s))) for s in range(1, 16)))
              for is_leaf, masks in [(1, leaf), (0, inner)] for mask in sorted(masks)]
    for s in high:
        slack = [0] * 17
        slack[1+s] = -1
        result.append(tuple(slack))
    return result


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def certificate(cols, rhs):
    # A physical cover is a nonnegative combination of the columns equal to rhs.
    ans = linprog(np.zeros(17), A_ub=-np.array(cols), b_ub=np.zeros(len(cols)),
                  A_eq=[rhs], b_eq=[-1], bounds=(None, None), method="highs")
    assert ans.success
    rationals = [Fraction(x).limit_denominator(100000) for x in ans.x]
    scale = lcm(*(f.denominator for f in rationals))
    w = [int(f * scale) for f in rationals]
    assert dot(w, rhs) < 0 and all(dot(w, c) >= 0 for c in cols)
    return w


def main():
    for perm in permutations():
        assert {image(mask, perm) for mask in VIS} == set(VIS)
        assert {image(mask, perm) for mask in DUAL} == set(DUAL)
    output = []
    for case in json.loads((WORK / "lp.json").read_text()):
        p, d = (case["summary"][name] for name in ("p", "d"))
        rows = []
        for row in case["trials"]:
            if row["feasible"]:
                continue
            high, near = row["high"], row["near"]
            cols = columns(high, near)
            rhs = [d, 2*(d-p), *(34 if s in high else 33 if s in near else 32 for s in range(1, 16))]
            w = certificate(cols, rhs)
            rows.append({"high":high, "near":near, "orbit":row["orbit"], "weights":w})
        output.append(dict(p=p, d=d, rows=rows))
        print(p, d, len(rows), "integer separators", flush=True)
        (WORK / "separators.json").write_text(json.dumps(output))


if __name__ == "__main__":
    main()
