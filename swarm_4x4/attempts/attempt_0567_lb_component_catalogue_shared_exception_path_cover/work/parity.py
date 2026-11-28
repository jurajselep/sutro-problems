"""Test the remaining integer cases by exact elimination over the two-element field."""
import json
from cover import WORK, types


def separating_bit(cols, rhs):
    pivots = {}
    for v in cols:
        while v:
            i = v.bit_length()-1
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    remainder = rhs
    for i in sorted(pivots, reverse=True):
        if remainder >> i & 1:
            remainder ^= pivots[i]
    if not remainder:
        return None
    bit = remainder & -remainder
    for i, vector in sorted(pivots.items()):
        if (vector & bit).bit_count() % 2:
            bit |= 1 << i
    assert all((bit & c).bit_count() % 2 == 0 for c in cols)
    assert (bit & rhs).bit_count() % 2 == 1
    return bit


def equations(hs, ns, allowed=None):
    labels, nodes = types(tuple(sorted(hs+ns)))
    cols = []
    for i,j,mask in nodes:
        # Sum of occupied vertices over all selectors is at most
        # 8*16 + 12*30 = 488, exactly the support demanded by this profile.
        if j >= 0 and mask.bit_count() != 12:
            continue
        if allowed is not None and (i,j,mask) not in allowed:
            continue
        column = 1 | (int(j < 0) << 1) | (mask << 1)
        column ^= 1 << (17+i)
        if j >= 0:
            column ^= 1 << (17+j)
        cols.append(column)
    rhs = sum(1 << (s+1) for s in ns)
    return cols, rhs


if __name__ == "__main__":
    result = []
    for row in json.loads((WORK / "integer.json").read_text()):
        hs, ns = row["high"], row["near"]
        cols, rhs = equations(hs, ns)
        w = separating_bit(cols, rhs)
        result.append(dict(high=hs, near=ns, witness=hex(w) if w else None))
    print(len(result), sum(r["witness"] is not None for r in result), "binary separators")
    (WORK / "parity.json").write_text(json.dumps(result))
