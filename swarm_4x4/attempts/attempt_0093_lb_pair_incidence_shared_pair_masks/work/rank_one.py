"""Exact GF(4) specialization of the trace's ordered nonzero live wedges."""
from itertools import product
from pathlib import Path


def mul(a, b):
    return (a if b & 1 else 0) ^ (((a << 1) ^ (7 if a & 2 else 0)) if b & 2 else 0)


def rank(rows):
    pivots = {}
    for row in rows:
        row = list(row)
        for i in range(len(row)):
            x = row[i]
            if x == 0:
                continue
            if i in pivots:
                row = [a ^ mul(x, b) for a, b in zip(row, pivots[i])]
            else:
                pivots[i] = [mul(mul(x, x), a) for a in row]
                break
    return len(pivots)


def wedge(a, b):
    rows = []
    for i in range(32):
        rows.append((b if a >> i & 1 else 0) ^ (a if b >> i & 1 else 0))
    return sum(row << (32*i) for i, row in enumerate(rows))


def exact_products(path):
    lines = path.read_text().splitlines()
    state = {a: (1 << i, 0, 0) for i, a in enumerate(map(int, lines[0].split(",")))}
    steps = []
    for line in lines[1:-1]:
        op, args = line.split()
        dst, *srcs = map(int, args.split(","))
        src = [state[a] for a in srcs]
        if op == "mul":
            assert not (src[0][1] or src[1][1])
            result = (0, wedge(src[0][0], src[1][0]), 1 << len(steps))
        elif op == "copy":
            result = src[0]
        else:
            assert op in ("add", "sub")
            result = tuple(a ^ b for a, b in zip(*src))
        if not result[1]:
            result = (result[0], 0, 0)
        state[dst] = result
        steps.append((op, dst, srcs, src, result))
    outputs = list(map(int, lines[-1].split(",")))
    live = set(outputs)
    records = []
    for i, (op, dst, srcs, src, result) in reversed(list(enumerate(steps))):
        if dst not in live:
            continue
        live.remove(dst)
        if not result[1]:
            continue
        if op == "mul":
            tag = sum(((state[a][2] >> i) & 1) << t for t, a in enumerate(outputs))
            records.append((src[0][0], src[1][0], tag))
        else:
            live.update(a for a, value in zip(srcs, src) if value[1])
    return list(reversed(records))


def xor_selected(tag, coefficients):
    value = 0
    while tag:
        bit = tag & -tag
        value ^= coefficients[bit.bit_length()-1]
        tag ^= bit
    return value


def target(c, a, b):
    if a >= 16:
        a, b = b, a
    if a < 16 <= b and a % 4 == (b-16)//4:
        return c[(a//4)*4+(b-16)%4]
    return 0


def specialized(records, coefficients):
    planes = [0, 0]
    for w, tag in records:
        weight = xor_selected(tag, coefficients)
        for bit in range(2):
            if weight >> bit & 1:
                planes[bit] ^= w
    return [[((planes[0] >> (32*i+j)) & 1) | (((planes[1] >> (32*i+j)) & 1) << 1)
             for j in range(32)] for i in range(32)]


def main():
    records = exact_products(Path(__file__).resolve().parents[1] / "candidate/best_4x4.ir")
    directions = {a for u, v, _ in records for a in (u, v)}
    tagged = [(wedge(u, v), tag) for u, v, tag in records]
    # Normalize the first nonzero entry of the left factor to one.
    lefts = [v for v in product(range(4), repeat=4) if next((x for x in v if x), 0) == 1]
    rights = [v for v in product(range(4), repeat=4) if any(v)]
    count = extension_only = 0
    for u, v in product(lefts, rights):
        c = tuple(mul(a, b) for a in u for b in v)
        trace = specialized(tagged, c)
        assert trace == [[target(c, i, j) for j in range(32)] for i in range(32)]
        assert rank(trace) == 8
        extension_only += any(a > 1 for a in c)
        count += 1
    assert count == 85 * 255 and extension_only == count - 225
    print(f"P={len(records)} D={len(directions)} rank=8 for {count} rank-one matrices ({extension_only} outside GF(2))")


if __name__ == "__main__":
    main()
