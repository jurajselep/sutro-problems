"""Construct and independently replay paths through the four-cell relaxation."""
import json
from pathlib import Path

BASE = Path(__file__).parent
FREE, QUADRATIC, FINAL = range(3)
HIGH_FREE, HIGH_QUADRATIC = 5, 6


def witness(row):
    _, n0, n1, n4, m4, q4, t0, products, q1, e4, *_ = row
    path = []
    for source, count in [(1, n0 - n1), (3, n1 - n4), (HIGH_FREE, n4)]:
        path.extend(("copy", (source,), 0, FREE, False, False) for _ in range(count))

    remaining = m4
    for _ in range(products - 2):
        high = min(remaining, 2)
        remaining -= high
        srcs = [3, 4]
        srcs[:high] = [HIGH_FREE] * high
        path.append(("mul", tuple(srcs), 0, QUADRATIC, False, True))
    assert remaining == 0
    for dst in (1, 2):
        path.append(("mul", (3, 4), dst, QUADRATIC, False, True))

    # Spend remaining quadratic reads before locking any cheap destination.
    for source, count in [(1, t0 - n0 - 2 * products - q1),
                          (2, q1 - q4 - 16), (HIGH_QUADRATIC, q4)]:
        assert count >= 0
        path.extend(("copy", (source,), 0, QUADRATIC, False, False) for _ in range(count))
    finals = [0] * e4 + [3, 4, 1, 2][:16 - e4]
    for dst in finals:
        path.append(("copy", (2,), dst, QUADRATIC, True, False))
    return path


def replay(path):
    cells = [FREE] * 4
    n0 = n1 = n4 = m4 = q4 = reads = products = q1 = e4 = outputs = 0
    masks = [0]
    for kind, sources, dst, q, final, essential in path:
        read_types = [cells[s - 1] if s <= 4 else s - HIGH_FREE for s in sources]
        if kind == "copy":
            assert len(sources) == 1 and q == (read_types[0] != FREE)
        elif kind == "add":
            assert len(sources) == 2 and (not q or any(read_types))
        else:
            assert kind == "mul" and len(sources) == 2 and (not q or not any(read_types))
        if final:
            assert q and kind != "mul" and QUADRATIC in read_types
        if essential:
            assert q and kind == "mul"
        for source, typ in zip(sources, read_types):
            reads += 1
            if typ == FREE and kind != "mul":
                n0 += 1
                n1 += int(source > 1)
                n4 += int(source > 4)
            if typ == FREE and kind == "mul":
                m4 += int(source > 4)
            if typ != FREE:
                q1 += int(source > 1)
                q4 += int(source > 4)
        if dst:
            assert cells[dst - 1] != FINAL
            cells[dst - 1] = FINAL if final else q
        outputs += int(final)
        e4 += int(final and not dst)
        products += int(essential)
        masks.append(sum(1 << k for k, cell in enumerate(cells) if cell == FINAL))
    assert outputs == 16 and masks[-1].bit_count() == 16 - e4
    return (n0, n1, n4, m4, q4, reads, products, q1, e4), masks


def main():
    results = []
    for line in (BASE / "rows443.txt").read_text().splitlines():
        row = tuple(map(int, line.split()))
        path = witness(row)
        counters, masks = replay(path)
        assert counters == row[1:10], (counters, row[1:10])
        results.append({"row": row, "events": path, "masks": masks})
        print(len(results), "REACHABLE", len(path), [m for i, m in enumerate(masks) if i == 0 or m != masks[i-1]])
    (BASE / "resident_witnesses.json").write_text(json.dumps(results, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    main()
