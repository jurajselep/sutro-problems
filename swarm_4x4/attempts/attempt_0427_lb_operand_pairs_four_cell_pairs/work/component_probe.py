"""Replay four-cell supply and cancellation-component Hall cuts at cap 448."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

from event_hall import match

ATTEMPTS = Path(__file__).resolve().parents[2]


def classify(row, distinct):
    _, n0, _, _, m4, _, _, p, _, _, _, _, _, d = row
    h = distinct + 2*p
    clean = max((c for c in range(33) if 480 + 5*c <= 4*h and
                 ((p > 38 and 4*p >= 152+3*c+(c+3)//4) or 485+5*c <= 4*h)),
                default=-1)
    if clean < 0:
        return "frequency", 0
    pure_reserve = (33-clean)//2
    raw_slack = 2*(4 + m4 + n0 + d - distinct) - (32-clean)
    capacity = 4 + m4 + n0 + (0 if raw_slack == 0 else d)
    edges = [set(range(capacity)) for _ in range(distinct)]
    edges.extend(set(range(4+m4, capacity)) for _ in range(pure_reserve))
    size, _, _ = match(edges)
    if size < len(edges):
        return "arrival", len(edges) - size
    # All mixed-source components are connected to the same auxiliary vertex.
    # A joining mixed-source instruction consumes its existing reserve token.
    k = capacity - distinct
    component_demand = max(0, 6*(32-k) - 2*clean)
    slot_edges = [set(range(2*p))] * component_demand
    size, _, _ = match(slot_edges)
    return "component", component_demand - size


def read_rows():
    archived = next(ATTEMPTS.glob("attempt_0237_*/work/rows448.txt"))
    census = next(ATTEMPTS.glob("attempt_0219_*/work/frontier.json"))
    cap = json.loads(census.read_text())["caps"][0]
    data = archived.read_bytes()
    assert sha256(data).hexdigest() == cap["rows_sha256"]
    return [tuple(map(int, line.split())) for line in data.splitlines()]


def directions(row):
    c, n0, n1, _, m4, _, _, p, _, _, r9, _, _, d = row
    floor = max(120+c+(c+3)//4, 121 if p < 40 else 120)
    if 4*p < 152+3*c+(c+3)//4 or p <= 38:
        floor = max(floor, (488+5*c)//4)
    upper = min(min((n0+s+32+2*d)//2, s+n1+d) for s in (4+m4, r9+c-22))
    return range(floor-2*p, upper+1)


def main():
    raw = read_rows()
    subset = next(ATTEMPTS.glob("attempt_0237_*/work/frontier448.txt"))
    cases = [(int(head.split()[0]), int(head.split()[1]), tuple(map(int, row.split())))
             for head, row in (line.split("|") for line in subset.read_text().splitlines())]
    assert len(cases) == 21 and all(raw[i] == row and distinct in directions(row)
                                   for i, distinct, row in cases)
    print("Archived 21:")
    for i, distinct, row in cases:
        print(i, distinct, row[-1], *classify(row, distinct))
    for label, rows in (("502", raw), ("622", [
            tuple(map(int, line.split())) for line in
            next(ATTEMPTS.glob("attempt_0417_*/work/rows448.txt")).read_text().splitlines()])):
        counts = Counter()
        survivors = []
        for index, row in enumerate(rows):
            for distinct in directions(row):
                kind, deficit = classify(row, distinct)
                counts[kind if deficit else "survive"] += 1
                if not deficit:
                    survivors.append((index, distinct, row))
        print(label, len(rows), dict(counts), "surviving rows", len({i for i, _, _ in survivors}))
        Path(__file__).with_name(f"survive-{label}.json").write_text(
            json.dumps(survivors, indent=2) + "\n")


if __name__ == "__main__":
    main()
