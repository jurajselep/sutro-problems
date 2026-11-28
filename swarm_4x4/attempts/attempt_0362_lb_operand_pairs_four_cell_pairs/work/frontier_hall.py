"""Reproduce the cap-448 join, then test the injection and component Hall cuts."""
from hashlib import sha256
import json
from pathlib import Path

ATTEMPTS = Path(__file__).resolve().parents[2]
CENSUS = next(ATTEMPTS.glob("attempt_0219_*/work/frontier.json"))
ROWS = next(ATTEMPTS.glob("attempt_0237_*/work/rows448.txt"))
FRONTIER = ROWS.with_name("frontier448.txt")


def join():
    data = ROWS.read_bytes()
    cap = json.loads(CENSUS.read_text())["caps"][0]
    assert sha256(data).hexdigest() == cap["rows_sha256"]
    groups = {(a["frequent"], a["products"], a["distinct_min"], a["distinct_max"]):
              a["surviving_directions"] for a in cap["groups"]}
    rows = []
    for index, line in enumerate(data.decode().splitlines()):
        vals = tuple(map(int, line.split()))
        c, n0, n1, n4, m4, q4, t0, p, q1, e4, r9, r16, r25, d = vals
        floor = max(120+c+(c+3)//4, 121 if p < 40 else 120)
        if 4*p < 152+3*c+(c+3)//4 or p <= 38:
            floor = max(floor, (488+5*c)//4)
        upper = min(min((n0+s+32+2*d)//2, s+n1+d) for s in (4+m4, r9+c-22))
        rows.extend((index, distinct, vals) for distinct in groups[c,p,floor-2*p,upper])
    reference = []
    for line in FRONTIER.read_text().splitlines():
        meta, data = line.split("|")
        index, distinct, *_ = map(int, meta.split())
        reference.append((index, distinct, tuple(map(int, data.split()))))
    assert rows == reference and len(rows) == cap["surviving_rows"]
    return rows


def maximum_matching(edges):
    owner = {}

    def assign(left, seen):
        for supply in edges[left]:
            if supply in seen:
                continue
            seen.add(supply)
            if supply not in owner or assign(owner[supply], seen):
                owner[supply] = left
                return True
        return False

    return sum(assign(left, set()) for left in edges)


def analyze(index, distinct, vals):
    _, n0, _, _, m4, _, _, p, _, _, _, _, _, d = vals
    H = distinct+2*p
    clean = max(k for k in range(33) if 480+5*k <= 4*H and
                (not (p <= 38 or 4*p < 152+3*k+(k+3)//4) or 485+5*k <= 4*H))
    raw_supply = 4+m4+n0
    reserve = (32-clean+1)//2
    slack = 2*(raw_supply+d-distinct)+clean-32
    # When the doubled slack is zero, even one mixed ADD/SUB is impossible.
    effective_d = 0 if slack == 0 else d
    supply = raw_supply+effective_d
    arrival_graph = {
        i: range(supply) if i < distinct else range(4+m4, supply)
        for i in range(distinct+reserve)
    }
    arrival_gap = len(arrival_graph)-maximum_matching(arrival_graph)
    if arrival_gap:
        return dict(row=index, clean_upper=clean, mixed_upper=slack,
                    stage="arrival", hall_deficit=arrival_gap)

    K = supply-distinct
    # A single cancellation with one possible mixed read at equality is an
    # alias of one touched original input. All actual pure supports still
    # lie in one ordinary component in this equality case.
    assert effective_d == 0 or (effective_d == 1 and slack == 1 and clean == 1)
    demand = 6*(32-K)-2*clean
    component_graph = {i: range(2*p) for i in range(demand)}
    gap = demand-maximum_matching(component_graph)
    assert gap == max(0,demand-2*p) and gap > 0
    return dict(row=index, clean_upper=clean, mixed_upper=slack,
                stage="operand occurrences", hall_deficit=gap)


if __name__ == "__main__":
    rows = [analyze(*row) for row in join()]
    for row in rows:
        print(json.dumps(row))
