"""Four-cell supply matching with a bound on independent mixed injections."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

ATTEMPTS = Path(__file__).resolve().parents[2]


def archive():
    frontier = next(ATTEMPTS.glob("attempt_0219_*/work/frontier.json"))
    rows = next(ATTEMPTS.glob("attempt_0237_*/work/rows448.txt")).read_bytes()
    assert sha256(rows).hexdigest() == json.loads(frontier.read_text())["caps"][0]["rows_sha256"]
    census = [tuple(map(int, line.split())) for line in rows.splitlines()]
    disclosed = next(ATTEMPTS.glob("attempt_0237_*/work/frontier448.txt"))
    selected = set()
    for line in disclosed.read_text().splitlines():
        key, row = line.split("|")
        index, distinct, *_ = map(int, key.split())
        assert census[index] == tuple(map(int, row.split()))
        selected.add((index, distinct))
    return census, selected


def direction_range(row):
    c, pure, n1, _, m4, _, _, products, _, _, r9, _, _, cancel = row
    lower = max(120+c+(c+3)//4, 121 if products < 40 else 120)
    if products <= 38 or 4*products < 152+3*c+(c+3)//4:
        lower = max(lower, (488+5*c)//4)
    upper = min(min((pure+s+32+2*cancel)//2, s+n1+cancel)
                for s in (4+m4, r9+c-22))
    return range(lower-2*products, upper+1)


def matching(edges):
    owner = {}

    def augment(left, seen):
        for right in edges[left]:
            if right in seen:
                continue
            seen.add(right)
            if right not in owner or augment(owner[right], seen):
                owner[right] = left
                return True
        return False

    for left in range(len(edges)):
        augment(left, set())
    assigned = set(owner.values())
    left_cut = set(range(len(edges))) - assigned
    right_cut = set()
    pending = list(left_cut)
    while pending:
        for right in edges[pending.pop()]:
            if right in right_cut:
                continue
            right_cut.add(right)
            left = owner[right]
            if left not in left_cut:
                left_cut.add(left)
                pending.append(left)
    deficit = len(edges) - len(owner)
    assert deficit == len(left_cut) - len(right_cut)
    assert right_cut == {r for l in left_cut for r in edges[l]}
    return deficit


def test(row, distinct, limited):
    _, pure, _, _, slow, _, _, products, _, _, _, _, _, cancel = row
    feasible = []
    deficits = []
    for clean in range(33):
        mass = 4*distinct + 8*products
        if 480+5*clean > mass:
            continue
        if (products <= 38 or 4*products < 152+3*clean+(clean+3)//4) and 485+5*clean > mass:
            continue
        for mixed in range(pure+1):
            reserve = (33-clean+mixed)//2
            if distinct+reserve > 4+slow+pure+cancel:
                continue
            cancellation_supply = min(cancel, (1 << mixed)-1) if limited else (cancel if mixed else 0)
            total = 4+slow+pure+cancellation_supply
            edges = [range(total)] * distinct + [range(4+slow, 4+slow+pure)] * reserve
            deficit = matching(edges)
            assert deficit == max(0, reserve-pure, distinct+reserve-total)
            deficits.append(deficit)
            if not deficit:
                feasible.append((clean, mixed, total-distinct))
    return feasible, min(deficits, default=None)


def scan(census, selected):
    counts = Counter()
    cases = []
    for index, row in enumerate(census):
        for distinct in direction_range(row):
            base, _ = test(row, distinct, False)
            limited, deficit = test(row, distinct, True)
            tag = "disclosed" if (index, distinct) in selected else "other"
            counts[tag, "assignments"] += 1
            counts[tag, "base rejects"] += not base
            counts[tag, "limited rejects"] += not limited
            counts["component", "survivors"] += any(
                6*(32-reserve)-2*clean <= 2*row[7] for clean, _, reserve in limited
            )
            cases.append(dict(index=index, distinct=distinct, row=row, baseline=bool(base),
                              limited=bool(limited), deficit=deficit, disclosed=tag == "disclosed"))
    return counts, cases


def main():
    census, selected = archive()
    other = next(ATTEMPTS.glob("attempt_0417_*/work/rows448.txt"))
    second = [tuple(map(int, line.split())) for line in other.read_text().splitlines()]
    for label, rows, subset in (("502", census, selected), ("622", second, set())):
        counts, cases = scan(rows, subset)
        Path(__file__).with_name(f"hall-{label}.json").write_text(json.dumps(cases, indent=2)+"\n")
        for key, count in sorted(counts.items()):
            print(label, *key, count)
        print(label, "new guaranteed deficits", dict(sorted(Counter(
            c["deficit"] for c in cases if c["baseline"] and not c["limited"]).items())))
        print(label, "disclosed survivors", [c["index"] for c in cases
                                             if c["disclosed"] and c["limited"]])


if __name__ == "__main__":
    main()
