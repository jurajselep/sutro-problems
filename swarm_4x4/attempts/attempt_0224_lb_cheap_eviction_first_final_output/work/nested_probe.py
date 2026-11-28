"""Intersect the 448 frontier with an exact-band rank-loss occupancy model."""
import argparse
import hashlib
import json
import subprocess
import sys
from collections import Counter
from pathlib import Path

from ortools.sat.python import cp_model

root = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(root))
from scripts.operand_groups import strict_groups

work = Path(__file__).resolve().parent
source = (work / "rows448.txt").read_bytes()
rows = [tuple(map(int, line.split())) for line in source.splitlines()]
receipt = next((root / "attempts").glob("attempt_0219*/work/frontier.json"))
frontier = json.loads(receipt.read_text())["caps"][0]
groups = {(g["frequent"], g["products"], g["distinct_min"], g["distinct_max"])
          for g in frontier["groups"] if g["surviving_directions"]}
assert hashlib.sha256(source).hexdigest() == frontier["rows_sha256"]


def check(row, surcharge, pivot_band=None, low_permanent=None, high_prefix_read=False):
    _, _, _, n4, m4, q4, t0, _, _, e4, r9, r16, r25, _ = row
    tight = r25 == 10
    surcharge = surcharge and tight
    model = cp_model.CpModel()
    capacities = (4, 5, 7, 9, r25)
    permanent, operands, exits, prefix, pivot = ([] for _ in range(5))
    for band, cap in enumerate(capacities):
        p = model.new_int_var(0, cap, f"permanent_{band}")
        a = model.new_int_var(0, cap, f"operands_{band}")
        e = model.new_int_var(0, cap, f"exits_{band}")
        b = model.new_int_var(0, t0, f"prefix_{band}")
        d = model.new_bool_var(f"pivot_{band}")
        model.add(p + a <= cap)
        model.add(p <= e)
        model.add(d <= a)
        if tight and band < 4:
            model.add(p + a == cap)
        permanent.append(p)
        operands.append(a)
        exits.append(e)
        prefix.append(b)
        pivot.append(d)
    model.add(sum(exits) == 16)
    model.add(sum(exits[1:]) == e4)
    model.add(sum(permanent) + sum(operands) >= 35)
    model.add(sum(operands) >= 32)  # Linear residency at the same rank-loss cut.
    model.add(sum(pivot) == int(tight))
    model.add(pivot[4] == 0)
    if pivot_band is not None:
        model.add(pivot[pivot_band] == 1)
    if high_prefix_read:
        model.add(sum(prefix[3:]) >= 1)
    if low_permanent is not None:
        model.add(permanent[0] == low_permanent[0])
        model.add(permanent[1] == low_permanent[1])

    tails = (t0 + 16, n4 + m4 + q4 + e4, r9, r16, r25, 0)
    for band, total in enumerate(tails[:-1]):
        model.add(prefix[band] + operands[band] + exits[band] +
                  (pivot[band] if surcharge else 0) <= total - tails[band + 1])
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    status = solver.solve(model)
    assert status in (cp_model.OPTIMAL, cp_model.INFEASIBLE, cp_model.FEASIBLE)
    if status != cp_model.INFEASIBLE:
        return [[solver.value(x) for x in band]
                for band in zip(permanent, operands, exits, prefix, pivot)]
    return None


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--classifier", type=Path, help="independently replay native character screening")
    parser.add_argument("--raw", action="store_true", help="also test all unscreened rows")
    args = parser.parse_args()
    if args.classifier:
        for group in frontier["groups"]:
            feasible = []
            for directions in range(group["distinct_min"], group["distinct_max"] + 1):
                checked = json.loads(subprocess.check_output([
                    str(args.classifier), str(group["products"]), str(directions), str(group["frequent"])
                ]))
                if checked["survivors"]:
                    feasible.append(directions)
            assert feasible == group["surviving_directions"], group
        print("replayed native character-screen groups", len(frontier["groups"]))
    selected = []
    for row in rows:
        group, = strict_groups([row], frequent_surplus=True, small_product_visibility=True)
        key = tuple(group[k] for k in ("frequent", "products", "distinct_min", "distinct_max"))
        if key in groups:
            selected.append(row)
    assert len(rows) == frontier["initial_rows"] == 502
    assert len(selected) == frontier["surviving_rows"] == 21
    (work / "selected448.txt").write_text("".join(" ".join(map(str, row)) + "\n" for row in selected))
    for scope, population in [("raw", rows), ("character-screened", selected)] if args.raw else [
        ("character-screened", selected)
    ]:
        print(scope, "R16/R25", dict(Counter((r[11], r[12]) for r in population)))
        for surcharge in (False, True):
            count = sum(check(row, surcharge) is not None for row in population)
            print(scope, "version surcharge", surcharge, "survivors", count, "/", len(population))
    for surcharge in (False, True):
        count = sum(check(row, surcharge, pivot_band=3, high_prefix_read=True) is not None
                    for row in selected)
        print("pivot in 17..25 and prefix read above 16", surcharge, count, "/", len(selected))
        by_pivot = [0] * 5
        feasible_pairs = Counter()
        for idx, row in enumerate(selected):
            pivots = [band for band in range(5) if check(row, surcharge, pivot_band=band)]
            pairs = [(p4, p5) for p4 in range(4) for p5 in range(4 - p4)
                     if check(row, surcharge, low_permanent=(p4, p5))]
            for band in pivots:
                by_pivot[band] += 1
            feasible_pairs.update(pairs)
            print(surcharge, idx + 1, row, pivots, pairs, check(row, surcharge))
        print("version surcharge", surcharge, "pivot feasibility", by_pivot,
              "permanent output pairs", dict(sorted(feasible_pairs.items())))


if __name__ == "__main__":
    main()
