"""Necessary occupancy constraints at the rank-loss boundary."""
from pathlib import Path
from ortools.sat.python import cp_model


def solve(row, chronology=False, low_permanent=None):
    _, _, _, n4, m4, q4, t0, _, _, e4, r9, r16, r25, _ = row
    model = cp_model.CpModel()
    bands = []
    for index, cap in enumerate((4, 5, 7, 9, 35)):
        bands.append({name: model.new_int_var(0, t0 if name == "prefix" else cap, f"{name}_{index}")
                      for name in ("permanent", "operand", "quad", "pending", "reuse", "prefix", "initial", "untouched")})
    for band, cap in zip(bands, (4, 5, 7, 9, 35)):
        p, a, q, d, u, b, i, t = band.values()
        model.add(p + a <= cap)
        model.add(p + d <= cap)
        model.add(q <= a)
        model.add(u <= p)
        model.add(t <= i)
        model.add(t <= a - q)
        model.add(i - t <= b)
    def total(name, lo=0, hi=5):
        return sum(band[name] for band in bands[lo:hi])
    model.add(total("initial") == 32)
    model.add(total("permanent") + total("pending") == 16)
    model.add(total("permanent", 1) + total("pending", 1) == e4)
    model.add(total("operand") - total("quad") >= 32)
    assert (r16, r25) == (20, 10)
    model.add(total("permanent") + total("operand") == 35)
    model.add(total("permanent") <= 3)
    model.add(total("quad", 1) + total("reuse", 1) <= q4)
    thresholds = (t0 + 16, n4 + m4 + q4 + e4, r9, r16, r25, 0)
    model.add(total("prefix", 4) == 0)
    for lo in range(5):
        charge_names = ("prefix", "permanent", "operand", "pending", "reuse")
        charge = sum(total(name, lo) for name in charge_names)
        model.add(charge <= thresholds[lo])
        band_charge = sum(total(name, lo, lo + 1) for name in charge_names)
        model.add(band_charge <= thresholds[lo] - thresholds[lo + 1])

    if chronology:
        # At most one prefix source above 16 fits after reserving 19 suffix
        # ports. Thus at most 17 distinct original inputs have been read.
        model.add(total("initial") - total("untouched") <= 17)
        # Minimum input support of k completed entries for k = 0,...,3.
        support = model.new_int_var(0, 17, "finalized_output_support")
        permanent = model.new_int_var(0, 3, "finalized_outputs")
        model.add(permanent == total("permanent"))
        model.add_element(permanent, [0, 8, 12, 16], support)
        model.add(total("initial") - total("untouched") >= support)
        model.add(total("prefix") >= 6)  # Three prefix product pivots.
        model.add(total("untouched", 4) <= n4)  # One-shot original inputs.
    if low_permanent is not None:
        for band, permanent in zip(bands, low_permanent):
            model.add(band["permanent"] == permanent)
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    status = solver.solve(model)
    assert status in (cp_model.OPTIMAL, cp_model.INFEASIBLE)
    if status == cp_model.OPTIMAL:
        return [tuple(solver.value(band[name]) for name in ("permanent", "operand", "quad")) for band in bands]


if __name__ == "__main__":
    for filename in ("rows443.txt", "rounded443.txt"):
        rows = [tuple(map(int, line.split())) for line in Path(__file__).with_name(filename).read_text().splitlines()]
        for chronology in (False, True):
            survived = 0
            for idx, row in enumerate(rows, 1):
                witness = solve(row, chronology)
                survived += witness is not None
                print(filename, chronology, idx, witness)
            print(filename, chronology, survived, "/", len(rows))

        # The rank-loss width plus R25=10 fills both low bands exactly.
        projects = {}
        for idx, row in enumerate(rows, 1):
            projects[idx] = [(pa, pb) for pa in range(5) for pb in range(6)
                             if solve(row, True, low_permanent=(pa, pb)) is not None]
        for idx, pairs in projects.items():
            print(filename, "permanent projections", idx, pairs)
        print(filename, "rows admitting no cheap permanent", sum((0, 0) in pairs for pairs in projects.values()))
        print(filename, "distinct permanent projections", sorted(set().union(*map(set, projects.values()))))
