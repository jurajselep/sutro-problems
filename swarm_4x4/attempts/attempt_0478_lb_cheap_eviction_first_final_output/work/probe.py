"""Minimum-row projection with first use of original input versions."""
from collections import Counter
import json
from pathlib import Path
import runpy

here = Path(__file__).resolve().parent
source = runpy.run_path(str(next(here.parents[1].glob("attempt_0286*/work/probe.py"))))
rows, cp = source["rows"], source["cp_model"]
Solver = cp.CpSolver
caps = (4, 5, 7, 9, 10)


def solve(row, exits, pivot, low, mid, strengthen=True, virgin=None, original=None):
    captured = []
    class Capture:
        parameters = Solver().parameters
        def solve(self, model):
            captured.append(model)
            return cp.INFEASIBLE
    cp.CpSolver = Capture
    try:
        source["check"](row, True, pivot=pivot)
    finally:
        cp.CpSolver = Solver
    model, = captured
    fields = {v.name: model.get_int_var_from_proto_index(i)
              for i, v in enumerate(model.proto.variables)}
    def port(name, b):
        return fields[f"{name}_{b}"]
    model.add(port("exit", 4) == exits)
    model.add(port("final", 4) == exits)
    model.add(port("final", 0) == low)
    model.add(port("final", 1) == mid)
    model.add(port("pre", 4) == 0)
    model.add(port("pre", 3) + port("pivot", 3) <= 1)
    z = [model.new_int_var(0, cap, f"quadratic_residents_{b}") for b, cap in enumerate(caps)]
    x = [model.new_int_var(0, 2, f"pivot_sources_{b}") for b in range(5)]
    model.add(sum(x) == 2)
    model.add(sum(z) + sum(port("final", b) for b in range(5)) >= 3)
    if exits:
        model.add(sum(port("quad_pre", b) for b in range(5)) >= 6)
        model.add(sum(port("mul_pre", b) for b in range(5)) >= 8)
    if virgin is not None:
        for b, count in enumerate(virgin):
            if count is not None: model.add(port("untouched", b) == count)
    for b, cap in enumerate(caps):
        p, u, i, d, a = (port(k, b) for k in ("final", "untouched", "input", "pivot", "passive"))
        model.add(p + z[b] + x[b] <= cap)
        model.add(p + z[b] + u <= cap)
        model.add(d <= x[b])
        model.add(port("mul_pre", b) + x[b] <= port("mul", b))
        model.add(port("quad_pre", b) + z[b] + d <= port("quad", b))
        if strengthen:
            # A virgin original in the pivot destination would receive
            # exactly one mul read before its first overwrite.
            model.add(p + z[b] + u + d <= cap)
            model.add(i - u <= port("nonmul_pre", b) + port("mul_pre", b))
            virgin_passive = model.new_int_var(0, cap, f"virgin_passive_{b}")
            model.add(virgin_passive <= u)
            model.add(virgin_passive <= a)
            model.add(a - virgin_passive <= i - u)
            model.add(u - virgin_passive <= port("nonmul", b) - port("nonmul_pre", b))
            # The in-place port is never virgin; it cannot pay for any
            # of the four suffix reads of a virgin multiply-only input.
            model.add(4 * virgin_passive + d <= port("mul", b) - port("mul_pre", b))
        if strengthen >= 2:
            resident = model.new_int_var(0, cap, f"original_residents_{b}")
            pivot_original = model.new_bool_var(f"pivot_original_{b}")
            pivot_passive = model.new_bool_var(f"pivot_original_without_nonmul_pre_{b}")
            displaced_passive = model.new_int_var(0, cap, f"displaced_passive_{b}")
            touched_mul = model.new_int_var(0, cap, f"resident_first_mul_{b}")
            model.add(resident >= u)
            model.add(resident <= i)
            model.add(pivot_original <= d)
            model.add(pivot_original <= resident - u)
            model.add(pivot_passive <= pivot_original)
            if original is not None and b == pivot:
                model.add(pivot_original == original)
            model.add(p + z[b] + resident + d - pivot_original <= cap)
            model.add(displaced_passive <= i - resident)
            passive_touched = a - displaced_passive - virgin_passive
            model.add(passive_touched >= 0)
            model.add(passive_touched <= touched_mul)
            model.add(touched_mul <= resident - u - pivot_original + pivot_passive)
            model.add(touched_mul >= pivot_passive)
            model.add(port("nonmul_pre", b) >= i - resident - displaced_passive + resident - u - touched_mul)
            model.add(port("mul_pre", b) >= 4 * displaced_passive + touched_mul + 2 * pivot_passive)
    solver = Solver()
    solver.parameters.num_workers = 1
    status = solver.solve(model)
    if status == cp.INFEASIBLE:
        return None
    assert status == cp.OPTIMAL
    return {v.name: solver.value(model.get_int_var_from_proto_index(j))
            for j, v in enumerate(model.proto.variables)}


if __name__ == "__main__":
    results = []
    for exits in (0, 1):
        for row_id, row in enumerate(rows):
            for lo in range(4 - exits):
                for mid in range(4 - exits - lo):
                    for pivot in range(4):
                        base = solve(row, exits, pivot, lo, mid, False)
                        witness = solve(row, exits, pivot, lo, mid) if base else None
                        results.append(dict(exits=exits, row_id=row_id, row=row, permanent=[lo, mid],
                                            pivot=pivot, baseline=base is not None, witness=witness))
        in_branch = [r for r in results if r["exits"] == exits]
        print(f"high exits {exits}: profiles",
              sum(r["baseline"] for r in in_branch), "->", sum(bool(r["witness"]) for r in in_branch),
              "rows", len({r["row_id"] for r in in_branch if r["witness"]}), flush=True)
        print("surviving by pivot band", dict(Counter(r["pivot"] for r in in_branch if r["witness"])), flush=True)
    (here / "witnesses.json").write_text(json.dumps(results) + "\n")
