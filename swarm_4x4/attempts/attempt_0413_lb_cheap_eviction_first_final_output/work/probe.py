"""Replay frozen minimum rows with simultaneous typed residency at the pivot."""
from collections import Counter
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
base = next(HERE.parents[1].glob("attempt_0286*/work/probe.py"))
source = runpy.run_path(str(base))
rows, cp = source["rows"], source["cp_model"]

# Capture the prior model before solving, then add this attempt's constraints.
original_solver = cp.CpSolver

def solve(row, high_exit, typed, dst_band=None, prefix_quad_band=None,
          final_pair=None, residual_mid_quad=0):
    captured = []
    class Capture:
        parameters = original_solver().parameters
        def solve(self, model):
            captured.append(model)
            return cp.INFEASIBLE

    cp.CpSolver = Capture
    try:
        source["check"](row, True, pivot=dst_band)
    finally:
        cp.CpSolver = original_solver
    model, = captured
    fields = {v.name: model.get_int_var_from_proto_index(i)
              for i, v in enumerate(model.proto.variables)}
    def port(name, band):
        return fields[f"{name}_{band}"]
    model.add(port("exit", 4) == high_exit)
    # All high reads are of versions present at the cut. Above 16 the
    # rank-loss reserve allows at most one prefix port, and none above 25.
    model.add(port("pre", 4) == 0)
    model.add(port("pre", 3) + port("pivot", 3) <= 1)
    model.add(port("final", 4) == high_exit)
    if prefix_quad_band is not None:
        model.add(port("quad_pre", prefix_quad_band) >= 1)
    if final_pair is not None:
        for band, count in enumerate(final_pair):
            model.add(port("final", band) == count)
    if typed:
        z = [model.new_int_var(0, cap, f"quad_resident_{b}")
             for b, cap in enumerate((4, 5, 7, 9, 10))]
        x = [model.new_int_var(0, 2, f"pivot_sources_{b}") for b in range(5)]
        model.add(z[1] >= residual_mid_quad)
        model.add(sum(x) == 2)
        model.add(sum(z) + sum(port("final", b) for b in range(5)) >= 3)
        for b, cap in enumerate((4, 5, 7, 9, 10)):
            # Permanent outputs and nonzero Q versions cannot source the
            # pivot. A surviving original can source it, so use both bounds.
            model.add(port("final", b) + z[b] + x[b] <= cap)
            model.add(port("final", b) + z[b] + port("untouched", b) <= cap)
            model.add(port("pivot", b) <= x[b])
            model.add(port("mul_pre", b) + x[b] <= port("mul", b))
            model.add(port("quad_pre", b) + z[b] + port("pivot", b) <= port("quad", b))
        model.add(port("final", 4) + z[4] <= 3)
        if high_exit:
            # An output written before the pivot has at least four
            # contributing multiplication nodes and three binary joins.
            model.add(sum(port("quad_pre", b) for b in range(5)) >= 6)
            model.add(sum(port("mul_pre", b) for b in range(5)) >= 8)
    solver = original_solver()
    solver.parameters.num_workers = 1
    status = solver.solve(model)
    if status == cp.INFEASIBLE:
        return None
    assert status == cp.OPTIMAL
    return {v.name: solver.value(model.get_int_var_from_proto_index(i))
            for i, v in enumerate(model.proto.variables)}

results = []
for row in rows:
    cases = {}
    for exits in (0, 1):
        cases[str(exits)] = {
            "baseline": solve(row, exits, False),
            "typed_pivot_bands": {str(b): solve(row, exits, True, b)
                                  for b in range(4)}
        }
    results.append({"row": row, "cases": cases})
for exits in ("0", "1"):
    cases = [r["cases"][exits] for r in results]
    print(f"{exits} high exits: baseline {sum(c['baseline'] is not None for c in cases)}/21")
    surviving = [tuple(b for b, w in c["typed_pivot_bands"].items() if w) for c in cases]
    print(f"  typed occupancy survivors {sum(bool(s) for s in surviving)}/21")
    print("  possible pivot bands per row:", dict(Counter(surviving)))
    print("  by band:", [sum(str(b) in s for s in surviving) for b in range(4)])
(HERE / "witnesses.json").write_text(json.dumps(results, indent=2) + "\n")

# Compare the same quadratic-prefix requirement with and without charging
# the pivot product to its own band. The first case localizes the prefix
# quadratic port to 5–9. The second moves the pivot to 1–4 as a control.
for pivot in (0, 1, 2, 3):
    retained = [solve(row, 1, True, dst_band=pivot, prefix_quad_band=1)
                for row in rows]
    print(f"One high exit, prefix Q port in 5–9, pivot band {pivot}:",
          sum(w is not None for w in retained), "/ 21")

print("One high exit, both a prefix Q port and a resident Q operand in 5–9:")
for pivot in (0, 1, 2, 3):
    kept = [row for row in rows if solve(row, 1, True, dst_band=pivot,
                                       prefix_quad_band=1, residual_mid_quad=1)]
    print(f"  pivot band {pivot}: {len(kept)} / 21")
    print("    Q4 histogram:", dict(sorted(Counter(row[5] for row in kept).items())))

profiles = []
for exits in (0, 1):
    candidates = [(a, b, d) for a in range(4 - exits) for b in range(4 - exits - a)
                  for d in range(4)]
    pairs = ((row, a, b, d) for row in rows for a, b, d in candidates)
    before = after = 0
    for row, a, b, d in pairs:
        baseline = solve(row, exits, False, dst_band=d, final_pair=(a, b))
        if baseline is not None:
            before += 1
            w = solve(row, exits, True, dst_band=d, final_pair=(a, b))
            if w is not None:
                after += 1
            profiles.append(dict(row=row, high_exits=exits, permanent=[a, b],
                                 pivot_band=d, retained=w is not None))
    print(f"{exits} high exits, (row, P_1–4, P_5–9, pivot band): {before} -> {after}")
(HERE / "profiles.json").write_text(json.dumps(profiles, indent=2) + "\n")
