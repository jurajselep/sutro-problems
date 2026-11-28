"""Check rows against the independent CP-SAT model and time a complete scan."""
import argparse
from collections import Counter
import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time

from operand_groups import strict_groups

import ortools
from ortools.sat.python import cp_model

HERE = Path(__file__).resolve().parent
REFERENCE = HERE.parent / "attempts/attempt_0080_lb_minimizers_joint_reserve_cancellations/work/joint_439.py"
sys.path.insert(0, str(REFERENCE.parent))
from joint_439 import NAMES, enumerate_rows

SURPLUS_MODES = ("frequent-surplus", "small-product-visibility")
STRICT_MODES = ("strict-incidence", *SURPLUS_MODES)
ROUNDED_MODES = ("rounded-covers", *STRICT_MODES)
FINAL_MODES = ("two-final", "rank-loss", *ROUNDED_MODES)


def measured(fn):
    begin = time.perf_counter_ns()
    result = fn()
    return result, (time.perf_counter_ns() - begin) / 1e6


def frontier_rows(cap, rank_loss, rounded_covers=False, strict_incidence=False,
                  frequent_surplus=False, small_product_visibility=False):
    """Submit the literal Lean count inequalities to CP-SAT without native loop bounds."""
    model = cp_model.CpModel()
    variables = [model.new_int_var(0, cap, name) for name in NAMES]
    c, n0, n1, n4, m4, q4, t0, p, q1, e4, r9, r16, r25, d = variables
    arrival = 3*n4 + m4
    for constraint in (
        32 <= c+n0, 31 <= c+n1, 28 <= c+n4,
        n0+2*p+64 <= t0, n0+3*p+32+d <= t0,
        536+5*c <= 2*t0+2*m4+4*p, p+32+2*d <= 2*q1,
        528+5*c <= 4*(n1+m4+q1)+6*p, 93 <= arrival+3*q4,
        12 <= e4, 13 <= e4+q4, 196 <= t0+m4, 34 <= r9,
        656+3*c <= 2*t0+2*n0+4*m4+4*p, 760 <= 2*t0+2*n0+4*r9+c+4*p,
        20 <= r16, 8 <= r25, 960+10*c <= 4*(n0+m4+36)+16*p+8*d,
        568+c <= 4*(r9+n1+d)+8*p, 264 <= 2*(n0+m4+d)+4*p,
        316 <= 2*(r9+c+n0+d)+4*p,
        t0+n1+p+q1+n4+m4+q4+e4+r9+r16+r25+31 <= cap,
    ):
        model.add(constraint)

    def either(first, second):
        selector = model.new_bool_var("")
        model.add(first).only_enforce_if(selector)
        model.add(second).only_enforce_if(~selector)
        if rounded_covers:
            # Pick the first branch whenever it holds. Each counter row then
            # has a single assignment to all disjunction selectors.
            expr = cp_model.LinearExpr.weighted_sum(first.vars, first.coeffs) + first.offset
            model.add_linear_expression_in_domain(expr, first.bounds.complement()).only_enforce_if(~selector)

    either(538+5*c <= 2*t0+2*m4+4*p, 408+5*c <= 2*n0+2*m4+8*p)
    either(590+3*c <= 2*t0+2*r9+4*p, 524+3*c <= 2*t0+2*r9+2*p)
    either(q4 >= 3, 96 <= arrival+2*q4)
    either(q4 >= 2, 96 <= arrival+q4)
    for reads, floor in enumerate((43, 42, 39)):
        either(q4 != reads, n4+m4 >= floor)
    if rank_loss:
        model.add(r25 >= 10)
    if rounded_covers:
        quarters = model.new_int_var(0, (cap + 3)//4, "ceil_c_over_four")
        model.add(c <= 4*quarters)
        model.add(4*quarters <= c+3)
        h = 120+c+quarters
        if strict_incidence:
            # On the only boundary that can fail the strict cut, physical D
            # equals 120-2P. Reify the literal D>P test on that boundary.
            leaf_required = model.new_bool_var("degree_one_required_at_equality")
            model.add(120-2*p > p).only_enforce_if(leaf_required)
            model.add(120-2*p <= p).only_enforce_if(~leaf_required)
            required = model.new_int_var(120, 121+cap+(cap+3)//4, "strict_cover_floor")
            model.add_max_equality(required, [h, 120+leaf_required])
            h = required
        if frequent_surplus:
            threshold = model.new_bool_var("nonleaf_threshold")
            model.add(4*p < 152+3*c+quarters).only_enforce_if(threshold)
            model.add(4*p >= 152+3*c+quarters).only_enforce_if(~threshold)
            visible = threshold
            if small_product_visibility:
                # SmallProductTierCovers in #171 transfers this #144 physical
                # witness to the same four- and nine-cell program inequalities.
                small = model.new_bool_var("at_most_38_products")
                model.add(p <= 38).only_enforce_if(small)
                model.add(p > 38).only_enforce_if(~small)
                visible = model.new_bool_var("threshold_or_small")
                model.add_max_equality(visible, [threshold, small])
            # Encode the original physical inequality, with a unique integer
            # ceiling for each c. This avoids using the native rounded formula.
            max_floor = (488+5*cap)//4
            surplus = model.new_int_var(0, max_floor, "five_unit_surplus_floor")
            model.add(4*surplus >= 485+5*c).only_enforce_if(visible)
            model.add(4*surplus <= 488+5*c).only_enforce_if(visible)
            model.add(surplus == 0).only_enforce_if(~visible)
            combined = model.new_int_var(120, max_floor, "combined_cover_floor")
            model.add_max_equality(combined, [h, surplus])
            h = combined
        for constraint in (
            2*h <= n0+m4+36+2*d+4*p,
            2*h <= n0+r9+c+10+2*d+4*p,
            h <= 4+m4+n1+d+2*p,
            h <= r9+c+n1+d-22+2*p,
            32+2*h <= c+2*(4+m4+n0+d)+4*p,
            32+2*h <= c+2*(r9+c+n0+d-22)+4*p,
        ):
            model.add(constraint)
        for b in (m4+4, r9+c-22):
            model.add(96+2*h <= c+t0+n0+2*b+2*p)
            model.add(64+2*h <= t0+b+32+2*p)
            either(64+2*h < t0+b+32+2*p, 2*h <= n0+b+32+4*p)

    class Rows(cp_model.CpSolverSolutionCallback):
        def __init__(self):
            super().__init__()
            self.rows = set()

        def on_solution_callback(self):
            self.rows.add(tuple(self.value(var) for var in variables))

    result = Rows()
    solver = cp_model.CpSolver()
    solver.parameters.enumerate_all_solutions = True
    solver.parameters.num_workers = 1
    status = solver.solve(model, result)
    assert status in (cp_model.OPTIMAL, cp_model.INFEASIBLE), solver.status_name(status)
    return result.rows


def reference_rows(cap, mode):
    if mode in FINAL_MODES:
        return frontier_rows(
            cap, rank_loss=mode != "two-final",
            rounded_covers=mode in ROUNDED_MODES,
            strict_incidence=mode in STRICT_MODES,
            frequent_surplus=mode in SURPLUS_MODES,
            small_product_visibility=mode == "small-product-visibility",
        )
    rows = enumerate_rows(cap, True)
    if mode == "hall-cover":
        return {row for row in rows if 2 * (row[1] + row[4] + row[13]) + 4 * row[7] >= 264}
    return rows


def row_hash(rows):
    serialized = "".join(" ".join(map(str, row)) + "\n" for row in sorted(rows))
    return hashlib.sha256(serialized.encode()).hexdigest()


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    modes = cli.add_mutually_exclusive_group()
    for mode in ("hall-cover", *FINAL_MODES):
        modes.add_argument("--" + mode, action="store_const", dest="mode", const=mode)
    cli.add_argument("--caps", type=int, nargs="+", help="Override the frontier's default score caps")
    options = cli.parse_args()
    cpu = max(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    launcher = str(HERE / "extremal-scan")
    with tempfile.TemporaryDirectory() as cache:
        env = dict(os.environ, XDG_CACHE_HOME=cache)

        def output(*cmd):
            return subprocess.check_output(cmd, env=env, text=True)

        binary, build_ms = measured(lambda: output(launcher, "--print-binary", "joint-reserve").strip())
        report = {"cpu": cpu, "rustc": output("rustc", "--version").strip(), "ortools": ortools.__version__,
                  "cold_compile_and_resolve_ms": build_ms, "native_runs": 15, "reference_runs": 3,
                  "source_sha256": hashlib.sha256((HERE / "joint_reserve.rs").read_bytes()).hexdigest(),
                  "reference_sha256": hashlib.sha256(REFERENCE.read_bytes()).hexdigest(), "caps": {}}
        flags = ("--" + options.mode,) if options.mode else ()
        report["mode"] = options.mode or "joint-reserve"
        if options.mode in FINAL_MODES:
            report["reference_sha256"] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
        default_caps = {"two-final": (440, 441, 442), "rank-loss": (440, 441, 442, 443, 444),
                        "rounded-covers": (442, 443, 444, 445), "strict-incidence": (443, 444, 445),
                        "frequent-surplus": (445, 446, 447, 448), "small-product-visibility": (445, 446, 447, 448)}
        report["reference_method"] = ("CP-SAT enumeration followed by the independent Hall predicate" if flags
                                      else "CP-SAT enumeration")
        if options.mode in ("two-final", "rank-loss"):
            report["reference_method"] = "CP-SAT enumeration with literal joint constraints and finalization floors"
        if options.mode == "rounded-covers":
            report["reference_method"] = "CP-SAT enumeration with literal rank-loss, rounded operand-cover and creation-reserve constraints at four and nine cells"
        if options.mode == "strict-incidence":
            report["scope"] = "Conditional strict-incidence projection; the benchmark does not certify a bound."
            report["reference_method"] = "CP-SAT encodes D>P at D+2P=120 and feeds the required cover floor into every rounded four- and nine-cell inequality."
        if options.mode == "frequent-surplus":
            report["columns"] = NAMES
            report["derived_reference"] = "Additional #144 P<=38 visibility branch, independently enumerated by CP-SAT. The native flag implements the frozen #146/#147 floor."
            report["floor"] = "NearTierCovers.incidence(c,P) in attempts 146 and 147"
            report["reference_method"] = "Independent CP-SAT reifies the strict visibility threshold and rounds the physical inequality 485+5c <= 4(D+2P) before applying all ten cover constraints."
            report["command"] = "swarm_4x4/.venv/bin/python swarm_4x4/scripts/benchmark_joint_reserve.py --frequent-surplus"
        if options.mode == "small-product-visibility":
            report["columns"] = NAMES
            report["floor"] = "SmallProductTierCovers.incidence(c,P) in attempt 171"
            report["reference_method"] = "CP-SAT reifies P<=38 or the strict visibility threshold, rounds 485+5c <= 4(D+2P), and enforces the four- and nine-cell constraints."
            report["command"] = "swarm_4x4/.venv/bin/python swarm_4x4/scripts/benchmark_joint_reserve.py --small-product-visibility"
        for cap in options.caps or default_caps.get(options.mode, (437, 438, 439, 440, 441)):
            args = ("joint-reserve", "cases", str(cap), *flags)
            expected = None
            timings = {"reference": [], "binary": [], "launcher": []}
            for i in range(report["native_runs"]):
                if i < report["reference_runs"]:
                    with contextlib.redirect_stdout(io.StringIO()):
                        rows, ms = measured(lambda: reference_rows(cap, options.mode))
                    if expected is None:
                        expected = rows
                    assert rows == expected
                    timings["reference"].append(ms)
                variants = [("binary", binary), ("launcher", launcher)]
                for key, program in (variants if i % 2 else reversed(variants)):
                    data, ms = measured(lambda: output(program, *args))
                    rows = [tuple(map(int, line.split())) for line in data.splitlines()]
                    assert len(rows) == len(expected) and set(rows) == expected, (cap, key)
                    timings[key].append(ms)
            assert int(output(binary, "joint-reserve", "count", str(cap), *flags)) == len(expected)
            report["caps"][cap] = dict(rows=len(expected), rows_sha256=row_hash(expected),
                                       first_row=min(expected, default=None),
                                       products=dict(sorted(Counter(row[7] for row in expected).items())),
                                       r25=dict(sorted(Counter(row[12] for row in expected).items())),
                                       r16_plus_r25=dict(sorted(Counter(row[11] + row[12] for row in expected).items())),
                                       **{k + "_median_ms": statistics.median(v) for k, v in timings.items()})
            if options.mode in ROUNDED_MODES:
                report["caps"][cap]["native_rows_sha256"] = row_hash(rows)
                assert report["caps"][cap]["rows_sha256"] == report["caps"][cap]["native_rows_sha256"]
            if options.mode == "strict-incidence":
                previous = reference_rows(cap, "rounded-covers")
                assert expected <= previous
                report["caps"][cap].update(
                    rounded_rows=len(previous), excluded=len(previous - expected),
                    frequent_directions=dict(sorted(Counter(row[0] for row in expected).items())),
                    cancellations=dict(sorted(Counter(row[13] for row in expected).items())),
                    exit_reads_above_four=dict(sorted(Counter(row[9] for row in expected).items())),
                    operand_groups=strict_groups(expected),
                )
            if options.mode == "frequent-surplus":
                previous = int(output(binary, "joint-reserve", "count", str(cap), "--strict-incidence"))
                derived = frontier_rows(cap, rank_loss=True, rounded_covers=True, strict_incidence=True,
                                        frequent_surplus=True, small_product_visibility=True)
                assert derived <= expected
                extra = expected-derived
                assert all(row[0] == 0 and row[7] == 38 for row in extra)
                comparison = dict(rows=len(derived), rows_sha256=row_hash(derived), excluded=len(extra))
                if cap == 447:
                    comparison["excluded_rows"] = sorted(extra)
                summary = report["caps"][cap]
                summary.update(
                    derived_small_product_visibility=comparison,
                    strict_rows=previous,
                    excluded=previous-len(expected),
                    frequent_directions=dict(sorted(Counter(row[0] for row in expected).items())),
                    cancellations=dict(sorted(Counter(row[13] for row in expected).items())),
                    exit_reads_above_four=dict(sorted(Counter(row[9] for row in expected).items())),
                    operand_groups=strict_groups(expected, frequent_surplus=True),
                    native_scans_per_second=round(1000/summary["binary_median_ms"], 1),
                    launcher_scans_per_second=round(1000/summary["launcher_median_ms"], 1),
                    reference_scans_per_second=round(1000/summary["reference_median_ms"], 1),
                )
            if options.mode == "small-product-visibility":
                previous = reference_rows(cap, "frequent-surplus")
                assert expected <= previous
                excluded = previous - expected
                assert all(row[0] == 0 and row[7] == 38 for row in excluded)
                summary = report["caps"][cap]
                summary.update(
                    frequent_surplus_rows=len(previous), excluded=len(excluded),
                    operand_groups=strict_groups(expected, frequent_surplus=True, small_product_visibility=True),
                    native_scans_per_second=round(1000/summary["binary_median_ms"], 1),
                    launcher_scans_per_second=round(1000/summary["launcher_median_ms"], 1),
                    reference_scans_per_second=round(1000/summary["reference_median_ms"], 1),
                )
                if cap == 447:
                    summary["excluded_rows"] = sorted(excluded)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
