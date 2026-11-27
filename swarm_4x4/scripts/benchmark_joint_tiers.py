"""Audit the native joint-tier count against row-by-row integer witness search."""

import hashlib
import itertools
import json
import os
import platform
import random
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path

from benchmark_extremal_batch import COMBINATIONS, FLAGS, HERE, LAUNCHER, batch, timed

JOINT = "--joint-tiers"
COPY = "--copy-charge"
CHECKED = FLAGS[:3]


def witness(row, cap, flags, p_floor=0, q_floor=0, copy_charge=False):
    c, p, n4, m4, q4, t0, *_ = row
    if p < p_floor or t0 + m4 < 196:
        return False
    n1 = max(31 - c, 0)
    q1 = max(32, (p + 33) // 2) if "--exact-tier-one" in flags else 32
    q4 = max(q_floor, q4)
    e4 = max(12, 13 - q4) if "--arrival" in flags else 12
    # The other tiers and E0, E1 consume >= 58. Tier nine consumes >= 34.
    remaining = cap - 58 - t0 - n1 - p - q1 - n4 - m4 - q4 - e4
    if remaining < 34:
        return False
    # Direct search for compatible nonnegative N0, M9. N9 can take its
    # minimum value since none of these inequalities benefit from larger N9.
    for m9 in range(m4 + 1):
        if m9 + max(0, 23 - c) + 7 > remaining or t0 + m9 < 191:
            continue
        if 2*t0 + 2*m9 + 4*p < 526 + 5*c:
            continue
        for n0 in range(32 - c, min(t0 - 2*p - 64, t0 - 3*p - 32) + 1):
            # Add twice the 0051 cost inequality to the incidence and K+d
            # bounds. Drop 3d >= 0. Keep N0 and M9 explicit in the oracle.
            if copy_charge and any(
                672 > 2*t0 + 2*n0 + 4*mul + 4*s + 4*p for s, mul in ((4, m4), (9, m9))
            ):
                continue
            if (2*t0 + 2*m9 + 4*p >= 528 + 5*c
                    or 2*n0 + 2*m9 + 8*p >= 398 + 5*c):
                return True
    return False


def main():
    cpu = int(sys.argv[1]) if len(sys.argv) > 1 else max(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    sha = lambda data: hashlib.sha256(data).hexdigest()
    suites = {}
    for start in (424, 429):
        pairs = [(cap, f) for cap in range(start, start + 8) for f in COMBINATIONS]
        suites[start] = [(str(cap), *flags, JOINT) for cap, flags in pairs]
    queries = sorted(set(suites[424] + suites[429]))
    report = {
        "command": f"python3 swarm_4x4/scripts/benchmark_joint_tiers.py {cpu}",
        "host": platform.processor() or platform.machine(),
        "cpu_affinity": [cpu],
        "rustc": subprocess.check_output(["rustc", "--version"], text=True).strip(),
        "source_sha256": sha((HERE / "extremal_batch.rs").read_bytes()),
        "reference_rows_sha256": sha((HERE / "extremal_scan.rs").read_bytes()),
        "oracle": "Frozen Rust cases rows; Python searches N0 and M9 witnesses for the mixing, nine-cell and 0051 inequalities. For 0051 it checks 672 <= 2*T0 + 2*N0 + 4*M_S + 4*S + 4*P at each tier. Counts include all projected survivors.",
        "timing": "Five shuffled warmed launcher batches per 128-query workload on one CPU, including subprocess startup, request serialization and complete stdout consumption.",
    }
    with tempfile.TemporaryDirectory() as cache:
        env = {**os.environ, "XDG_CACHE_HOME": cache}
        subprocess.check_output([LAUNCHER, "cases", "0"], env=env)
        row_bin, = [p for p in (Path(cache) / "sutro-4x4/extremal-scan").iterdir() if p.suffix != ".lock"]
        cold_ms, _ = timed(batch, LAUNCHER, [("432", *CHECKED, JOINT)], env)
        report["compile_and_first_count_ms"] = round(cold_ms, 3)
        oracle, raw_counts = {}, {}
        frontier = {}
        for q in queries:
            cap, flags = int(q[0]), q[1:-1]
            src = subprocess.check_output([row_bin, "cases", str(cap), *flags], env=env)
            rows = [tuple(map(int, l.split())) for l in src.splitlines()]
            raw_counts[q] = len(rows)
            survivors = [r for r in rows if witness(r, cap, flags)]
            oracle[q] = len(survivors)
            copy_q = (*q[:-1], COPY)
            copy_survivors = [r for r in survivors if witness(r, cap, flags, copy_charge=True)]
            oracle[copy_q] = len(copy_survivors)
            oracle[(*q, COPY)] = len(copy_survivors)
            if flags == CHECKED:
                frontier[str(cap)] = {"joint_tiers": len(survivors), "copy_charge": len(copy_survivors)}
                if cap == 432:
                    frontier[str(cap)]["joint_rows_c_p_n4_m4_q4_t0_dmax"] = survivors
            if flags == CHECKED and 429 <= cap <= 434:
                for p_floor, q_floor in itertools.product((38, 40, 41), (1, 3, 5)):
                    test = (*q, f"--min-products={p_floor}", f"--min-q4={q_floor}")
                    oracle[test] = sum(witness(r, cap, flags, p_floor, q_floor) for r in rows)
                    oracle[(*test, COPY)] = sum(
                        witness(r, cap, flags, p_floor, q_floor, copy_charge=True) for r in rows
                    )
        all_results = batch(LAUNCHER, list(oracle), env)
        assert all_results == list(oracle.values())
        report["parity"] = {"queries": len(oracle), "original_rows_checked": sum(raw_counts.values()),
                            "counts_sha256": sha(json.dumps(all_results).encode())}
        report["with_checked_flags"] = frontier
        timings = {}
        rng = random.Random(431)
        for start, suite in suites.items():
            timing = {}
            for mode in ("baseline", JOINT, COPY):
                samples = []
                for _ in range(5):
                    order = rng.sample(suite, len(suite))
                    args = [q[:-1] if mode == "baseline" else (*q[:-1], mode) for q in order]
                    elapsed, results = timed(batch, LAUNCHER, args, env)
                    expected = ([raw_counts[q] for q in order] if mode == "baseline"
                                else [oracle[key] for key in args])
                    assert results == expected
                    samples.append(elapsed)
                median = statistics.median(samples)
                timing[mode.removeprefix("--").replace("-", "_")] = {
                    "wall_ms": [round(v, 3) for v in samples],
                    "median_ms": round(median, 3),
                    "experiments_per_second": round(len(suite) * 1000 / median, 1),
                }
            timings[f"caps_{start}_{start + 7}_all_16_flag_combinations"] = timing
        report["suite"] = timings
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
