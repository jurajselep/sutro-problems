"""Compare count experiments against the frozen row-emitting Rust implementation."""

import hashlib
import itertools
import json
import os
import random
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LAUNCHER = HERE / "extremal-scan"
COUNT_SOURCE = HERE / "baselines" / "2026-11-27-batch" / "extremal_batch.rs"
BASE = "81d2663dafbf13bb93cdf3cdef23601f0ba008a5"
FLAGS = ("--exact-tier-one", "--arrival", "--operand-charge", "--saturation")
COMBINATIONS = [group for k in range(5) for group in itertools.combinations(FLAGS, k)]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def timed(call, *args):
    start = time.perf_counter_ns()
    result = call(*args)
    return (time.perf_counter_ns() - start) / 1e6, result


def previous_files(target):
    for name in ("extremal-scan", "extremal_scan.rs"):
        data = subprocess.check_output(
            ["git", "show", f"{BASE}:swarm_4x4/scripts/{name}"], cwd=ROOT
        )
        (target / name).write_bytes(data)
    (target / "extremal-scan").chmod(0o700)
    return target / "extremal-scan"


def compiled(cache):
    binaries = [
        p
        for p in (cache / "sutro-4x4" / "extremal-scan").iterdir()
        if p.suffix != ".lock"
    ]
    [binary] = binaries
    return binary


def batch(binary, queries, env):
    payload = "".join(" ".join(q) + "\n" for q in queries).encode()
    raw = subprocess.check_output([binary, "batch"], input=payload, env=env)
    return list(map(int, raw.splitlines()))


def scalar(binary, queries, env, mode):
    result = []
    for q in queries:
        answer = subprocess.check_output([binary, mode, *q], env=env)
        result.append(int(answer) if mode == "count" else answer.count(b"\n"))
    return result


def assumption_oracle(rows, cap, product_floor, q4_floor, saturation):
    count = 0
    for row in rows:
        c, p, n, m, q, t, d_max = row
        q = max(q, q4_floor)
        # Input rows already obey the three checked cuts. Raising Q4 preserves
        # those inequalities. Only the minimum E4 and total cost need updating.
        q1 = max(32, (p + 33) // 2)
        e4 = max(12, 13 - q)
        if p < product_floor or t + max(0, 31 - c) + p + q1 + n + m + q + e4 + 92 > cap:
            continue
        if saturation:
            count += sum(
                d + 2 * p != 120 or p + d >= 84
                for d in range((483 + 5 * c) // 4 - 2 * p, d_max + 1)
            )
        else:
            count += 1
    return count


def main():
    cpu = int(sys.argv[1]) if len(sys.argv) > 1 else max(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    suite = [(str(cap), *flags) for cap in range(424, 432) for flags in COMBINATIONS]
    report = {
        "command": f"python3 swarm_4x4/scripts/benchmark_extremal_batch.py {cpu}",
        "cpu_affinity": [cpu],
        "cpu_model": next(
            s.split(":", 1)[1].strip()
            for s in Path("/proc/cpuinfo").read_text().splitlines()
            if s.startswith("model name")
        ),
        "rustc": subprocess.check_output(["rustc", "--version"], text=True).strip(),
        "baseline_commit": BASE,
        "row_source_sha256": sha((HERE / "extremal_scan.rs").read_bytes()),
        "count_source_sha256": sha(COUNT_SOURCE.read_bytes()),
        "launcher_sha256": sha(LAUNCHER.read_bytes()),
        "comparison": "Every experiment returns the exact row count for one cap/flag combination. Legacy modes stream all rows to the caller, who counts newlines. Count modes analytically sum T0 intervals. All timed calls include process startup, request creation and output consumption.",
        "workload": {
            "caps": list(range(424, 432)),
            "all_subsets_of": FLAGS,
            "distinct_queries": len(suite),
            "rounds": 5,
            "shuffle_seed": 430,
        },
    }
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        frozen = root / "batch_v1"
        frozen.mkdir()
        batch_launcher = frozen / "extremal-scan"
        shutil.copy2(LAUNCHER, batch_launcher)
        shutil.copy2(COUNT_SOURCE, frozen / "extremal_batch.rs")
        old = previous_files(root)
        oldcache, newcache = root / "old", root / "new"
        env_old, env_new = (
            {**os.environ, "XDG_CACHE_HOME": str(c)} for c in (oldcache, newcache)
        )
        example = ("430", *FLAGS[:3])
        cold_old, r_old = timed(lambda: scalar(old, [example], env_old, "cases"))
        cold_new, r_new = timed(lambda: batch(batch_launcher, [example], env_new))
        assert r_old == r_new == [7]
        report["cold_compile_and_one_query_ms"] = {
            "old_row_launcher": round(cold_old, 3),
            "batch_launcher": round(cold_new, 3),
        }
        oldbin, newbin = compiled(oldcache), compiled(newcache)
        checks = [
            (str(cap), *f)
            for cap in (
                0,
                167,
                300,
                420,
                423,
                424,
                425,
                426,
                427,
                428,
                429,
                430,
                431,
                432,
                434,
                436,
            )
            for f in COMBINATIONS
        ]
        answer = scalar(oldbin, checks, env_old, "cases")
        assert answer == batch(newbin, checks, env_new)
        oracle = dict(zip(checks, answer, strict=True))
        report["parity"] = {
            "baseline_queries": len(checks),
            "counts_sha256": sha(json.dumps(answer).encode()),
        }
        hypothesis_queries, expected = [], []
        for cap in range(426, 435):
            raw = subprocess.check_output(
                [oldbin, "cases", str(cap), *FLAGS[:3]], env=env_old
            )
            rows = [list(map(int, line.split())) for line in raw.splitlines()]
            for p, q, s in itertools.product(range(37, 42), range(5), (False, True)):
                args = (str(cap), *FLAGS[:3], f"--min-products={p}", f"--min-q4={q}")
                hypothesis_queries.append((*args, "--saturation") if s else args)
                expected.append(assumption_oracle(rows, cap, p, q, s))
        assert expected == batch(newbin, hypothesis_queries, env_new)
        report["parity"].update(
            hypothesis_queries=len(expected),
            hypothesis_counts_sha256=sha(json.dumps(expected).encode()),
        )
        for invalid in (b"nonsense\n", b"430 --unknown\n", b"430 --min-q4=-1\n"):
            assert subprocess.run(
                [newbin, "batch"], input=invalid, capture_output=True, check=False
            ).returncode
        with subprocess.Popen(
            [newbin, "batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True
        ) as proc:
            proc.stdin.write("\n430 --arrival --exact-tier-one --operand-charge\n")
            proc.stdin.flush()
            assert proc.stdout.readline() == "7\n"
            proc.stdin.close()
            assert proc.wait() == 0
        methods = {
            "old_launcher_per_query": lambda qs: scalar(old, qs, env_old, "cases"),
            "old_binary_per_query": lambda qs: scalar(oldbin, qs, env_old, "cases"),
            "count_binary_per_query": lambda qs: scalar(newbin, qs, env_new, "count"),
            "batch_launcher": lambda qs: batch(batch_launcher, qs, env_new),
            "batch_binary": lambda qs: batch(newbin, qs, env_new),
        }
        timings = {k: [] for k in methods}
        rng = random.Random(430)
        for i in range(5):
            queries = rng.sample(suite, len(suite))
            expected = [oracle[q] for q in queries]
            order = list(methods)
            order = order[i:] + order[:i]
            for key in order:
                duration, counts = timed(methods[key], queries)
                assert counts == expected, key
                timings[key].append(duration)
        report["suite"] = {}
        for key, samples in timings.items():
            med = statistics.median(samples)
            report["suite"][key] = {
                "ms": [round(t, 3) for t in samples],
                "median_ms": round(med, 3),
                "experiments_per_second": round(1000 * len(suite) / med, 1),
            }
        repeats = []
        long_queries = [q for _ in range(32) for q in rng.sample(suite, len(suite))]
        expected = [oracle[q] for q in long_queries]
        for _ in range(5):
            duration, counts = timed(lambda: batch(batch_launcher, long_queries, env_new))
            assert counts == expected
            repeats.append(duration)
        report["sustained"] = {
            "queries_per_run": len(long_queries),
            "distinct_queries": len(suite),
            "query_memoization": False,
            "batch_launcher_ms": [round(t, 3) for t in repeats],
            "median_experiments_per_second": round(
                1000 * len(long_queries) / statistics.median(repeats), 1
            ),
        }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
