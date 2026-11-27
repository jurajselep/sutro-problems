"""Measure one-at-a-time adaptive queries over a resident solver's stdio pipes."""

import hashlib
import itertools
import json
import math
import os
import select
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
LAUNCHER = HERE / "extremal-scan"
WORKER = HERE / "extremal-worker"
QUERY_FLAGS = ("--exact-tier-one", "--arrival", "--operand-charge")
MODES = ("--joint-tiers", "--copy-charge")
CAPS = range(429, 437)


def suite():
    queries = []
    for cap, mode, mask in itertools.product(CAPS, MODES, range(8)):
        flags = [flag for bit, flag in enumerate(QUERY_FLAGS) if mask & (1 << bit)]
        queries.append((str(cap), mode, *flags))
    return queries


def request(proc, query):
    proc.stdin.write((" ".join(query) + "\n").encode())
    proc.stdin.flush()
    ready, _, _ = select.select([proc.stdout], [], [], 10)
    if not ready:
        proc.kill()
        raise TimeoutError(f"No reply to {query}")
    reply = proc.stdout.readline()
    if not reply.endswith(b"\n") or not reply[:-1].isdigit():
        raise ValueError(f"Invalid reply to {query}: {reply!r}")
    return int(reply)


def stats(values_ns):
    ordered = sorted(values_ns)
    return {
        "requests": len(ordered),
        "median_us": round(statistics.median(ordered) / 1000, 3),
        "p95_us": round(ordered[math.ceil(0.95 * len(ordered)) - 1] / 1000, 3),
        "max_us": round(ordered[-1] / 1000, 3),
    }


def worker_round(env, queries, expected, seed):
    first = time.perf_counter_ns()
    with subprocess.Popen([WORKER], stdin=subprocess.PIPE, stdout=subprocess.PIPE, env=env) as proc:
        assert request(proc, ("433", *QUERY_FLAGS, "--copy-charge")) == 29
        startup = time.perf_counter_ns() - first
        pending = list(enumerate(queries))
        index = seed
        durations, order = [], []
        while pending:
            number, query = pending.pop(index % len(pending))
            start = time.perf_counter_ns()
            reply = request(proc, query)
            durations.append(time.perf_counter_ns() - start)
            assert reply == expected[number]
            order.append(number)
            # The next request can be selected only after receiving this count.
            index = index * 31 + reply + number + 1
            index %= 2**32
        proc.stdin.close()
        assert proc.wait(timeout=10) == 0
    return startup, durations, order


def main():
    cpu = int(sys.argv[1]) if len(sys.argv) > 1 else max(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    queries = suite()
    packed = "".join(" ".join(q) + "\n" for q in queries).encode()
    with tempfile.TemporaryDirectory() as cache:
        env = {**os.environ, "XDG_CACHE_HOME": cache}
        first = time.perf_counter_ns()
        with subprocess.Popen([WORKER], stdin=subprocess.PIPE, stdout=subprocess.PIPE, env=env) as proc:
            assert request(proc, ("433", *QUERY_FLAGS, "--copy-charge")) == 29
            cold = time.perf_counter_ns() - first
            proc.stdin.close()
            assert proc.wait(timeout=10) == 0
        expected = list(map(int, subprocess.check_output([LAUNCHER, "batch"], env=env, input=packed).splitlines()))
        assert len(expected) == 128
        warmup = []
        runs = []
        latencies = []
        for seed in (431, 432, 433, 434, 435):
            startup, durations, order = worker_round(env, queries, expected, seed)
            warmup.append(startup)
            runs.append({**stats(durations), "seed": seed, "query_order": order, "round_trip_ns": durations})
            latencies.extend(durations)
        fresh = []
        for number in runs[2]["query_order"]:
            query = queries[number]
            start = time.perf_counter_ns()
            result = int(subprocess.check_output([LAUNCHER, "count", *query], env=env))
            fresh.append(time.perf_counter_ns() - start)
            assert result == expected[number]
    report = {
        "command": f"python3 swarm_4x4/scripts/benchmark_extremal_worker.py {cpu}",
        "cpu": cpu,
        "cpu_model": next(line.split(":", 1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")),
        "rustc": subprocess.check_output(["rustc", "--version"], text=True).strip(),
        "source_sha256": {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in (HERE / "extremal_batch.rs", LAUNCHER, WORKER)},
        "protocol": "One request in flight. The Python client measures request encoding, write and flush, ready wait, complete reply read and integer decoding. After each reply, its value and the previous selection determine the next query.",
        "workload": {"cost_caps": list(CAPS), "modes": MODES, "all_subsets_of": QUERY_FLAGS,
                     "queries_per_round": len(queries), "rounds": len(runs), "p95": "nearest rank",
                     "distinct_reference_counts": len(set(expected)),
                     "reference_counts_sha256": hashlib.sha256(json.dumps(expected).encode()).hexdigest()},
        "empty_cache_start_and_first_reply_ms": round(cold / 1e6, 3),
        "cached_start_and_first_reply_ms": [round(t / 1e6, 3) for t in warmup],
        "resident_round_trip": stats(latencies),
        "fresh_cached_launcher_per_query": {**stats(fresh), "round_trip_ns": fresh},
        "runs": runs,
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
