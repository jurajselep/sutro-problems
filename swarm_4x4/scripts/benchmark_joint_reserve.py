"""Check rows against the independent CP-SAT model and time a complete scan."""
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

import ortools

HERE = Path(__file__).resolve().parent
REFERENCE = HERE.parent / "attempts/attempt_0080_lb_minimizers_joint_reserve_cancellations/work/joint_439.py"
sys.path.insert(0, str(REFERENCE.parent))
from joint_439 import enumerate_rows


def measured(fn):
    begin = time.perf_counter_ns()
    result = fn()
    return result, (time.perf_counter_ns() - begin) / 1e6


def main():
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
        for cap in (437, 438, 439, 440, 441):
            args = ("joint-reserve", "cases", str(cap))
            expected = None
            timings = {"reference": [], "binary": [], "launcher": []}
            for i in range(report["native_runs"]):
                if i < report["reference_runs"]:
                    with contextlib.redirect_stdout(io.StringIO()):
                        rows, ms = measured(lambda: enumerate_rows(cap, True))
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
            assert int(output(binary, "joint-reserve", "count", str(cap))) == len(expected)
            serialized = "".join(" ".join(map(str, row)) + "\n" for row in sorted(expected))
            report["caps"][cap] = dict(rows=len(expected), rows_sha256=hashlib.sha256(serialized.encode()).hexdigest(),
                                       **{k + "_median_ms": statistics.median(v) for k, v in timings.items()})
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
