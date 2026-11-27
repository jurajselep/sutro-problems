"""Differential check and paired process-level benchmark for the finite Rust probe."""

import hashlib
import itertools
import json
import os
import platform
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ATTEMPT = next((HERE.parent / "attempts").glob("attempt_0038_*"))
sys.path.insert(0, str(ATTEMPT / "work"))
from extremal import extremal_cases

LAUNCHER = HERE / "extremal-scan"
SOURCE = HERE / "extremal_scan.rs"
FLAGS = ("--exact-tier-one", "--arrival", "--operand-charge", "--saturation")


def reference(rows, cap, flags):
    """Apply optional cuts independently to the original Python generator's rows."""
    for c, p, n, m, q_start, t, d_max in rows:
        q1 = 32
        if FLAGS[0] in flags:
            while 2 * q1 < p + 32:
                q1 += 1
        if FLAGS[2] in flags and not any(
            538 + 5 * c <= 2 * t + 2 * m + 4 * p
            or 408 + 5 * c <= 2 * n0 + 2 * m + 8 * p
            for n0 in range(32 - c, 1 + t - max(2 * p + 64, 3 * p + 32))
        ):
            continue
        q, e = q_start, 12
        if FLAGS[1] in flags:
            while 3 * n + m + 3 * q < 93 or (q <= 2 and 3 * n + m + 2 * q < 96):
                q += 1
            while e + q < 13:
                e += 1
        if t + max(0, 31 - c) + p + q1 + n + m + q + e + 92 > cap:
            continue
        row = (c, p, n, m, q, t, d_max)
        if FLAGS[3] in flags:
            for d in range((483 + 5 * c) // 4 - 2 * p, d_max + 1):
                if d + 2 * p != 120 or p + d >= 84:
                    yield (*row, d)
        else:
            yield row


def cycles():
    for tags in itertools.product(range(1, 16), repeat=4):
        if any(tags[i] == tags[(i + 1) % 4] for i in range(4)):
            continue
        for f in range(1, 16):
            bits = sum((((t & f).bit_count() % 2) << i) for i, t in enumerate(tags))
            if bits in (3, 6, 9, 12, 15):
                break
        else:
            a, b, c, d = tags
            assert (a == c and d == a ^ b) or (b == d and c == a ^ b)
            yield tags


def render(rows):
    return "".join(" ".join(map(str, row)) + "\n" for row in rows).encode()


def timed(args, env=None):
    start = time.perf_counter_ns()
    output = subprocess.check_output(args, env=env)
    return (time.perf_counter_ns() - start) / 1e6, output


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    if sys.argv[1:2] == ["--reference"]:
        if sys.argv[2] == "cycles":
            sys.stdout.buffer.write(render(cycles()))
        else:
            cap = int(sys.argv[3])
            sys.stdout.buffer.write(
                render(reference(extremal_cases(cap), cap, sys.argv[4:]))
            )
        return

    cpu = int(sys.argv[1]) if len(sys.argv) > 1 else max(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    verify = {}
    for cap in (424, 425, 426, 428, 429, 430, 431):
        base = list(extremal_cases(cap))
        summary = hashlib.sha256()
        counts = {}
        for nflags in range(len(FLAGS) + 1):
            for flags in itertools.combinations(FLAGS, nflags):
                ref = render(reference(base, cap, flags))
                actual = subprocess.check_output([LAUNCHER, "cases", str(cap), *flags])
                assert actual == ref, (cap, flags)
                summary.update(digest(actual).encode())
                counts[" ".join(flags) or "base"] = ref.count(b"\n")
        verify[cap] = {
            "verified_flag_combinations": len(counts),
            "base_projected_rows": counts["base"],
            "tier_one_arrival_operand_charge_rows": counts[" ".join(FLAGS[:3])],
            "with_conditional_saturation_rows": counts[" ".join(FLAGS)],
            "sha256_of_ordered_result_hashes": summary.hexdigest(),
        }
    cycle_rows = render(cycles())
    assert (
        cycle_rows == subprocess.check_output([LAUNCHER, "cycles"])
        and cycle_rows.count(b"\n") == 420
    )

    # A new cache directory measures a compulsory first compilation with the same toolchain.
    with tempfile.TemporaryDirectory() as td:
        env = {**os.environ, "XDG_CACHE_HOME": td}
        cold, output = timed([LAUNCHER, "cases", "430", *FLAGS[:3]], env)
        (cached_bin,) = [
            p
            for p in (Path(td) / "sutro-4x4" / "extremal-scan").iterdir()
            if p.suffix != ".lock"
        ]
        samples = {}
        for args in [["cases", "425"], ["cases", "430", *FLAGS[:3]], ["cycles"]]:
            commands = {
                "python": [sys.executable, __file__, "--reference", *args],
                "rust_launcher": [LAUNCHER, *args],
                "cached_binary": [cached_bin, *args],
            }
            times = {name: [] for name in commands}
            expect = None
            for i in range(5):
                order = list(commands) if i % 2 == 0 else list(reversed(commands))
                for name in order:
                    duration, data = timed(commands[name], env)
                    if expect is None:
                        expect = data
                    assert expect == data
                    times[name].append(round(duration, 3))
            medians = {k: round(statistics.median(v), 3) for k, v in times.items()}
            samples[" ".join(args)] = {
                "rows": expect.count(b"\n"),
                "sha256": digest(expect),
                "elapsed_ms": times,
                "median_ms": medians,
                "launcher_speedup": round(
                    medians["python"] / medians["rust_launcher"], 1
                ),
            }
        assert digest(output) == samples["cases 430 " + " ".join(FLAGS[:3])]["sha256"]

    print(
        json.dumps(
            {
                "command": f"python3 swarm_4x4/scripts/benchmark_extremal.py {cpu}",
                "scope": "Projected integer rows and ordered binary four-cycle tags. Saturation is a research hypothesis.",
                "cpu_affinity": [cpu],
                "host_cpu": next(
                    v.split(":", 1)[1].strip()
                    for v in Path("/proc/cpuinfo").read_text().splitlines()
                    if v.startswith("model name")
                ),
                "python": platform.python_version(),
                "rustc": subprocess.check_output(
                    ["rustc", "--version"], text=True
                ).strip(),
                "source_sha256": digest(SOURCE.read_bytes()),
                "python_oracle_sha256": digest(
                    (ATTEMPT / "work" / "extremal.py").read_bytes()
                ),
                "cold_compile_and_run_ms": round(cold, 3),
                "order": "Five paired rounds, order reverses on odd rounds. Each duration includes process startup and stdout capture. Cold run in empty launcher cache.",
                "samples": samples,
                "differential_checks": verify,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
