#!/usr/bin/env python3
"""Run a bounded native lower-bound experiment on each new certified proof."""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

import harness
from native_campaign_probe import queue_native_report
from scripts.operand_groups import strict_groups

LANE = "lb_native_frontier"
WORKER = "Rust lower-bound search"
ROW_LIMIT = 15_000


def measure(cap, scanner, classifier, cache, deadline):
    def run(*args):
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            raise TimeoutError("Native experiment time budget reached")
        return subprocess.check_output(args, timeout=remaining, text=True)

    mode = "--small-product-visibility"
    started = time.monotonic()
    row_count = int(run(scanner, "joint-reserve", "count", str(cap), mode))
    if row_count > ROW_LIMIT:
        return dict(cap=cap, initial_rows=row_count, status="row limit", row_limit=ROW_LIMIT)
    body = run(scanner, "joint-reserve", "cases", str(cap), mode)
    rows = [tuple(map(int, line.split())) for line in body.splitlines()]
    if len(rows) != row_count or any(len(row) != 14 for row in rows):
        raise ValueError("Native count and case output disagree")
    results = []
    surviving_rows = 0
    for group in strict_groups(rows, frequent_surplus=True, small_product_visibility=True):
        surviving = []
        for d in range(group["distinct_min"], group["distinct_max"]+1):
            key = (group["products"], d, group["frequent"])
            if key not in cache:
                cache[key] = json.loads(run(classifier, *map(str, key)))["survivors"]
            if cache[key]:
                surviving.append(d)
        if surviving:
            surviving_rows += group["rows"]
        results.append({**group, "surviving_directions": surviving})
    return dict(cap=cap, initial_rows=row_count, surviving_rows=surviving_rows, groups=results,
                rows_sha256=hashlib.sha256(body.encode()).hexdigest(),
                elapsed_ms=round((time.monotonic()-started)*1000, 2), status="complete")


def write_atomic(path, body):
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_text(body)
    temporary.replace(path)


def run(campaign, timeout):
    snapshots = {s["snapshot_id"]: s for s in map(json.loads, harness.SNAPSHOTS_LOG.read_text().splitlines())}
    current = next(reversed(snapshots.values()))
    lb, ub = current["lb_score"], current["ub_score"]
    if lb >= ub or campaign["status"] != "running" or campaign["deadline_epoch"] <= time.time():
        return
    proof = harness.SNAPSHOTS_DIR / current["snapshot_id"] / "lean/Matmul4x4/Proofs/NearTierCovers.lean"
    if not proof.is_file():
        return
    ledger = harness.ATTEMPTS_LOG.read_text()
    folder = None
    done = False
    interrupted_runs = 0
    for prior in sorted(harness.ATTEMPTS_DIR.glob(f"attempt_*_{LANE}_*"), reverse=True):
        try:
            meta = json.loads((prior / "meta.json").read_text())
        except FileNotFoundError:
            continue
        decided = f" | attempt={meta['attempt_id']:04d} |" in ledger
        # The dispatch snapshot is immutable and identifies the proof even across window rollovers.
        base = meta["base_snapshot"]
        same_proof = (snapshots[base]["lb_score"] == lb and snapshots[base]["lb_sha256"] == current["lb_sha256"])
        if (prior / "REPORT.md").exists():
            if not decided:
                queue_native_report(prior, meta["attempt_id"])
            if same_proof:
                receipt = prior / "work/frontier.json"
                issue = json.loads(receipt.read_text()).get("issue") if receipt.is_file() else "missing receipt"
                if issue:
                    interrupted_runs += 1
                else:
                    done = True
        elif not decided:
            folder = prior
    if (done or interrupted_runs >= 2) and folder is None:
        return
    if folder is None:
        task = ("Screen the current and next two costs against the verified small-product read tiers "
                "and the shared-operand leaf conditions. Record eligible physical counts for the proof team.")
        folder = harness.allocate_attempt(argparse.Namespace(lane=LANE, slug="character_groups", task=task, campaign=campaign))
    meta = json.loads((folder / "meta.json").read_text())
    # An integration can land between the initial snapshot read and the frozen dispatch.
    frozen = snapshots.get(meta["base_snapshot"])
    if frozen is None:
        frozen = next(s for s in map(json.loads, harness.SNAPSHOTS_LOG.read_text().splitlines())
                      if s["snapshot_id"] == meta["base_snapshot"])
    lb, ub = frozen["lb_score"], frozen["ub_score"]
    harness.set_activity(folder, "WORKING", f"Testing the character constraints at costs {lb} through {min(lb+2,ub-1)}.", [WORKER])
    work = folder / "work"
    deadline = time.monotonic() + min(timeout, max(0, campaign["deadline_epoch"]-time.time()))
    caps = []
    issue = ""
    cache = {}
    try:
        launcher = harness.SWARM_DIR / "scripts/extremal-scan"
        scanner, classifier = [
            subprocess.check_output([launcher, "--print-binary", kind], text=True,
                                    timeout=max(0.01, deadline-time.monotonic())).strip()
            for kind in ("joint-reserve", "leaf-capacity")]
        for cap in range(lb, min(lb+2, ub-1)+1):
            caps.append(measure(cap, scanner, classifier, cache, deadline))
    except (TimeoutError, subprocess.SubprocessError, OSError, ValueError, KeyError) as exc:
        issue = f"{type(exc).__name__}: {str(exc).splitlines()[0][:360]}"
    output = dict(snapshot=meta["base_snapshot"], lower_proof_sha256=frozen["lb_sha256"],
                  caps=caps, physical_groups_checked=len(cache), issue=issue)
    write_atomic(work / "frontier.json", json.dumps(output, indent=2) + "\n")
    counts = [f"At cost {c['cap']}, {c['surviving_rows']} of {c['initial_rows']} rows survive"
              if c["status"] == "complete" else f"At cost {c['cap']}, {c['initial_rows']} initial rows exceeded the enumeration budget"
              for c in caps]
    result = ". ".join(counts) or "No cap finished within this experiment."
    report = (f"RESULT       Certified interval {lb}–{ub}. {result.rstrip('.')}.\n"
              "CHANGE       Replayed the Rust small-product and leaf-capacity searches on this proof's frontier.\n"
              f"CHECKS       A count pass and an enumeration pass agreed for each completed cap. Checked {len(cache)} distinct physical groups.\n"
              f"DID NOT WORK {issue or 'Any surviving direction count remains open in this relaxation.'}\n"
              "RISKS        Numerical exclusions require a program-level proof before they can improve the certified score.\n"
              "NEXT LEVER   Inspect the surviving groups in work/frontier.json and derive a shared-program constraint.\n")
    write_atomic(work / "REPORT.md", report)
    write_atomic(folder / "REPORT.md", report)
    harness.set_activity(folder, "EVALUATING", result, [WORKER])
    print(f"{folder.name} | {result}", flush=True)
    queue_native_report(folder, meta["attempt_id"])


if __name__ == "__main__":
    campaign = harness.campaign_state()
    if campaign:
        lock = Path(os.environ["SUTRO_CAMPAIGN_STATE"]).with_name("native-frontier.lock")
        with lock.open("a") as stream:
            fcntl.flock(stream, fcntl.LOCK_EX)
            run(campaign, 45)
