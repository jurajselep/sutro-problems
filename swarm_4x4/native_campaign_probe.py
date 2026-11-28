#!/usr/bin/env python3
"""Run one single-core native schedule search while the campaign's AI workers wait."""

import argparse
from collections import Counter
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import harness

sys.path.insert(0, str(harness.REPO_ROOT))
from matmul import _parse, score_4x4

SOURCE = harness.ATTEMPTS_DIR / "attempt_0055_ub_temper_restart_certified_666/work/search.cpp"
WORKER = "Native fallback"
TASK = "Search a verified schedule at the frozen upper bound with a fresh single-core compound-move trajectory."


def compiled_engine(stop):
    compiler = shutil.which("g++")
    if not compiler:
        raise RuntimeError("g++ is unavailable for the native search")
    flags = ["-std=c++20", "-O3"]
    version = subprocess.check_output([compiler, "--version"], timeout=2)
    key = hashlib.sha256(SOURCE.read_bytes() + version + repr(flags).encode()).hexdigest()
    cache = Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache")) / "sutro-4x4/native-probe"
    cache.mkdir(parents=True, exist_ok=True)
    binary = cache / key
    if not binary.is_file():
        with tempfile.TemporaryDirectory(dir=cache) as scratch:
            built = Path(scratch) / "search"
            remaining = stop - time.time()
            if remaining <= 0:
                raise TimeoutError("Time window expired before compilation")
            subprocess.run(["timeout", "--kill-after=1s", f"{remaining:.3f}s",
                            compiler, *flags, str(SOURCE), "-o", str(built)], check=True)
            built.replace(binary)
    return binary


def engine_supports(ir):
    inputs, ops, outputs = _parse(ir)
    counts = [op for op, _ in ops]
    addresses = inputs + outputs + [addr for _, operands in ops for addr in operands]
    return (counts.count("mul") == 64 and counts.count("add") == 48
            and counts.count("copy") == len(ops) - 112 and len(ops) <= 160 and max(addresses) <= 60)


def choose_start(control, baseline):
    """Rotate native trajectories through distinct, gate-scored ties at the incumbent cost."""
    used = Counter(p.read_bytes() for p in harness.ATTEMPTS_DIR.glob("attempt_*_ub_native_*/work/start.ir"))
    pool = {}
    for line in reversed(harness.ATTEMPTS_LOG.read_text().splitlines()):
        row = harness.decision_fields(line)
        if (row.get("decision") != "REJECT_NO_GAIN" or not row.get("lane", "").startswith("ub_")
                or row.get("ctrl") != str(baseline) or row.get("cand") != str(baseline)):
            continue
        folder = f"attempt_{row['attempt']}_{row['lane']}_{row['slug']}"
        path = harness.ATTEMPTS_DIR / folder / "candidate/best_4x4.ir"
        if path.is_file():
            pool.setdefault(path.read_bytes(), folder)
    pool.setdefault(control.read_bytes(), "frozen control")
    for ir in sorted(pool, key=lambda content: used[content]):
        try:
            program = ir.decode()
            if engine_supports(program) and score_4x4(program) == baseline:
                return ir, pool[ir]
        except ValueError:
            continue
    raise ValueError("No tied starting program fits the native engine's classical model")


def search(folder, stop, seed, mode):
    work = folder / "work"
    candidate = folder / "candidate/best_4x4.ir"
    baseline = score_4x4(candidate.read_text())
    start_ir, source = choose_start(candidate, baseline)
    start_file = work / "start.ir"
    start_file.write_bytes(start_ir)
    binary = compiled_engine(stop)
    # Leave enough time to collect the engine's final counters before the hard deadline.
    remaining = stop - time.time()
    if remaining <= 0.25:
        raise TimeoutError("Time window expired before the native search")
    prefix = work / "trajectory"
    log = work / "native.log"
    with log.open("w") as output:
        proc = subprocess.run([binary, start_file, str(seed), str(remaining - 0.2), prefix, str(mode)],
                              stdout=output, stderr=subprocess.STDOUT, timeout=remaining)
    if proc.returncode:
        raise RuntimeError(f"Native verifier or search returned exit {proc.returncode}. See work/native.log")
    raw = log.read_text()
    footer = re.search(r"^DONE seconds=([\d.e+-]+) checked=(\d+) valid=(\d+) ", raw, re.M)
    if not footer:
        raise RuntimeError("The native engine did not record a completed trajectory")
    elapsed, checked, valid = footer.groups()
    emitted = prefix.with_suffix(".ir")
    best = baseline
    if emitted.exists():
        best = score_4x4(emitted.read_text())
        if best < baseline:
            shutil.copyfile(emitted, candidate)
    return (f"Frozen program cost {baseline}. Best emitted program cost {best}." if emitted.exists()
            else f"Frozen program cost {baseline}. The trajectory emitted no changed program.",
            f"Starting from {source} at cost {baseline}, the native engine checked {checked} proposals "
            f"({valid} valid) in {elapsed} seconds. "
            + ("The canonical scorer checked the emitted program." if emitted.exists() else "The frozen program passed the canonical scorer."),
            f"Only this trajectory and mode were tested. Candidate score after selection is {min(best, baseline)}.")


def verification_backlog(state, folders, ledger):
    """Start native work when this wave's eight workers have handed off their reports."""
    first = state.get("active_first_id")
    if state.get("status") != "running" or state.get("active_kind") != "team" or first is None:
        return False
    decided = {int(aid) for aid in re.findall(r"\battempt=(\d+)\b", ledger)}
    handed_off = []
    for folder in folders:
        if int(folder.name.split("_")[1]) < first:
            continue
        try:
            meta = json.loads((folder / "meta.json").read_text())
        except (FileNotFoundError, json.JSONDecodeError):
            continue
        if meta.get("campaign_id") == state["id"] and meta.get("team_run"):
            aid = meta["attempt_id"]
            if aid not in decided and not (folder / "REPORT.md").is_file():
                return False
            handed_off.append(aid)
    return len(handed_off) == 8 and any(aid not in decided for aid in handed_off)


def queue_native_report(folder, aid):
    """Let the normal evaluator finish this report while the next trajectory can start."""
    unit = f"sutro-4x4-native-check-{aid}.service"
    current = subprocess.run(["systemctl", "--user", "show", unit, "-p", "ActiveState", "--value"],
                             capture_output=True, text=True, check=False)
    if current.stdout.strip() in {"active", "activating", "deactivating", "reloading"}:
        return
    if f" | attempt={aid:04d} |" in harness.ATTEMPTS_LOG.read_text():
        return
    subprocess.run(["systemd-run", "--user", "--collect", "--no-block", "--quiet", f"--unit={unit}",
                    f"--working-directory={harness.REPO_ROOT}",
                    f"--setenv=SUTRO_CAMPAIGN_STATE={os.environ['SUTRO_CAMPAIGN_STATE']}",
                    f"--setenv=PATH={os.environ['PATH']}", "-p", "Nice=10", "-p", "MemoryMax=1G",
                    sys.executable, str(harness.SWARM_DIR / "harness.py"), "evaluate", str(folder)],
                   check=True)


def run(seconds, during_verification=False):
    campaign = harness.campaign_state()
    if not campaign:
        raise ValueError("Set SUTRO_CAMPAIGN_STATE to the current campaign state file")
    start = time.time()
    stop = min(start + seconds, campaign["deadline_epoch"])
    if stop - start <= 0.25:
        return 0
    worker = "Native verification-window search" if during_verification else WORKER
    lane = "ub_native_verification" if during_verification else "ub_native_fallback"
    folder = None
    if during_verification:
        ledger = harness.ATTEMPTS_LOG.read_text()
        last = json.loads(harness.SNAPSHOTS_LOG.read_text().splitlines()[-1])
        if last["lb_score"] >= last["ub_score"]:
            return 0
        # Recover this auxiliary service's unfinished proposal before opening another.
        for prior in sorted(harness.ATTEMPTS_DIR.glob("attempt_*_ub_native_verification_*"), reverse=True):
            try:
                meta = json.loads((prior / "meta.json").read_text())
            except (FileNotFoundError, json.JSONDecodeError):
                continue
            if f" | attempt={meta['attempt_id']:04d} |" not in ledger:
                if (prior / "REPORT.md").is_file():
                    queue_native_report(prior, meta["attempt_id"])
                elif meta.get("campaign_id") == campaign["id"] and folder is None:
                    folder = prior
        if not verification_backlog(campaign, harness.ATTEMPTS_DIR.glob("attempt_*"), ledger):
            return 0
    if folder is None:
        args = argparse.Namespace(lane=lane, slug="compound_moves", task=TASK, campaign=campaign)
        folder = harness.allocate_attempt(args)
    aid = json.loads((folder / "meta.json").read_text())["attempt_id"]
    salt = int.from_bytes(hashlib.sha256(campaign["id"].encode()).digest()[:4], "big")
    seed = (salt << 32) + aid
    mode = aid % 4
    allowed = os.sched_getaffinity(0)
    cpu = min(allowed)
    action = f"Single-core native compound schedule search on CPU {cpu}, seed {seed}, mode {mode}."
    harness.set_activity(folder, "WORKING", action, [worker])
    code = 0
    try:
        os.sched_setaffinity(0, {cpu})
        result, checks, limits = search(folder, stop, seed, mode)
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        code = 1
        result = f"Native search could not complete. {str(exc).splitlines()[0][:300]}"
        checks = "No improving schedule was proposed."
        limits = result
    finally:
        os.sched_setaffinity(0, allowed)
    report = (f"RESULT       {result}\nCHANGE       {action}\nCHECKS       {checks}\n"
              f"DID NOT WORK {limits}\nRISKS        This search covers classical contractions inside a bounded neighborhood.\n"
              "NEXT LEVER   Vary the trajectory or change the arithmetic order and overlapping replica placement.\n")
    for path in (folder / "work/REPORT.md", folder / "REPORT.md"):
        path.write_text(report)
    print(f"{folder.name} | {result} {checks}", flush=True)
    harness.set_activity(folder, "EVALUATING", "Native work ended. Waiting for the independent evaluator.", [worker])
    if during_verification:
        queue_native_report(folder, aid)
        return code
    harness.cmd_evaluate(argparse.Namespace(attempt_dir=folder))
    # Harness rejections for a tied score are completed experiments. Surface a
    # verification error to the supervisor so it can apply operational backoff.
    row = next((line for line in reversed(harness.ATTEMPTS_LOG.read_text().splitlines())
                if f" | attempt={aid:04d} |" in line), "")
    decision = re.search(r"(?:^| \| )decision=([^ |]+)", row)
    if not decision or decision.group(1) not in {"KEEP", "REJECT_UNCHANGED", "REJECT_NO_GAIN"}:
        return 1
    return code


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seconds", type=int, required=True)
    parser.add_argument("--during-verification", action="store_true",
                        help="Use one spare core while the eight research reports are being checked.")
    args = parser.parse_args()
    if not 1 <= args.seconds <= 600:
        parser.error("--seconds must be between 1 and 600")
    sys.exit(run(args.seconds, during_verification=args.during_verification))
