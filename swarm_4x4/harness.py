#!/usr/bin/env python3
"""Agent Swarm Playbook Harness (`harness.py`).

Responsibilities (and ONLY responsibilities — zero AI judgment):
  1. `prepare <lane> <slug> --task "<one-lever task>"`:
     Creates isolated worker folder `attempts/attempt_<NNNN>_<lane>_<slug>/`
     with private copy of `BEST/` and `TASK_CONTEXT.md`.
  2. `evaluate <attempt_dir>`:
     - Verifies worker wrote `REPORT.md` (<= 40 lines, required keys).
     - Acquires exclusive machine lock `.eval.lock` (`fcntl.flock`).
     - Runs interleaved K=3 control vs candidate evaluations via `.locked_eval/evaluator.py`.
     - Enforces fixed Keep Rule:
         * `ub_*` lanes: candidate `ub_score < control ub_score` (all 3 copies beat all 3 controls,
           control variance == 0), then integrates into Lean `UpperBound.lean` and re-verifies `--mode full`.
         * `lb_*` lanes: candidate `lb_score > control lb_score` (all 3 copies beat all 3 controls,
           pure kernel axioms verified, `lb_score <= ub_score`), then integrates and re-verifies `--mode full`.
     - Appends immutable record to `ATTEMPTS.log`.
     - On KEEP: freezes snapshot in `snapshots/`, updates `BEST/` and `SNAPSHOTS.jsonl`,
       and commits to git.
  3. `selftest`:
     Executes Playbook Step 2 & Step 5 checklist verification:
       - Calibrates evaluator against `matmul.score_4x4` across all 10 repo IRs.
       - Measures A/A noise band across 6 paired runs.
       - Verifies rejection of deliberately broken UB and LB artifacts (`sorry`, `axiom`, `native_decide`, wrong IR, degree > 2, addr 0).
       - Verifies rejection of a no-op candidate under the Keep Rule.
"""
from __future__ import annotations

import argparse
from collections import Counter
import datetime as dt
import fcntl
import glob
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

SWARM_DIR = Path(__file__).resolve().parent
REPO_ROOT = SWARM_DIR.parent
PYTHON_BIN = SWARM_DIR / ".venv" / "bin" / "python"
EVALUATOR = SWARM_DIR / ".locked_eval" / "evaluator.py"
LOCK_FILE = SWARM_DIR / ".eval.lock"
BEST_DIR = SWARM_DIR / "BEST"
ATTEMPTS_DIR = SWARM_DIR / "attempts"
SNAPSHOTS_DIR = SWARM_DIR / "snapshots"
ATTEMPTS_LOG = SWARM_DIR / "ATTEMPTS.log"
SNAPSHOTS_LOG = SWARM_DIR / "SNAPSHOTS.jsonl"

REQUIRED_REPORT_KEYS = ("RESULT", "CHANGE", "CHECKS", "DID NOT WORK", "RISKS", "NEXT LEVER")


def utc_now() -> str:
    return dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


class ExperimentMemoryLimit(RuntimeError):
    pass


def run_experiment(role: str, memory: str, cmd: list[str], **options) -> subprocess.CompletedProcess:
    """Contain a supervised experiment and its descendants, including spawned Lean solvers."""
    if not (os.environ.get("SUTRO_CAMPAIGN_STATE") and os.environ.get("INVOCATION_ID")):
        return subprocess.run(cmd, **options)
    parent = "sutro-4x4-campaign.service"
    unit = f"sutro-4x4-{role}-{os.getpid()}-{time.monotonic_ns()}.scope"
    scoped = ["systemd-run", "--user", "--scope", "--quiet", f"--unit={unit}",
              "-p", f"MemoryMax={memory}", "-p", "MemorySwapMax=256M", "-p", "OOMPolicy=kill",
              "-p", f"BindsTo={parent}", "-p", f"After={parent}", "-p", f"PartOf={parent}", "--", *cmd]
    ctl = ["systemctl", "--user"]
    try:
        result = subprocess.run(scoped, **options)
    except subprocess.TimeoutExpired:
        subprocess.run([*ctl, "stop", unit], capture_output=True)
        subprocess.run([*ctl, "reset-failed", unit], capture_output=True)
        raise
    if result.returncode:
        # Failed scopes retain their result until reset; successful scopes unload automatically.
        state = subprocess.run([*ctl, "show", unit, "-p", "Result", "--value"], capture_output=True, text=True)
        if state.stdout.strip() == "oom-kill":
            subprocess.run([*ctl, "reset-failed", unit], capture_output=True)
            raise ExperimentMemoryLimit(f"{role} exceeded its {memory} memory limit. systemd recorded oom-kill.")
    return result


def run_eval(mode: str, ir_path: Path, lean_dir: Path) -> dict:
    cmd = [str(PYTHON_BIN), str(EVALUATOR), "--mode", mode,
           "--ir", str(ir_path), "--lean-dir", str(lean_dir)]
    with tempfile.TemporaryDirectory(prefix="sutro_gate_") as scratch:
        if shutil.which("bwrap"):
            cmd = ["bwrap", "--die-with-parent", "--unshare-pid", "--unshare-net",
                   "--ro-bind", "/", "/", "--dev", "/dev", "--proc", "/proc",
                   "--bind", scratch, scratch, "--setenv", "TMPDIR", scratch, "--", *cmd]
        proc = run_experiment("evaluator", "11G", cmd, capture_output=True, text=True, timeout=180)
    if proc.returncode != 0:
        raise RuntimeError((proc.stderr or proc.stdout or "Evaluator failed").strip()[-2000:])
    return json.loads(proc.stdout.strip().splitlines()[-1])


def next_attempt_id() -> int:
    ATTEMPTS_DIR.mkdir(parents=True, exist_ok=True)
    existing = sorted(ATTEMPTS_DIR.glob("attempt_*"))
    if not existing:
        return 1
    nums = []
    for p in existing:
        parts = p.name.split("_")
        if len(parts) >= 2 and parts[1].isdigit():
            nums.append(int(parts[1]))
    return (max(nums) + 1) if nums else 1


def tail_lane_attempts(lane: str, n: int = 50) -> str:
    if not ATTEMPTS_LOG.exists():
        return "(no prior attempts recorded)"
    lines = [
        ln
        for ln in ATTEMPTS_LOG.read_text(encoding="utf-8").splitlines()
        if f"lane={lane} " in ln or lane == "all"
    ]
    return "\n".join(lines[-n:]) if lines else "(no prior attempts in this lane)"


def campaign_state() -> dict | None:
    state_path = os.environ.get("SUTRO_CAMPAIGN_STATE")
    if not state_path:
        return None
    state = json.loads(Path(state_path).read_text(encoding="utf-8"))
    if not isinstance(state.get("id"), str) or not state["id"] or not (
        0 < state["start_epoch"] < state["deadline_epoch"] < float("inf")
    ):
        raise ValueError("Campaign state requires an id and an increasing start_epoch and deadline_epoch")
    return state


def decision_fields(line: str) -> dict:
    # Only the evaluator's fields describe a decision. A worker's free-text note may contain pipes.
    header = line.partition(" | note=")[0].partition(" | reason=")[0]
    return dict(part.strip().split("=", 1) for part in header.split(" | ")[1:] if "=" in part)


def open_claim(folder: Path) -> dict:
    note = folder / "work" / "APPROACH.md"
    if not note.is_file() or note.is_symlink():
        return {}
    with note.open("rb") as f:
        raw = f.read(8192).decode("utf-8", "replace")
    claim = {}
    for field, limit in (("title", 180), ("mechanism", 700)):
        match = re.search(rf"^{field.upper()}\b[ :\t]*(.+)$", raw, re.M)
        if match and match[1].strip():
            claim[field] = match[1].strip()[:limit]
    return claim


def method_report(record: dict) -> tuple[str, str]:
    """Read bounded worker-authored notes; evaluator decisions come from the ledger."""
    folder = record["folder"]
    title = record["title"]
    path = folder / "REPORT.md"
    details = []
    if path.is_file():
        with path.open("rb") as f:
            raw = f.read(32000).decode("utf-8", "replace")
        for label in ("RESULT", "DID NOT WORK", "NEXT LEVER"):
            line = re.search(rf"^{label}\b[ :\t]*(.*)$", raw, re.M)
            if line:
                details.append(f"{label} {line[1].strip()[:350]}")
    if record.get("mechanism"):
        details.insert(0, f"MECHANISM {record['mechanism']}")
    return title, f"#{record['aid']} {title} ({record['decision']}) — {path}\n" + "\n".join(details)


def choose_approach(lane: str, base_id: str | None, attempt_id: int) -> tuple[dict, str]:
    """Select, revisit or open a method using the lane's independently decided experiments."""
    cards = json.loads((SWARM_DIR / "approaches.json").read_text(encoding="utf-8"))[lane]
    by_id = {card["id"]: card for card in cards}
    if len(by_id) != len(cards) or len(cards) < 2:
        raise ValueError(f"Expected multiple distinct registered approaches for {lane}")

    # A cheaper program leaves the existing lower-bound proof and its failed probes intact.
    metric = "lb_score" if lane.startswith("lb_") else "ub_score"
    snapshots = map(json.loads, SNAPSHOTS_LOG.read_text().splitlines()) if SNAPSHOTS_LOG.is_file() else []
    scores = {snap["snapshot_id"]: snap[metric] for snap in snapshots}
    bound = scores.get(base_id, base_id)
    methods = {}
    for path in ATTEMPTS_DIR.glob(f"attempt_*_{lane}_*/meta.json"):
        try:
            meta = json.loads(path.read_text(encoding="utf-8"))
        except (FileNotFoundError, json.JSONDecodeError):
            continue
        method = meta.get("approach_id") or ""
        if meta.get("lane") == lane and (method in by_id or method.startswith("open_")):
            base = meta.get("base_snapshot")
            methods[meta["attempt_id"]] = dict(method=method, title=meta.get("approach_title", method),
                mechanism=meta.get("approach_mechanism", ""), folder=path.parent,
                base=scores.get(base, base), task=meta.get("task", ""),
                joined_peers=bool(meta.get("approach_peer_ties")))

    decisions = {}
    if ATTEMPTS_LOG.is_file():
        for line in ATTEMPTS_LOG.read_text(encoding="utf-8").splitlines():
            if f" | lane={lane} | " in line:
                row = decision_fields(line)
                if row.get("attempt", "").isdigit() and row.get("decision"):
                    decisions[int(row["attempt"])] = row
    records = [dict(methods[aid], aid=aid, decision=row["decision"], blocker=row.get("blocker_kind"))
               for aid, row in decisions.items() if aid in methods]
    if not records:
        before = f" Attempt {next(reversed(decisions))} has no registered method." if decisions else ""
        return dict(cards[0], consider_peer_ties=True), f"First registered approach for this lane.{before}"

    last = records[-1]
    previous = last["method"]
    if last["blocker"] in ("capacity", "auth"):
        card = dict(by_id.get(previous) or dict(id=previous, title=method_report(last)[0],
                                                task=last["task"], mechanism=last["mechanism"]))
        card["memory"] = f"Read the interrupted research assignment in {last['folder']}/TASK_CONTEXT.md."
        return card, f"Retry {previous} after the {last['blocker']} interruption in attempt {last['aid']}."

    scored_decisions = {"KEEP", "REJECT_NO_GAIN", "REJECT_UNCHANGED", "REJECT_INTEGRATION", "REJECT_GATE"}
    scored = [r for r in records if r["decision"] in scored_decisions]
    same_bound = [r for r in scored if r["base"] == bound]
    exhausted = {}
    past_open = {}
    for r in records:
        is_open = r["method"].startswith("open_")
        if r["blocker"] in ("capacity", "auth") or r["decision"] == "CAMPAIGN_EXPIRED":
            continue
        if is_open:
            past_open[r["method"]] = r
        elif (r["base"] == bound and r["decision"] in scored_decisions - {"KEEP"}
              and (r["folder"] / "REPORT.md").is_file()):
            exhausted[r["method"]] = r

    # A KEEP gets a follow-up at the new incumbent. Name the original worker proposal
    # again for an open discovery so the follow-up tests an identifiable mechanism.
    if last["decision"] == "KEEP":
        if previous in by_id:
            card = by_id[previous]
        else:
            title, report = method_report(last)
            card = dict(id=previous, title=title, task=f"Follow up the accepted open method {title}. "
                        "Read its original mechanism and evaluate one extension on the new control.",
                        mechanism=last["mechanism"], memory=report)
        return card, f"Extend the improvement accepted in attempt {last['aid']} using {previous}."

    if exhausted.keys() >= by_id.keys():
        selection = dict(id=f"open_{lane}_{attempt_id:04d}", title=f"Open research in {lane.replace('_', ' ')}",
            task="Propose and test one mathematical mechanism outside this lane's exhausted methods. "
                 "Check the current snapshot's questions in BETS.md and the experimental evidence below. "
                 "Use a measured open case that fits your lane, or identify a different one. Consult PRIOR_ART.md "
                 "if a related result could supply the mechanism. Before the probe, write work/APPROACH.md "
                 "with TITLE and MECHANISM lines identifying a specific hypothesis and how it differs from "
                 "each relevant prior approach. State a cheap test that can refute it, run it, and report a "
                 "concrete result and NEXT LEVER. A seed or parameter change alone repeats the same mechanism.")
        selection["memory"] = "Completed methods on this bound:\n" + "\n".join(method_report(exhausted[m])[1] for m in by_id)
        # Alternate new hypotheses with fresh peer evidence when the integrator has both.
        selection["consider_peer_ties"] = previous.startswith("open_")
        reason = f"All {len(cards)} registered methods have been tested at {metric} {bound}. Try a new hypothesis."
    else:
        candidates = [c for c in cards if c["id"] != previous]
        counts = Counter(r["method"] for r in scored)
        on_bound = Counter(r["method"] for r in same_bound)
        selected = min(candidates, key=lambda c: (c["id"] in exhausted, on_bound[c["id"]], counts[c["id"]]))
        integration_due = (lane == "lb_minimizers" and previous != "same_trace_join"
                           and len(scored) >= 3 and all(r["method"] != "same_trace_join" for r in scored[-3:]))
        if integration_due:
            selected = by_id["same_trace_join"]
        selection = dict(selected)
        selection["consider_peer_ties"] = not last["joined_peers"]
        method = selection["id"]
        reason = (f"Attempt {last['aid']} used {previous} and ended {last['decision']}. "
                  f"Switch to {method}, tried {on_bound[method]} times at {metric} {bound} "
                  f"and {counts[method]} times across decided experiments.")
        if integration_due:
            reason += " Three decided probes have elapsed since the last cross-lane integration scan."
        prior = next((r for r in reversed(scored) if r["method"] == method), None)
        if prior:
            selection["memory"] = ("Previous experiment using this method. Change the mathematical case, lemma, "
                                   "or search neighborhood; identify the difference in your report.\n" + method_report(prior)[1])
    if past_open:
        prior_reports = []
        if len(past_open) > 12:
            prior_reports.append(f"See ATTEMPTS.log for the full history of {lane} open proposals.")
        recent = list(past_open.values())[-12:]
        for i, r in enumerate(recent):
            title, report = method_report(r)
            next_step = next((ln for ln in report.splitlines() if ln.startswith("NEXT LEVER")), "NEXT LEVER unrecorded")
            prior_reports.append(f"#{r['aid']} {title} ({r['decision']}). {next_step}. {r['folder']}/REPORT.md")
            if i >= len(recent) - 3:
                prior_reports.extend(ln for ln in report.splitlines() if ln.startswith(("MECHANISM ", "RESULT ")))
        selection["memory"] = selection.get("memory", "") + "\nEarlier open proposals:\n" + "\n".join(prior_reports)
    return selection, reason


def peer_proof_brief() -> str:
    """Locate independently scored source changes from different lanes sharing a frozen control."""
    peers = {}
    if ATTEMPTS_LOG.exists():
        for line in reversed(ATTEMPTS_LOG.read_text(encoding="utf-8").splitlines()[-96:]):
            row = decision_fields(line)
            lane = row.get("lane", "")
            if not lane.startswith("lb_") or lane == "lb_minimizers" or row.get("decision") not in ("KEEP", "REJECT_NO_GAIN"):
                continue
            if not row.get("attempt", "").isdigit():
                continue
            folder = next(ATTEMPTS_DIR.glob(f"attempt_{int(row['attempt']):04d}_{lane}_*"), None)
            if not folder or not (folder / "REPORT.md").is_file() or not (folder / "meta.json").is_file():
                continue
            try:
                meta = json.loads((folder / "meta.json").read_text())
            except (FileNotFoundError, json.JSONDecodeError):
                continue
            base = meta.get("base_snapshot")
            if not base or not row.get("cand", "").isdigit():
                continue
            score = int(row["cand"])
            if lane in peers.get(base, {}) and score <= peers[base][lane][0]:
                continue
            root = folder / "candidate/lean/Matmul4x4"
            old = SNAPSHOTS_DIR / base / "lean/Matmul4x4"
            if not root.is_dir() or not old.is_dir():
                continue
            changed = []
            for rel in sorted({p.relative_to(base_dir) for base_dir in (old, root) for p in base_dir.rglob("*.lean")}):
                current, parent = root / rel, old / rel
                if not current.is_file() or not parent.is_file() or current.read_bytes() != parent.read_bytes():
                    changed.append(str(rel))
            if changed:
                report = folder / "REPORT.md"
                result = next((ln for ln in report.read_text(errors="replace").splitlines() if ln.startswith("RESULT")), "")
                description = (f"Attempt {row['attempt']} ({lane}, {row['decision']}, candidate {score}). {result[:380]}\n"
                               f"Read {report.relative_to(SWARM_DIR)}. Source changes relative to the base: {', '.join(changed)}.")
                peers.setdefault(base, {})[lane] = (score, description)
    if not peers:
        return "\nNo independently scored peer source changes were found for comparison.\n"
    base = max(peers, key=lambda name: (min(2, len(peers[name])), max(r[0] for r in peers[name].values())))
    best = sorted(peers[base].values(), key=lambda item: item[0], reverse=True)[:4]
    return (f"\n## Peer proof sources\nShared frozen base: snapshots/{base}/lean/Matmul4x4.\n" +
            "\n".join(description for _, description in best) + "\n")


def fresh_peer_ties(snapshot: dict) -> list[dict]:
    """Find verified ties whose distinct proof sources have not been assigned to an integrator."""
    def sources(tree: Path) -> dict:
        return {p.relative_to(tree): p.read_bytes() for p in tree.rglob("*.lean") if p.is_file()}

    bound = str(snapshot["lb_score"])
    consumed_ids = set()
    signatures = set()
    for path in ATTEMPTS_DIR.glob("attempt_*_lb_minimizers_*/meta.json"):
        for peer in json.loads(path.read_text()).get("approach_peer_ties", []):
            consumed_ids.add(peer["attempt_id"])
            signatures.add(peer["source_sha256"])
    peers = []
    incumbent = None
    for line in reversed(ATTEMPTS_LOG.read_text().splitlines() if ATTEMPTS_LOG.exists() else []):
        row = decision_fields(line)
        lane = row.get("lane", "")
        if (not lane.startswith("lb_") or lane == "lb_minimizers" or row.get("decision") != "REJECT_NO_GAIN"
                or row.get("cand") != bound or row.get("ctrl") != bound or not row.get("attempt", "").isdigit()):
            continue
        aid = int(row["attempt"])
        if aid in consumed_ids:
            continue
        folder = next(ATTEMPTS_DIR.glob(f"attempt_{aid:04d}_{lane}_*"), None)
        if not folder or not (folder / "meta.json").is_file() or not (folder / "REPORT.md").is_file():
            continue
        base = json.loads((folder / "meta.json").read_text()).get("base_snapshot")
        root = folder / "candidate/lean/Matmul4x4"
        old = SNAPSHOTS_DIR / (base or "") / "lean/Matmul4x4"
        if not base or not root.is_dir() or not old.is_dir():
            continue
        if incumbent is None:
            incumbent = sources(SNAPSHOTS_DIR / snapshot["snapshot_id"] / "lean/Matmul4x4")
        current = sources(root)
        baseline = sources(old)
        files = sorted(str(p) for p in current.keys() | baseline.keys() if current.get(p) != baseline.get(p))
        if not files or current == incumbent:
            continue
        digest = hashlib.sha256()
        for path, content in sorted(current.items()):
            digest.update(str(path).encode() + b"\0" + hashlib.sha256(content).digest())
        signature = digest.hexdigest()
        if signature not in signatures:
            signatures.add(signature)
            peers.append(dict(attempt_id=aid, source_sha256=signature, base_snapshot=base, changed_files=files,
                              report=str((folder / "REPORT.md").relative_to(SWARM_DIR))))
    return peers


def campaign_brief(lane: str, snapshot: dict | None, campaign: dict, attempt_id: int) -> str:
    deadline = dt.datetime.fromtimestamp(campaign["deadline_epoch"], dt.timezone.utc).isoformat()
    lines = ["", "## Ongoing campaign", f"Campaign {campaign['id']} ends at {deadline}."]
    if snapshot:
        lines.append(f"At dispatch the certified interval was [{snapshot['lb_score']}, {snapshot['ub_score']}]. "
                     f"Latest KEEP was attempt {snapshot['attempt_id']} in {snapshot['lane']} "
                     f"at frozen snapshot {snapshot['snapshot_id']}.")
        prior = next(ATTEMPTS_DIR.glob(f"attempt_{snapshot['attempt_id']:04d}_{snapshot['lane']}_*/REPORT.md"), None)
        if prior:
            lines.append(f"Read the accepted contribution in {prior.relative_to(SWARM_DIR)}.")
    lines.append(f"Use {attempt_id} as a distinct seed for stochastic probes. For proofs or deterministic "
                 "enumeration, choose one distinct constraint, structural case or unsupported proof step. "
                 "Use earlier NEXT LEVER suggestions when they support the assigned method. "
                 "Run a cheap probe first. Explain how this attempt differs from earlier experiments.")
    lines.append("Report unique candidate screens per elapsed second, full checks and elapsed time "
                 "separately. Identify repeated trajectory steps, cache hits and setup costs when measured.")
    if lane.startswith("lb_"):
        lines.append("Prefer a compact theorem or shared certificate interpreter that excludes a class at once. "
                     "For an equally strong or stronger verified proof, measure transitive lines and XZ bytes "
                     "with scripts/proof_footprint.py, and time the clean locked check. Compare with the measured "
                     "proofs in PROOF_FRONTIER.json when applicable. Preserve verified "
                     "equal-bound alternatives in the attempt so they can be reused independently of score promotion.")
    else:
        lines.append("Prioritize construction families that change the complete program. A fast neighborhood "
                     "search can optimize their physical layouts. Check finalists with the canonical symbolic scorer.")
    history = tail_lane_attempts(lane).splitlines()
    reports = 0
    for entry in reversed(history):
        match = re.search(r"\battempt=(\d+) \|.*?\bdecision=([^ |]+)", entry)
        if not match:
            continue
        number, decision = match.groups()
        previous = next(ATTEMPTS_DIR.glob(f"attempt_{int(number):04d}_{lane}_*/REPORT.md"), None)
        if not previous:
            continue
        lines.append(f"\nAttempt {number}, harness decision {decision}, report {previous.relative_to(SWARM_DIR)}")
        report = previous.read_text(encoding="utf-8", errors="replace")
        for label in ("RESULT", "DID NOT WORK", "NEXT LEVER"):
            row = re.search(rf"^{label}\b[ :\t]*(.*)$", report, re.MULTILINE)
            if row:
                lines.append(f"{label} {row.group(1)[:900]}")
        reports += 1
        if reports == 3:
            break
    return "\n".join(lines) + "\n"


def codex_blocker(log_path: Path, returncode: int) -> tuple[str, str] | None:
    if returncode in (0, 124, 137, -9):
        return None
    # Codex execution errors are terminal diagnostics. Restrict inspection to
    # the tail and return fixed text so account details stay in the local log.
    with log_path.open("rb") as stream:
        stream.seek(max(0, log_path.stat().st_size - 8192))
        lines = stream.read().decode("utf-8", errors="replace").splitlines()
    errors = "\n".join(line.lower() for line in lines[-12:] if re.match(r"^(error:|error )", line, re.I))
    if re.search(r"usage[_ ]limit|rate[_ -]limit|too many requests|quota exceeded|insufficient_quota|"
                 r"model.{0,50}(?:at capacity|overloaded)|unexpected status 429", errors):
        return "capacity", "Codex reported a usage or service-capacity limit."
    if re.search(r"unauthorized|unexpected status 401|refresh token|invalid[_ ]api[_ ]key|"
                 r"authentication (?:failed|required)|please (?:log|sign) in", errors):
        return "auth", "Codex authentication failed."
    return None


def cmd_prepare(args: argparse.Namespace) -> None:
    print(allocate_attempt(args))


def allocate_attempt(args: argparse.Namespace) -> Path:
    if not re.fullmatch(r"(lb|ub)_[a-z0-9_]+", args.lane) or not re.fullmatch(r"[a-z0-9_]+", args.slug):
        raise ValueError("Use lowercase letters, digits and underscores for lane and slug")
    ATTEMPTS_DIR.mkdir(parents=True, exist_ok=True)
    allocation = os.open(ATTEMPTS_DIR, os.O_RDONLY | os.O_DIRECTORY)
    try:
        fcntl.flock(allocation, fcntl.LOCK_EX)
        if SNAPSHOTS_LOG.is_file() and SNAPSHOTS_LOG.stat().st_size:
            return prepare_attempt(args)
        with open(LOCK_FILE, "a+") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            return prepare_attempt(args)
    finally:
        os.close(allocation)


def prepare_attempt(args: argparse.Namespace) -> Path:
    aid = next_attempt_id()
    history = SNAPSHOTS_LOG.read_text().splitlines() if SNAPSHOTS_LOG.is_file() else []
    snapshot = json.loads(history[-1]) if history else None
    base_snapshot = snapshot["snapshot_id"] if snapshot else None
    # A published ledger row names a fully written immutable directory. Workers
    # can copy it while verification of another proposal is in progress.
    base = SNAPSHOTS_DIR / base_snapshot if base_snapshot else BEST_DIR
    folder = ATTEMPTS_DIR / f"attempt_{aid:04d}_{args.lane}_{args.slug}"
    cand = folder / "candidate"
    work = folder / "work"
    cand.mkdir(parents=True, exist_ok=False)
    work.mkdir(parents=True, exist_ok=False)

    shutil.copy2(base / "best_4x4.ir", cand / "best_4x4.ir")
    shutil.copytree(base / "lean", cand / "lean")

    campaign = getattr(args, "campaign", None)
    task = args.task
    approach_meta = {}
    method_brief = ""
    if getattr(args, "team_run", None):
        approach, reason = choose_approach(args.lane, base_snapshot, aid)
        if snapshot and args.lane == "lb_minimizers" and approach.get("consider_peer_ties"):
            ties = fresh_peer_ties(snapshot)
            if ties:
                cards = json.loads((SWARM_DIR / "approaches.json").read_text())[args.lane]
                _, marker, earlier_open = approach.get("memory", "").partition("Earlier open proposals:\n")
                approach = dict(next(c for c in cards if c["id"] == "same_trace_join"))
                approach_meta["approach_peer_ties"] = ties
                reason = (f"Peer proof sources independently tied the current lower bound {snapshot['lb_score']}. "
                          f"Compare their constraints against frozen incumbent {base_snapshot}.")
                approach["memory"] = "\n".join(
                    f"Attempt #{p['attempt_id']} • {p['report']} • base {p['base_snapshot']} • "
                    f"changed sources {', '.join(p['changed_files'])}" for p in ties)
                if marker:
                    approach["memory"] += "\n" + marker + earlier_open
        task = approach["task"]
        approach_meta.update(approach_id=approach["id"], approach_title=approach["title"], pivot_reason=reason)
        if approach.get("mechanism"):
            approach_meta["approach_mechanism"] = approach["mechanism"]
        method_brief = (f"\n## Selected approach\n{approach['title']} (`{approach['id']}`)\n\n"
                        f"Selection reason — {reason}\n")
        if approach.get("memory"):
            method_brief += "\n" + approach["memory"] + "\n"
        if approach["id"] == "same_trace_join":
            method_brief += peer_proof_brief()
        if args.lane == "lb_minimizers" and (SWARM_DIR / "scripts/joint_reserve.rs").is_file():
            cap = snapshot["lb_score"] if snapshot else 443
            proofs = base / "lean/Matmul4x4/Proofs"
            frontier = "--rounded-covers"
            if (proofs / "NearTierCovers.lean").is_file():
                frontier = "--frequent-surplus"
            elif (proofs / "StrictTierCovers.lean").is_file():
                frontier = "--strict-incidence"
            method_brief += (f"\nFrom swarm_4x4, `scripts/extremal-scan joint-reserve count {cap} {frontier}` "
                             "counts the 14-counter tuples under the selected operand and read-tier constraints. "
                             "Use cases for a small result. Include any newer proved cuts in your probe.\n")

    if args.lane.startswith("lb_") and snapshot:
        for native in sorted(ATTEMPTS_DIR.glob("attempt_*_lb_native_frontier_*"), reverse=True):
            data = native / "work/frontier.json"
            if not data.is_file():
                continue
            observed = json.loads(data.read_text())
            if observed.get("lower_proof_sha256") == snapshot["lb_sha256"] and any(
                cap["cap"] == snapshot["lb_score"] for cap in observed["caps"]
            ):
                method_brief += (f"\nThe latest native lower-bound experiment for this proof is {data}. "
                                 "Its surviving direction counts are hypotheses for the next proof.\n")
                break

    ctx = f"""# Attempt {aid:04d} — Lane `{args.lane}` (`{args.slug}`)

- **Created:** {utc_now()}
- **Base snapshot:** {base_snapshot or "initial baseline"}
- **Attempt Folder (WRITE ONLY HERE):** `{folder}`
- **Candidate IR:** `{cand / 'best_4x4.ir'}`
- **Candidate Lean Dir:** `{cand / 'lean'}`
- **Scratch/Solver Dir:** `{work}`

## Assigned Single-Lever Task
{task}
{method_brief}
## Shared Memory Files to Read First
1. `{SWARM_DIR / 'CONTRACT.md'}`
2. `{SWARM_DIR / 'BRIEF.md'}`
3. `{SWARM_DIR / 'GAPS.md'}`
4. `{SWARM_DIR / 'BETS.md'}`
5. `{SWARM_DIR / 'DEAD_ENDS.md'}`
6. `{SWARM_DIR / 'PRIOR_ART.md'}`

## Last 50 Attempts in Lane `{args.lane}`
```text
{tail_lane_attempts(args.lane, 50)}
```
"""
    if campaign:
        ctx += campaign_brief(args.lane, snapshot, campaign, aid)
    (folder / "TASK_CONTEXT.md").write_text(ctx, encoding="utf-8")
    meta = {
        "attempt_id": aid,
        "lane": args.lane,
        "slug": args.slug,
        "task": task,
        **approach_meta,
        "base_snapshot": base_snapshot,
        "created_at": utc_now(),
    }
    if campaign:
        meta["campaign_id"] = campaign["id"]
    if getattr(args, "team_run", None):
        meta.update(team_run=args.team_run, team_parallelism=args.team_parallelism, role=args.role)
    (folder / "meta.json").write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
    return folder


def set_activity(folder: Path, stage: str, detail: str, workers: list[str] | None = None) -> None:
    with (folder / "meta.json").open() as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        activity_path = folder / "activity.json"
        previous = json.loads(activity_path.read_text()) if activity_path.exists() else {}
        assigned = list(dict.fromkeys(previous.get("workers", []) + (workers or [])))
        events = previous.get("events", [])
        timestamp = utc_now()
        events.append({"at": timestamp, "stage": stage, "workers": workers or [], "action": detail})
        with tempfile.NamedTemporaryFile(mode="w", dir=folder, delete=False) as tmp:
            json.dump({"updated_at": timestamp, "stage": stage, "detail": detail,
                       "workers": assigned, "events": events}, tmp)
            tmp.write("\n")
        os.replace(tmp.name, activity_path)


def cmd_run_lane(args: argparse.Namespace) -> int:
    """Run a bounded series of fresh local workers. Only the evaluator can promote."""
    if args.attempts < 1 or not 1 <= args.minutes <= 10:
        raise ValueError("A lane needs a positive attempt count and 1 to 10 minutes per worker")
    for tool in ("codex", "bwrap", "timeout"):
        if not shutil.which(tool):
            raise RuntimeError(f"Missing worker dependency: {tool}")
    args.campaign = campaign_state()
    deadline = args.campaign["deadline_epoch"] if args.campaign else float("inf")
    for _ in range(args.attempts):
        if time.time() >= deadline:
            print("Campaign deadline reached before dispatch.", flush=True)
            break
        folder = allocate_attempt(args)
        work = folder / "work"
        print(folder, flush=True)
        assignment = json.loads((folder / "meta.json").read_text())["task"]
        set_activity(folder, "WORKING", assignment, [getattr(args, "role", "Codex worker")])
        prompt = (
            f"Read TASK_CONTEXT.md and its shared files. Your one lever is: {assignment}\n"
            f"Your working budget is {args.minutes} minutes. Use local command-line tools and the cached Lean "
            "modules. Write proposals only to candidate/ and scratch files to work/. "
            "As soon as you have a first result, write work/REPORT.md using all six keys in BRIEF.md, "
            "then update it as time permits. The harness imports the report and decides the score. "
            "Use a new implementation or experiment on each retry. No public submission."
        )
        campaign_bind = []
        if args.campaign:
            state_dir = str(Path(os.environ["SUTRO_CAMPAIGN_STATE"]).resolve().parent)
            campaign_bind = ["--ro-bind", state_dir, state_dir]
        cmd = [
            "bwrap", "--die-with-parent",
            "--unshare-pid", "--bind", "/", "/", "--dev", "/dev", "--proc", "/proc",
            "--ro-bind", str(REPO_ROOT), str(REPO_ROOT),
            "--bind", str(folder), str(folder), *campaign_bind,
            *[arg for name in ("meta.json", "TASK_CONTEXT.md", "activity.json", "worker.log")
              for arg in ("--ro-bind", str(folder / name), str(folder / name))],
            "--chdir", str(folder), "--", "codex", "-a", "never", "exec", "--ephemeral",
            "--ignore-rules", "--ignore-user-config", "--sandbox", "workspace-write",
            "--skip-git-repo-check", "-C", str(folder), prompt,
        ]
        env = os.environ.copy()
        if getattr(args, "cpus", None):
            cpu_list = ",".join(str(cpu) for cpu in args.cpus)
            cmd = ["taskset", "--cpu-list", cpu_list, *cmd]
            scratch = work / "tmp"
            scratch.mkdir()
            env["TMPDIR"] = str(scratch)
            for name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "RAYON_NUM_THREADS", "LEAN_NUM_THREADS"):
                env[name] = str(len(args.cpus))
        env.pop("SUTRO_CAMPAIGN_STATE", None)
        # The runner owns this log, separate from mutable worker reports.
        with (folder / "worker.log").open("w") as log:
            remaining = deadline - time.time()
            timeout_command = ["timeout", "--kill-after=5s", f"{args.minutes}m"]
            if remaining <= args.minutes * 60 + 5:
                # A shortening deadline also caps the grace period. No new
                # process is started if preparation used up the last second.
                seconds = max(0.001, min(args.minutes * 60, remaining - 0.1))
                timeout_command = ["timeout", "--signal=KILL", f"{seconds:.3f}s"]
            aid = folder.name.split("_")[1]
            blocker = None
            try:
                returncode = (run_experiment(f"worker-{aid}", "5G", timeout_command + cmd,
                                             stdout=log, stderr=subprocess.STDOUT, env=env).returncode
                              if remaining >= 1 else None)
            except ExperimentMemoryLimit as exc:
                returncode = -9
                blocker = ("memory", str(exc))
                print(str(exc), file=log)
                set_activity(folder, "INTERRUPTED", str(exc))
        report = work / "REPORT.md"
        if report.is_symlink() or not report.is_file():
            if blocker is None and returncode is not None:
                blocker = codex_blocker(folder / "worker.log", returncode)
            detail = blocker[1] if blocker else f"Worker exited {returncode} without a report. See worker.log."
            decision = "WORKER_FAILED"
            expired = not blocker and (returncode is None or
                                       (returncode in (124, 137, -9) and time.time() >= deadline - 0.5))
            if expired:
                detail = "Campaign deadline reached before the worker delivered a report."
                decision = "CAMPAIGN_EXPIRED"
            kind = f"blocker_kind={blocker[0]} | " if blocker else ""
            set_activity(folder, "BLOCKED", detail)
            aid = json.loads((folder / "meta.json").read_text())["attempt_id"]
            with open(LOCK_FILE, "a+") as lock:
                fcntl.flock(lock, fcntl.LOCK_EX)
                record_attempt(f"{utc_now()} | attempt={aid:04d} | lane={args.lane} | slug={args.slug} | "
                               f"decision={decision} | {kind}reason={detail}", folder)
            print(detail, flush=True)
            return int(not expired)
        shutil.copyfile(report, folder / "REPORT.md")
        set_activity(folder, "EVALUATING", "Report received. Waiting for the evaluator lock.")
        cmd_evaluate(argparse.Namespace(attempt_dir=folder))
    return 0


def cmd_run_team(args: argparse.Namespace) -> int:
    """Start one bounded attempt per role, sharing the single evaluation queue."""
    roles = json.loads((SWARM_DIR / "team.json").read_text(encoding="utf-8"))
    if len(roles) != 8 or len({r["lane"] for r in roles}) != 8:
        raise ValueError("The team roster must have eight distinct lanes")
    if not shutil.which("taskset"):
        raise RuntimeError("The team runner needs taskset to cap worker CPU use")
    cpus = sorted(os.sched_getaffinity(0))
    width = max(1, min(2, len(cpus) // args.workers))
    team_run = dt.datetime.now(dt.timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")
    # Lock the stable directory inode for this checkout. Preparations and evaluations
    # use their own file lock, also shared with standalone run-lane processes.
    directory = os.open(SWARM_DIR, os.O_RDONLY | os.O_DIRECTORY)
    try:
        try:
            fcntl.flock(directory, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            print("A team run is already active for this checkout", file=sys.stderr)
            return 1
        # Populate the shared binary cache once, before entering worker sandboxes.
        if shutil.which("rustc"):
            subprocess.run([SWARM_DIR / "scripts" / "extremal-scan", "cases", "0"], check=True)
            subprocess.run([SWARM_DIR / "scripts" / "extremal-scan", "count", "0"],
                           stdout=subprocess.DEVNULL, check=True)
            if (SWARM_DIR / "scripts/joint_reserve.rs").is_file():
                subprocess.run([SWARM_DIR / "scripts/extremal-scan", "joint-reserve", "count", "0"],
                               stdout=subprocess.DEVNULL, check=True)
        print(f"Team {team_run}: {len(roles)} roles, up to {args.workers} active", flush=True)
        failed = False
        with ThreadPoolExecutor(max_workers=args.workers) as pool:
            jobs = {}
            for i, role in enumerate(roles):
                worker_cpus = [cpus[(i * width + j) % len(cpus)] for j in range(width)]
                worker = argparse.Namespace(**role, attempts=1, minutes=args.minutes, cpus=worker_cpus,
                                            team_run=team_run, team_parallelism=args.workers)
                jobs[pool.submit(cmd_run_lane, worker)] = role["role"]
            for job in as_completed(jobs):
                try:
                    if job.result() != 0:
                        failed = True
                except Exception as exc:
                    print(f"{jobs[job]} failed: {exc}", file=sys.stderr, flush=True)
                    failed = True
        return int(failed)
    finally:
        os.close(directory)


def validate_report(report_path: Path) -> str:
    if not report_path.exists():
        raise ValueError("Missing REPORT.md in attempt directory")
    lines = report_path.read_text(encoding="utf-8").splitlines()
    if len(lines) > 40:
        raise ValueError(f"REPORT.md exceeds 40-line cap ({len(lines)} lines)")
    text = "\n".join(lines)
    for k in REQUIRED_REPORT_KEYS:
        if k not in text:
            raise ValueError(f"REPORT.md missing required section '{k}'")
    for ln in lines:
        if ln.startswith("RESULT"):
            return ln.partition("RESULT")[2].strip(" :\t")[:160]
    return lines[0][:160]


def append_ledger(path: Path, line: str) -> None:
    """Publish a whole row to unlocked readers. The caller holds the evaluator lock."""
    with tempfile.TemporaryDirectory(dir=path.parent, prefix=".ledger-") as scratch:
        staged = Path(scratch) / path.name
        if path.exists():
            shutil.copy2(path, staged)
        with staged.open("a", encoding="utf-8") as out:
            out.write(line.rstrip("\n") + "\n")
            out.flush()
            os.fsync(out.fileno())
        os.replace(staged, path)


def record_attempt(line: str, folder: Path) -> None:
    meta_path = folder / "meta.json"
    meta = json.loads(meta_path.read_text())
    method = meta.get("approach_id", "")
    if method.startswith("open_"):
        claim = open_claim(folder)
        if claim:
            meta.update({f"approach_{key}": value for key, value in claim.items()})
            # Promote the bounded proposal description into the harness-owned record.
            with tempfile.TemporaryDirectory(dir=folder, prefix=".claim-") as staging:
                staged = Path(staging) / "meta.json"
                staged.write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
                os.replace(staged, meta_path)
        line = line.replace(" | decision=", f" | approach={method} | decision=", 1)
    append_ledger(ATTEMPTS_LOG, line)
    paths = [ATTEMPTS_LOG, SNAPSHOTS_LOG, meta_path, folder / "TASK_CONTEXT.md"]
    report = folder / "REPORT.md"
    if report.is_file():
        paths.append(report)
    if meta.get("campaign_id"):
        # Preserve the proposal and its named activity with the decision. Leave
        # private solver caches and the worker transcript out of the Git ledger.
        paths.append(folder / "activity.json")
        if meta["lane"] == "lb_native_frontier":
            paths.append(folder / "work/frontier.json")
        if meta["lane"].startswith("lb_"):
            modules = folder / "candidate" / "lean" / "Matmul4x4"
            paths.append(modules / "LowerBound.lean")
            paths.extend((modules / "Proofs").rglob("*.lean"))
        else:
            paths.append(folder / "candidate" / "best_4x4.ir")
    git_autocommit(f"swarm: record {folder.name} decision", [p for p in paths if p.exists()])


def beats_control(is_ub: bool, candidate: list[int], control: list[int]) -> bool:
    return max(candidate) < min(control) if is_ub else min(candidate) > max(control)


def artifact_contents(path: Path) -> dict[Path, bytes]:
    if path.is_file():
        return {Path("."): path.read_bytes()}
    if not path.is_dir():
        raise FileNotFoundError(path)
    return {p.relative_to(path): p.read_bytes() for p in path.rglob("*") if p.is_file()}


def unchanged_proposal(candidate: Path, control: Path, relative: str, history: list[dict],
                       base_id: str | None, side: str) -> str | None:
    """Identify a zero-change proposal. A match can only reject, never certify a score."""
    contents = artifact_contents(candidate)
    if contents == artifact_contents(control):
        return "current control"
    base = next((s for s in reversed(history) if s["snapshot_id"] == base_id), None)
    if not base or base["snapshot_id"] == history[-1]["snapshot_id"]:
        return None
    latest = history[-1]
    score = f"{side}_score"
    if base["evaluator_version"] != latest["evaluator_version"] or beats_control(
        side == "ub", [base[score]], [latest[score]]
    ):
        return None
    # A lower-bound module can import the generated upper-witness module. A changed
    # IR therefore changes an input to the Lean build even for identical proof files.
    if side == "lb" and latest["ir_sha256"] != base["ir_sha256"]:
        return None
    prior = SNAPSHOTS_DIR / base_id / relative
    if not prior.exists() or contents != artifact_contents(prior):
        return None
    # Check the historical tree and scoring sources against the snapshot commit before
    # treating an older dispatch as unchanged. An unavailable commit takes the normal path.
    project = SWARM_DIR / "lean_proj"
    watched = [prior, EVALUATOR, EVALUATOR.parent / "golden_hashes.json", REPO_ROOT / "matmul" / "__init__.py",
               REPO_ROOT / "matmul" / "matmul.py", SWARM_DIR / "scripts" / "ir_to_lean.py", project / "lean-toolchain",
               project / "lakefile.toml", project / "lakefile.lean", project / "lake-manifest.json",
               project / "Matmul4x4.lean", project / "Matmul4x4" / "Locked"]
    check = subprocess.run(["git", "diff", "--quiet", base["git_commit"], "--", *watched],
                           cwd=REPO_ROOT, capture_output=True)
    if check.returncode:
        return None
    extra = subprocess.run(["git", "ls-files", "--others", "-z", "--", *watched],
                           cwd=REPO_ROOT, capture_output=True)
    return base_id if extra.returncode == 0 and not extra.stdout else None


def git_autocommit(msg: str, paths: list[Path]) -> str:
    names = [str(p.relative_to(REPO_ROOT)) for p in paths]
    subprocess.run(["git", "add", "--", *names], cwd=REPO_ROOT, check=True)
    # A previously interrupted promotion may already have committed these blobs.
    staged = subprocess.run(["git", "diff", "--cached", "--quiet", "--", *names], cwd=REPO_ROOT)
    if staged.returncode == 1:
        subprocess.run(["git", "commit", "--only", "-m", msg, "--", *names],
                       cwd=REPO_ROOT, capture_output=True, text=True, check=True)
    else:
        staged.check_returncode()
    proc = subprocess.run(
        ["git", "rev-parse", "--short", "HEAD"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=True,
    )
    return proc.stdout.strip()


def cmd_evaluate(args: argparse.Namespace) -> None:
    folder = Path(args.attempt_dir).resolve()
    meta = json.loads((folder / "meta.json").read_text(encoding="utf-8"))
    lane = meta["lane"]
    aid = meta["attempt_id"]
    slug = meta["slug"]
    is_ub = lane.startswith("ub")
    is_lb = lane.startswith("lb")
    if not (is_ub or is_lb):
        raise ValueError(f"Lane '{lane}' must start with 'ub' or 'lb'")

    cand_ir = folder / "candidate" / "best_4x4.ir"
    cand_lean = folder / "candidate" / "lean"

    LOCK_FILE.touch(exist_ok=True)
    with open(LOCK_FILE, "r+", encoding="utf-8") as lk, tempfile.TemporaryDirectory(prefix="swarm_proposal_") as frozen:
        fcntl.flock(lk.fileno(), fcntl.LOCK_EX)
        history = [json.loads(line) for line in SNAPSHOTS_LOG.read_text().splitlines()] if SNAPSHOTS_LOG.exists() else []
        # A duplicate queue entry must not turn a promoted proposal into a no-gain result.
        previous = next((s for s in reversed(history) if s["attempt_id"] == aid), None)
        if previous is not None:
            lines = ATTEMPTS_LOG.read_text().splitlines() if ATTEMPTS_LOG.exists() else []
            if not any(f" | attempt={aid:04d} |" in row and f" | decision=KEEP | snapshot={previous['snapshot_id']} |" in row
                       for row in lines):
                side = "ub_score" if is_ub else "lb_score"
                index = history.index(previous)
                control = f"ctrl={history[index - 1][side]} | " if index else ""
                record_attempt(f"{previous['ts']} | attempt={aid:04d} | lane={lane} | slug={slug} | "
                               f"{control}cand={previous[side]} | eval=v{previous['evaluator_version']} | "
                               f"decision=KEEP | snapshot={previous['snapshot_id']} | "
                               f"bounds=[{previous['lb_score']}, {previous['ub_score']}] | "
                               "note=Restored from the published snapshot.", folder)
            print(json.dumps({"decision": "KEEP", "snapshot": previous, "already_recorded": True}))
            return
        incumbent = history[-1] if history else None
        control_dir = SNAPSHOTS_DIR / incumbent["snapshot_id"] if incumbent else BEST_DIR
        ctrl_ir = control_dir / "best_4x4.ir"
        ctrl_lean = control_dir / "lean"

        # 1. Check REPORT.md format
        try:
            summary = validate_report(folder / "REPORT.md")
        except Exception as e:
            line = f"{utc_now()} | attempt={aid:04d} | lane={lane} | slug={slug} | decision=REJECT_REPORT | reason={e}"
            record_attempt(line, folder)
            print(json.dumps({"decision": "REJECT", "reason": str(e)}))
            return

        mode = "ub" if is_ub else "lb"
        set_activity(folder, "EVALUATING", "Independent evaluator is comparing the candidate with the current snapshot.")
        ctrl_scores = []
        cand_scores = []

        # 2. Interleaved K copies (K=3 for fast UB, K=2 for LB Lean compilation; alternating order)
        K = 3 if is_ub else 2
        try:
            # Compare and integrate the same immutable proposal even if a worker resumes.
            if is_ub:
                cand_ir = Path(shutil.copy2(cand_ir, Path(frozen) / "candidate.ir"))
                cand_lean = ctrl_lean
            else:
                cand_lean = shutil.copytree(cand_lean, Path(frozen) / "lean")
                cand_ir = ctrl_ir
            match = unchanged_proposal(
                cand_ir if is_ub else cand_lean, ctrl_ir if is_ub else ctrl_lean,
                "best_4x4.ir" if is_ub else "lean", history, meta.get("base_snapshot"), mode,
            )
            for rep in range(0 if match else K):
                order = [("ctrl", ctrl_ir, ctrl_lean), ("cand", cand_ir, cand_lean)]
                if rep % 2 == 1:
                    order.reverse()
                for tag, ir_p, ln_p in order:
                    # One strictly worse pair makes a KEEP impossible. Keep every control
                    # check for drift and every candidate repeat for a tie or a possible KEEP.
                    if tag == "cand" and ctrl_scores and cand_scores and beats_control(
                        is_ub, ctrl_scores, cand_scores
                    ):
                        continue
                    res = run_eval(mode, ir_p, ln_p)
                    sc = res["ub"]["ub_score"] if is_ub else res["lb"]["lb_score"]
                    eval_ver = res["evaluator_version"]
                    if tag == "ctrl":
                        ctrl_scores.append(sc)
                    else:
                        cand_scores.append(sc)
        except Exception as e:
            reason = str(e).replace("\n", " ")[-500:]
            decision = "EVALUATOR_LIMIT" if isinstance(e, ExperimentMemoryLimit) else "REJECT_GATE"
            line = f"{utc_now()} | attempt={aid:04d} | lane={lane} | slug={slug} | decision={decision} | reason={reason}"
            record_attempt(line, folder)
            print(json.dumps({"decision": decision if decision == "EVALUATOR_LIMIT" else "REJECT", "reason": reason}))
            return

        if match:
            reason = f"Frozen {mode} proposal is byte-identical to {match}. Scoring skipped."
            record_attempt(f"{utc_now()} | attempt={aid:04d} | lane={lane} | slug={slug} | "
                           f"decision=REJECT_UNCHANGED | reason={reason}", folder)
            print(json.dumps({"decision": "REJECT_UNCHANGED", "reason": reason}))
            return

        # 3. Verify zero control drift (A/A band = 0)
        if len(set(ctrl_scores)) != 1:
            line = f"{utc_now()} | attempt={aid:04d} | lane={lane} | slug={slug} | decision=SUSPECT_CTRL_DRIFT | ctrl={ctrl_scores}"
            record_attempt(line, folder)
            print(json.dumps({"decision": "REJECT", "reason": "Control score drifted"}))
            return

        # 4. Keep Rule
        if not beats_control(is_ub, cand_scores, ctrl_scores):
            line = (
                f"{utc_now()} | attempt={aid:04d} | lane={lane} | slug={slug} | "
                f"ctrl={ctrl_scores[0]} | cand={cand_scores[0]} | eval=v{eval_ver} | "
                f"decision=REJECT_NO_GAIN | note={summary}"
            )
            record_attempt(line, folder)
            print(
                json.dumps(
                    {
                        "decision": "REJECT",
                        "ctrl": ctrl_scores[0],
                        "cand": cand_scores[0],
                        "reason": "Did not beat control under Keep Rule",
                    }
                )
            )
            return

        # 5. Integrator Full Verification (merge UB + LB and run --mode full)
        with tempfile.TemporaryDirectory(prefix="integrate_") as tmp:
            int_ir = Path(tmp) / "best_4x4.ir"
            int_lean = Path(tmp) / "lean"
            shutil.copy2(cand_ir if is_ub else ctrl_ir, int_ir)
            shutil.copytree(cand_lean if is_lb else ctrl_lean, int_lean)
            try:
                full_res = run_eval("full", int_ir, int_lean)
                measured = full_res["ub"]["ub_score"] if is_ub else full_res["lb"]["lb_score"]
                if measured != cand_scores[-1] or full_res["lb"]["ub_score"] != full_res["ub"]["ub_score"]:
                    raise ValueError("Snapshot score differs from its measured candidate or Lean witness")
                if incumbent:
                    other_side = "lb" if is_ub else "ub"
                    if full_res[other_side][f"{other_side}_score"] != incumbent[f"{other_side}_score"]:
                        raise ValueError(f"Integrated {other_side} differs from the latest certified snapshot")
            except Exception as e:
                reason = str(e).replace("\n", " ")[:240]
                decision = "EVALUATOR_LIMIT" if isinstance(e, ExperimentMemoryLimit) else "REJECT_INTEGRATION"
                line = (
                    f"{utc_now()} | attempt={aid:04d} | lane={lane} | slug={slug} | "
                    f"ctrl={ctrl_scores[0]} | cand={cand_scores[0]} | decision={decision} | reason={reason}"
                )
                record_attempt(line, folder)
                print(json.dumps({"decision": "REJECT", "reason": f"Integration failed: {reason}"}))
                return

            # Freeze snapshot & promote to BEST/
            SNAPSHOTS_DIR.mkdir(parents=True, exist_ok=True)
            ir_sha = full_res["ub"]["ir_sha256"]
            lb_sha = hashlib.sha256(
                (int_lean / "Matmul4x4" / "LowerBound.lean").read_bytes()
            ).hexdigest()
            snap_id = f"snap_{aid:04d}_{ir_sha[:8]}_{lb_sha[:8]}"
            snap_dir = SNAPSHOTS_DIR / snap_id
            if snap_dir.exists():
                # A process can stop after freezing the snapshot but before publishing its
                # ledger row. Only reuse a byte-identical tree after the full gate passes again.
                if artifact_contents(snap_dir) != artifact_contents(Path(tmp)):
                    raise RuntimeError(f"Frozen snapshot differs from verified proposal: {snap_id}")
            else:
                with tempfile.TemporaryDirectory(dir=SNAPSHOTS_DIR, prefix=".freeze-") as scratch:
                    staged = shutil.copytree(tmp, Path(scratch) / "snapshot")
                    staged.rename(snap_dir)

            # Refresh the convenient working copies. The frozen control remains authoritative.
            shutil.copy2(int_ir, BEST_DIR / "best_4x4.ir")
            if (BEST_DIR / "lean").exists():
                shutil.rmtree(BEST_DIR / "lean")
            shutil.copytree(int_lean, BEST_DIR / "lean")

            # Sync lean_proj non-locked files for fast local worker inspection
            sys.path.insert(0, str(SWARM_DIR / "scripts"))
            from ir_to_lean import emit_upper_bound_lean  # noqa: E402
            emit_upper_bound_lean(
                int_ir.read_text(encoding="utf-8"),
                str(SWARM_DIR / "lean_proj" / "Matmul4x4" / "UpperBound.lean"),
            )
            shutil.copy2(
                int_lean / "Matmul4x4" / "LowerBound.lean",
                SWARM_DIR / "lean_proj" / "Matmul4x4" / "LowerBound.lean",
            )
            proj_proofs = SWARM_DIR / "lean_proj" / "Matmul4x4" / "Proofs"
            if proj_proofs.exists():
                shutil.rmtree(proj_proofs)
            if (int_lean / "Matmul4x4" / "Proofs").exists():
                shutil.copytree(int_lean / "Matmul4x4" / "Proofs", proj_proofs)

            ub_sc = full_res["ub"]["ub_score"]
            lb_sc = full_res["lb"]["lb_score"]
            commit_hash = git_autocommit(
                f"swarm({lane}): KEEP attempt {aid:04d} ({slug}) -> [LB={lb_sc}, UB={ub_sc}]",
                [snap_dir, BEST_DIR, SWARM_DIR / "lean_proj" / "Matmul4x4" / "LowerBound.lean",
                 SWARM_DIR / "lean_proj" / "Matmul4x4" / "UpperBound.lean", proj_proofs,
                 folder / "REPORT.md", folder / "meta.json", folder / "TASK_CONTEXT.md"],
            )
            snap_entry = {
                "ts": utc_now(),
                "snapshot_id": snap_id,
                "attempt_id": aid,
                "lane": lane,
                "slug": slug,
                "lb_score": lb_sc,
                "ub_score": ub_sc,
                "gap": ub_sc - lb_sc,
                "ir_sha256": ir_sha,
                "lb_sha256": lb_sha,
                "evaluator_version": full_res["evaluator_version"],
                "git_commit": commit_hash,
            }
            append_ledger(SNAPSHOTS_LOG, json.dumps(snap_entry))

            line = (
                f"{utc_now()} | attempt={aid:04d} | lane={lane} | slug={slug} | "
                f"ctrl={ctrl_scores[0]} | cand={cand_scores[0]} | eval=v{full_res['evaluator_version']} | "
                f"decision=KEEP | snapshot={snap_id} | bounds=[{lb_sc}, {ub_sc}] | note={summary}"
            )
            record_attempt(line, folder)
            print(json.dumps({"decision": "KEEP", "snapshot": snap_entry}))


def cmd_selftest(_args: argparse.Namespace) -> None:
    print("=== PLAYBOOK STEP 2 & STEP 5 HARNESS SELFTEST ===")
    sys.path.insert(0, str(REPO_ROOT))
    import matmul

    # 2b. Calibration across all 10 existing 4x4 IRs
    irs = sorted(
        set(
            glob.glob(str(REPO_ROOT / "matmul/submissions/*4x4*.ir"))
            + glob.glob(str(REPO_ROOT / "matmul/submissions/best_6??.ir"))
            + glob.glob(str(REPO_ROOT / "matmul/*858*.ir"))
            + glob.glob(str(REPO_ROOT / "matmul_4x4/records/*.ir"))
        )
    )
    for p in irs:
        real_sc = matmul.score_4x4(Path(p).read_text(encoding="utf-8"))
        ev = run_eval("ub", Path(p), BEST_DIR / "lean")
        assert ev["ub"]["ub_score"] == real_sc, f"Calibration mismatch on {p}"
    print(f"[PASS] 2b. Evaluator calibrated 100% bit-exact across {len(irs)} existing IRs.")

    # 2c. A/A noise band measurement
    aa_scores = [run_eval("ub", BEST_DIR / "best_4x4.ir", BEST_DIR / "lean")["ub"]["ub_score"] for _ in range(6)]
    assert len(set(aa_scores)) == 1
    print(f"[PASS] 2c. A/A noise band across 6 runs: min={min(aa_scores)}, max={max(aa_scores)}, spread=0.")

    for is_ub in (True, False):
        assert not beats_control(is_ub, aa_scores, aa_scores)
    print("[PASS] Identical scores rejected in both bound directions.")

    # 2e. Deliberately broken UB and LB artifacts MUST be rejected
    with tempfile.TemporaryDirectory(prefix="selftest_") as tmp:
        tdir = Path(tmp)
        baseline_tree = tdir / "baseline_tree"
        (baseline_tree / "Proofs").mkdir(parents=True)
        (baseline_tree / "LowerBound.lean").write_text("import Proofs.Lemma\n")
        (baseline_tree / "Proofs" / "Lemma.lean").write_text("-- old\n")
        candidate_tree = shutil.copytree(baseline_tree, tdir / "candidate_tree")
        assert unchanged_proposal(candidate_tree, baseline_tree, "lean", [], None, "lb") == "current control"
        (candidate_tree / "Proofs" / "Lemma.lean").write_text("-- new\n")
        assert unchanged_proposal(candidate_tree, baseline_tree, "lean", [], None, "lb") is None
        (candidate_tree / "Proofs" / "Lemma.lean").unlink()
        (candidate_tree / "Proofs" / "Renamed.lean").write_text("-- old\n")
        assert unchanged_proposal(candidate_tree, baseline_tree, "lean", [], None, "lb") is None
        print("[PASS] Exact proposal comparison detects changed and renamed proof dependencies.")
        good_ir = (REPO_ROOT / "matmul" / "submissions" / "best_667.ir").read_text(encoding="utf-8")
        broken_irs = {
            "wrong_op": good_ir.replace("add 34,1,4", "sub 34,1,4", 1),
            "degree_gt_2": good_ir.replace("add 34,1,4", "mul 34,1,4", 1),
            "zero_addr": "0," + good_ir.split(",", 1)[1],
            "dup_output": "\n".join(good_ir.splitlines()[:-1] + ["1,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15"]),
        }
        for bname, btxt in broken_irs.items():
            bp = tdir / f"{bname}.ir"
            bp.write_text(btxt, encoding="utf-8")
            rejected = False
            try:
                run_eval("ub", bp, BEST_DIR / "lean")
            except RuntimeError:
                rejected = True
            assert rejected, f"Broken IR {bname} was NOT rejected!"
        print(f"[PASS] 2e-UB. All {len(broken_irs)} deliberately broken IRs rejected.")

        broken_leans = {
            "uses_sorry": """import Matmul4x4.Locked.Spec
namespace Matmul4x4.LowerBound
open Matmul4x4.Spec
def bestLBScore : Nat := 500
theorem matmul_4x4_lower_bound : ∀ p : Program, ValidMatmul4x4 p → p.cost ≥ bestLBScore := by
  intro p _; sorry
end Matmul4x4.LowerBound
""",
            "custom_axiom": """import Matmul4x4.Locked.Spec
namespace Matmul4x4.LowerBound
open Matmul4x4.Spec
def bestLBScore : Nat := 500
axiom cheat : ∀ p : Program, ValidMatmul4x4 p → p.cost ≥ 500
theorem matmul_4x4_lower_bound : ∀ p : Program, ValidMatmul4x4 p → p.cost ≥ bestLBScore := cheat
end Matmul4x4.LowerBound
""",
            "wrong_signature": """import Matmul4x4.Locked.Spec
namespace Matmul4x4.LowerBound
open Matmul4x4.Spec
def bestLBScore : Nat := 500
theorem matmul_4x4_lower_bound : True := trivial
end Matmul4x4.LowerBound
""",
        }
        for lname, lsrc in broken_leans.items():
            ld = tdir / lname
            (ld / "Matmul4x4").mkdir(parents=True)
            (ld / "Matmul4x4" / "LowerBound.lean").write_text(lsrc, encoding="utf-8")
            rejected = False
            try:
                run_eval("lb", BEST_DIR / "best_4x4.ir", ld)
            except RuntimeError:
                rejected = True
            assert rejected, f"Broken Lean proof {lname} was NOT rejected!"
        print(f"[PASS] 2e-LB. All {len(broken_leans)} deliberately broken Lean proofs (sorry/axiom/wrong-type) rejected.")

    print("[PASS] ALL SELFTEST GATES PASSED!")


def main() -> None:
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_prep = sub.add_parser("prepare")
    p_prep.add_argument("lane")
    p_prep.add_argument("slug")
    p_prep.add_argument("--task", required=True)
    p_prep.set_defaults(func=cmd_prepare)

    lane = sub.add_parser("run-lane", help="Run fresh workers from the latest snapshot, then evaluate each")
    lane.add_argument("lane")
    lane.add_argument("slug")
    lane.add_argument("--task", required=True)
    lane.add_argument("--attempts", type=int, default=1)
    lane.add_argument("--minutes", type=int, default=10)
    lane.set_defaults(func=cmd_run_lane)

    team = sub.add_parser("run-team", help="Run all eight research roles through the shared evaluator")
    team.add_argument("--workers", type=int, choices=range(1, 9), default=8,
                      help="Maximum concurrent roles (default 8)")
    team.add_argument("--minutes", type=int, choices=range(1, 11), default=10,
                      help="Worker time per role, in minutes (default 10)")
    team.set_defaults(func=cmd_run_team)

    p_eval = sub.add_parser("evaluate")
    p_eval.add_argument("attempt_dir")
    p_eval.set_defaults(func=cmd_evaluate)

    p_activity = sub.add_parser("activity", help="Record an operational update without changing a score")
    p_activity.add_argument("attempt_dir", type=Path)
    p_activity.add_argument("stage", choices=("WORKING", "EVALUATING", "BLOCKED", "REISSUED"))
    p_activity.add_argument("detail")
    p_activity.add_argument("--worker", action="append", help="Worker name, repeat for a shared proof")
    p_activity.set_defaults(func=lambda a: set_activity(a.attempt_dir, a.stage, a.detail, a.worker))

    p_self = sub.add_parser("selftest")
    p_self.set_defaults(func=cmd_selftest)

    args = parser.parse_args()
    sys.exit(args.func(args))


if __name__ == "__main__":
    main()
