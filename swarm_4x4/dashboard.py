#!/usr/bin/env python3
"""Live & Static Web Dashboard for the Sutro 4x4 Matmul Agent Swarm Auto-Research Loop.

Usage:
  # Generate standalone self-contained HTML (`swarm_4x4/index.html`):
  python3 swarm_4x4/dashboard.py --build

  # Run the live HTTP server, including /api/state and /api/progress:
  python3 swarm_4x4/dashboard.py --serve --port 8765
"""
from __future__ import annotations

import argparse
import datetime as dt
import gzip
import hashlib
import json
import heapq
import math
import os
import re
import sys
import time
from collections import Counter
from functools import lru_cache
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from itertools import zip_longest
from pathlib import Path
from typing import Any
from urllib.parse import parse_qs, urlencode, urlsplit

SWARM_DIR = Path(__file__).resolve().parent
REPO_ROOT = SWARM_DIR.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from matmul import matmul as mm  # noqa: E402

def record_history() -> list[dict[str, Any]]:
    readme = (REPO_ROOT / "matmul" / "README.md").read_text(encoding="utf-8")
    section = readme.split("## 4×4 Record History", 1)[1].split("\n## ", 1)[0]
    rows = []
    for line in section.splitlines():
        match = re.match(r"\| (\d{4}-\d\d-\d\d) \|\s*([\d,]+) \| \[ir\]\(submissions/([^)]*)\)", line)
        if match:
            date, score, name = match.groups()
            rows.append({"date": date, "ub": int(score.replace(",", "")), "label": Path(name).stem})
    return rows


@lru_cache(maxsize=2048)
def _read_version(path: Path, revision: tuple[int, int, int]) -> str:
    return path.read_bytes().decode("utf-8")


def read_text_safe(p: Path) -> str:
    try:
        stat = p.stat()
        return _read_version(p, (stat.st_ino, stat.st_mtime_ns, stat.st_size))
    except (OSError, UnicodeDecodeError):
        return ""


def addr_cost(a: int) -> int:
    return math.isqrt(int(a) - 1) + 1


def analyze_ir(ir_text: str) -> dict[str, Any]:
    inputs, ops, outputs = mm._parse(ir_text)
    sym_in, _ = mm._symbolic_matmul(4)
    mem = {a: v for a, v in zip(inputs, sym_in)}

    max_addr = max(max(inputs + outputs), max((max(args) for _, args in ops), default=0))
    tiers = [t * t for t in range(addr_cost(max_addr))]
    n_qz = {S: 0 for S in tiers}
    m_qz = {S: 0 for S in tiers}
    qnz = {S: 0 for S in tiers}
    exit_gt = {S: sum(1 for a in outputs if a > S) for S in tiers}

    def is_qz(poly: dict) -> bool:
        # qOfPoly is alternating over F2. Diagonal squares have zero image.
        return all(len(m) != 2 or m[0] == m[1] or c % 2 == 0 for m, c in poly.items())

    op_costs: Counter[str] = Counter()
    op_counts: Counter[str] = Counter()
    tier_read_hist: Counter[int] = Counter()
    trace_rows = []
    cum_cost = 0

    # Also compute SSA liveness per step
    ssa_mem = {a: i for i, a in enumerate(inputs)}
    next_id = 32
    ssa_ops = []
    for step_idx, (op, oprs) in enumerate(ops, start=1):
        op_counts[op] += 1
        if op == "copy":
            dst, s1 = oprs
            srcs = [s1]
        else:
            dst = oprs[0]
            srcs = [oprs[1], oprs[2]] if len(oprs) == 3 else [oprs[0], oprs[1]]

        ssa_srcs = [ssa_mem[s] for s in srcs]
        ssa_dst = next_id
        next_id += 1
        ssa_ops.append((op, ssa_dst, ssa_srcs))

        step_cost = sum(addr_cost(s) for s in srcs)
        cum_cost += step_cost
        op_costs[op] += step_cost
        for s in srcs:
            tier_read_hist[addr_cost(s)] += 1
            v = mem[s]
            qz_flag = is_qz(v)
            for S in tiers:
                if s > S:
                    if qz_flag:
                        if op == "mul":
                            m_qz[S] += 1
                        else:
                            n_qz[S] += 1
                    else:
                        qnz[S] += 1

        if op == "copy":
            mem[dst] = mem[srcs[0]]
        else:
            mem[dst] = mm._POLYNOMIAL_BINARY[op](mem[srcs[0]], mem[srcs[1]])
        ssa_mem[dst] = ssa_dst

        if len(trace_rows) < 200:
            trace_rows.append({
                "step": step_idx,
                "op": op,
                "dst": dst,
                "srcs": srcs,
                "src_costs": [addr_cost(s) for s in srcs],
                "step_cost": step_cost,
                "cum_cost": cum_cost,
            })

    exit_cost = sum(addr_cost(a) for a in outputs)
    for a in outputs:
        tier_read_hist[addr_cost(a)] += 1
    total_cost = cum_cost + exit_cost

    # Liveness profile across gaps 1..len(ops)+1
    M = len(ssa_ops)
    nV = 32 + M
    birth = [0] * nV
    end = [0] * nV
    for step_idx, (_, d, s_list) in enumerate(ssa_ops, start=1):
        for s in s_list:
            end[s] = step_idx
        birth[d] = step_idx
        end[d] = step_idx
    for a in outputs:
        end[ssa_mem[a]] = M + 1

    live_curve = []
    for g in range(1, M + 2):
        cnt = sum(1 for v in range(nV) if birth[v] < g <= end[v])
        live_curve.append(cnt)

    tier_rows = []
    for S in tiers:
        tot = n_qz[S] + m_qz[S] + qnz[S] + exit_gt[S]
        tier_rows.append({
            "S": S,
            "N_S": n_qz[S],
            "M_S": m_qz[S],
            "QZ_S": n_qz[S] + m_qz[S],
            "QNZ_S": qnz[S],
            "Exit_S": exit_gt[S],
            "Total_S": tot,
        })

    return {
        "score": total_cost,
        "sha256": hashlib.sha256(ir_text.encode("utf-8")).hexdigest(),
        "num_ops": len(ops),
        "max_addr": max_addr,
        "max_live": max(live_curve) if live_curve else 0,
        "inputs": inputs,
        "outputs": outputs,
        "op_counts": dict(op_counts),
        "op_costs": {**dict(op_costs), "exit": exit_cost},
        "tier_read_hist": {str(k): tier_read_hist[k] for k in sorted(tier_read_hist)},
        "abel_tiers": tier_rows,
        "live_curve": live_curve,
        "trace": trace_rows,
    }


def parse_bets(md_text: str) -> dict[str, Any]:
    bets = []
    blocks = re.findall(r"```text\n(.*?)```", md_text, flags=re.DOTALL)
    for blk in blocks:
        chunks = re.split(r"\n(?=BET\s+)", blk.strip())
        for ch in chunks:
            lines = [ln.rstrip() for ln in ch.splitlines() if ln.strip()]
            if not lines or not lines[0].startswith("BET "):
                continue
            m0 = re.match(r"BET\s+(\S+)\s+(.*)", lines[0])
            bet_id = m0.group(1) if m0 else "BET"
            title = m0.group(2).strip() if m0 else lines[0]
            fields: dict[str, str] = {}
            cur_key = None
            for ln in lines[1:]:
                m = re.match(r"^(BOTTLENECK|MECHANISM|EXPECTED|PROBE|KILL RULE|OWNER|STATUS|SNAPSHOT|MEASUREMENT)\s+(.*)", ln)
                if m:
                    cur_key = m.group(1)
                    fields[cur_key] = m.group(2).strip()
                elif cur_key:
                    fields[cur_key] += " " + ln.strip()
            status_raw = fields.get("STATUS", "proposed")
            status_tag = status_raw.split()[0].lower()
            side = "LB" if bet_id.upper().startswith("LB") else "UB"
            bets.append({
                "id": bet_id,
                "side": side,
                "title": title,
                "bottleneck": fields.get("BOTTLENECK", ""),
                "mechanism": fields.get("MECHANISM", ""),
                "expected": fields.get("EXPECTED", ""),
                "probe": fields.get("PROBE", ""),
                "kill_rule": fields.get("KILL RULE", ""),
                "owner": fields.get("OWNER", ""),
                "snapshot_id": fields.get("SNAPSHOT"),
                "measurement_source": fields.get("MEASUREMENT"),
                "status_raw": status_raw,
                "status": status_tag,
            })

    closed = []
    m_closed = re.search(r"## Not Funded: Closed by Measurement.*?\n(.*)", md_text, flags=re.DOTALL)
    if m_closed:
        for ln in m_closed.group(1).splitlines():
            ln = ln.strip()
            if ln.startswith("- "):
                closed.append(ln[2:])
    return {"bets": bets, "closed": closed}


REPORT_FIELDS = {"RESULT": "result", "CHANGE": "change", "CHECKS": "checks", "DID NOT WORK": "obstacle",
                 "RISKS": "risks", "NEXT LEVER": "next_lever"}


def report_fields(report: str) -> dict[str, str]:
    fields = {key: "" for key in REPORT_FIELDS.values()}
    sections = re.split(r"^(RESULT|CHANGE|CHECKS|DID NOT WORK|RISKS|NEXT LEVER)\b[ \t:]*", report, flags=re.M)
    for label, body in zip(sections[1::2], sections[2::2]):
        key = REPORT_FIELDS[label]
        fields[key] = "\n".join(part for part in (fields[key], body.strip()) if part)
    return fields


def attempt_contributors(meta: dict, activity: dict, credits: list[dict], summary: dict) -> list[dict]:
    participants = {c["worker"]: dict(c, actions=list(c["actions"])) for c in credits}
    reported = activity.get("workers", [])
    role = meta.get("role") or meta.get("lane", "").replace("_", " ")
    for name in reported:
        if any(name == c["role"] for c in credits):
            continue  # Some older activity records identified the worker by role.
        if name not in participants:
            display = f"Codex #{meta['attempt_id']:04d}" if name in ("Codex worker", meta.get("role")) else name
            participants[name] = {"worker": display, "role": role, "actions": [], "source": "Harness assignment"}
    for event in activity.get("events", []):
        # An explicit update by a sole participant is attributable to that person.
        names = event.get("workers", [])
        if len(names) == 1 and names[0] in participants and event["stage"] == "WORKING" and event["action"] != meta.get("task"):
            participants[names[0]]["actions"].append(event["action"])
    if len(participants) == 1 and summary["change"]:
        person = next(iter(participants.values()))
        if not person["actions"]:
            person["actions"].append(summary["change"])
            person["source"] = "Worker report and harness assignment"
    return list(participants.values()) or [{"worker": "Identity unrecorded", "role": role, "actions": [],
                                          "source": "Attempt metadata records the lane only"}]


@lru_cache(maxsize=1024)
def workspace_inventory(workdir: Path, revision: tuple) -> dict:
    """Cache bounded summaries. Active workspaces refresh at most once per 30 seconds."""
    groups = {}
    count = 0
    short_list = []
    try:
        with os.scandir(workdir) as entries:
            for entry in entries:
                if entry.name.startswith("."):
                    continue
                try:
                    if not entry.is_file(follow_symlinks=False):
                        continue
                    modified = entry.stat(follow_symlinks=False).st_mtime
                except FileNotFoundError:
                    continue  # A live worker replaced an artifact during the scan.
                count += 1
                if count <= 32:
                    short_list.append(entry.name)
                ext = os.path.splitext(entry.name)[1].lower() or "(no extension)"
                group = groups.setdefault(ext, {"type": ext, "count": 0, "latest": 0, "examples": []})
                group["count"] += 1
                group["latest"] = max(group["latest"], modified)
                examples = group["examples"]
                if len(examples) < 3 or entry.name < examples[-1]:
                    examples.append(entry.name)
                    examples.sort()
                    del examples[3:]
    except FileNotFoundError:
        pass
    ordered = sorted(groups.values(), key=lambda g: (-g["count"], g["type"]))
    if len(ordered) > 16:
        others = ordered[15:]
        ordered[15:] = [{"type": "Other types", "count": sum(g["count"] for g in others),
                         "latest": max(g["latest"] for g in others),
                         "examples": [g["examples"][0] for g in others[:3]]}]
    for group in ordered:
        group["latest_modified_at"] = dt.datetime.fromtimestamp(group.pop("latest"), dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    names = sorted(short_list) if count <= 32 else [name for g in ordered for name in g["examples"]]
    return {"count": count, "by_type": ordered, "names": names,
            "observed_at": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")}


def workfile_page(workdir: Path, after: str, limit: int) -> dict:
    # Keyset pagination stays usable while workers append files. Only the
    # requested page and one lookahead name are retained in memory.
    try:
        with os.scandir(workdir) as entries:
            names = heapq.nsmallest(limit + 1, (e.name for e in entries if e.name > after
                and not e.name.startswith(".") and e.is_file(follow_symlinks=False)))
    except FileNotFoundError:
        names = []
    return {"files": names[:limit], "next_after": names[limit - 1] if len(names) > limit else None}


def supervisor_is_live(campaign: dict, now: float) -> bool:
    heartbeat = campaign.get("heartbeat_epoch")
    # Active dispatches write a heartbeat every 15 seconds, including while draining.
    return (campaign.get("status") in {"running", "retrying", "draining"}
            and isinstance(heartbeat, (float, int)) and 0 <= now - heartbeat <= 90)


def in_active_dispatch(campaign: dict, meta: dict, aid: int) -> bool:
    first = campaign.get("active_first_id")
    if first is None or aid < first or not campaign.get("id") or meta.get("campaign_id") != campaign["id"]:
        return False
    kind = campaign.get("active_kind")
    if kind == "team":
        return bool(meta.get("team_run"))
    if kind == "native":
        return meta.get("lane") == "ub_native_fallback"
    return kind == "probe" and meta.get("lane") == "lb_minimizers" and meta.get("slug") == "extremal_counts"


@lru_cache(maxsize=1)
def evaluation_processes(time_bucket: int) -> frozenset[Path]:
    """Submitted proofs can wait for the machine lock beyond the stale threshold."""
    folders = set()
    for pid in Path("/proc").glob("[0-9]*"):
        try:
            if not (pid / "comm").read_text().startswith("python"):
                continue
            args = (pid / "cmdline").read_bytes().split(b"\0")
            if b"evaluate" not in args:
                continue
            index = args.index(b"evaluate")
            if index < 2 or not args[index + 1] or Path(os.fsdecode(args[index - 1])).name != "harness.py":
                continue
            cwd = (pid / "cwd").resolve(strict=True)
            if (cwd / os.fsdecode(args[index - 1])).resolve() == SWARM_DIR / "harness.py":
                folders.add((cwd / os.fsdecode(args[index + 1])).resolve())
        except (OSError, IndexError):
            continue
    return frozenset(folders)


def parse_attempts_and_folders(workspaces: set[int] | None = None, attempt_id: int | None = None) -> list[dict[str, Any]]:
    try:
        campaign = json.loads(read_text_safe(campaign_state_path()) or "{}")
    except ValueError:
        campaign = {}
    now = time.time()
    live = supervisor_is_live(campaign, now)
    evaluators = evaluation_processes(int(time.monotonic() // 5))
    recovering = live and (campaign.get("phase") or "").startswith("Recovering previous wave")
    recovery = campaign.get("recovery") or {}
    credits = json.loads(read_text_safe(SWARM_DIR / "worker_credits.json") or "{}")
    log_text = read_text_safe(SWARM_DIR / "ATTEMPTS.log")
    log_by_aid: dict[int, list[dict[str, Any]]] = {}
    for ln in log_text.splitlines():
        if not ln.strip():
            continue
        parts = [p.strip() for p in ln.split("|")]
        ts = parts[0] if parts else ""
        kv: dict[str, str] = {"ts": ts, "raw": ln}
        for p in parts[1:]:
            if "=" in p:
                k, _, v = p.partition("=")
                kv[k.strip()] = v.strip()
        aid = int(kv["attempt"]) if kv.get("attempt", "").isdigit() else -1
        log_by_aid.setdefault(aid, []).append(kv)

    attempts_out = []
    attempts_dir = SWARM_DIR / "attempts"
    if attempts_dir.exists():
        pattern = "attempt_*" if attempt_id is None else f"attempt_{attempt_id:04d}_*"
        for folder in sorted(attempts_dir.glob(pattern)):
            meta_p = folder / "meta.json"
            meta_text = read_text_safe(meta_p)
            try:
                meta = json.loads(meta_text)
            except (FileNotFoundError, json.JSONDecodeError):
                continue  # The allocator is still preparing this attempt.
            aid = meta.get("attempt_id")
            if aid is None:
                ps = folder.name.split("_")
                aid = int(ps[1]) if len(ps) > 1 and ps[1].isdigit() else 0
            lane = meta.get("lane", "")
            slug = meta.get("slug", "")
            report_txt = read_text_safe(folder / "REPORT.md")
            logs = log_by_aid.get(aid, [])
            latest = logs[-1] if logs else {}
            activity_path = folder / "activity.json"
            activity_text = read_text_safe(activity_path)
            try:
                activity = json.loads(activity_text or "{}")
            except json.JSONDecodeError:
                activity = {}  # The next poll reads the completed activity update.
                activity_text = ""
            updated = activity.get("updated_at") or meta.get("created_at")
            stage = activity.get("stage", "PREPARED")
            worker_report = report_txt or read_text_safe(folder / "work" / "REPORT.md")
            report_source = "REPORT.md" if report_txt else ("work/REPORT.md" if worker_report else None)
            source_texts = {"meta.json": meta_text, "activity.json": activity_text}
            if report_source:
                source_texts[report_source] = worker_report
            source_hashes = {name: hashlib.sha256(raw.encode("utf-8")).hexdigest()
                             for name, raw in source_texts.items() if raw}
            if stage == "WORKING" and not logs:
                for path in (folder / "worker.log", folder / "work" / "REPORT.md"):
                    try:
                        stamp = dt.datetime.fromtimestamp(path.stat().st_mtime, dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
                    except FileNotFoundError:
                        continue
                    updated = max(updated or "", stamp)
            fields = report_fields(worker_report)
            participants = attempt_contributors(meta, activity, credits.get(str(aid), []), fields)
            events = [{"at": meta.get("created_at"), "action": "Harness prepared the attempt workspace."}]
            if activity.get("events"):
                events.extend(activity["events"])
            elif activity.get("detail"):
                events.append({"at": activity.get("updated_at"), "action": activity["detail"]})
            for entry in logs:
                scores = f" (control {entry['ctrl']}, candidate {entry['cand']})" if entry.get("ctrl") and entry.get("cand") else ""
                events.append({"at": entry["ts"], "action": f"Harness recorded {entry.get('decision', 'evaluation')}{scores}.",
                               "source": "ATTEMPTS.log", "ledger_entry": entry["raw"]})
            inventory = None
            if workspaces is None or aid in workspaces:
                workdir = folder / "work"
                # Finished attempts are frozen by the harness. A directory
                # change invalidates their inventory. Live bursts coalesce.
                if logs:
                    try:
                        key = ("frozen", workdir.stat().st_mtime_ns, latest.get("ts"))
                    except FileNotFoundError:
                        key = ("absent",)
                else:
                    key = ("live", int(time.monotonic() // 30))
                inventory = workspace_inventory(workdir, key)
            events.sort(key=lambda e: e.get("at") or "")
            supervised = live and in_active_dispatch(campaign, meta, aid)
            # Only the promoted report is a submission. work/REPORT.md may still be
            # changing. The harness writes the comparison event after acquiring the lock.
            gate_started = activity.get("detail") == "Independent evaluator is comparing the candidate with the current snapshot."
            if report_txt and stage in {"PREPARED", "EVALUATING"} and not gate_started:
                stage = "PENDING_EVAL"
            waiting_or_checking = report_txt and stage in {"PENDING_EVAL", "EVALUATING"}
            if (stage in {"WORKING", "PENDING_EVAL", "EVALUATING", "PREPARED"} and updated
                    and not ((supervised or folder in evaluators) and waiting_or_checking)
                    and now - dt.datetime.fromisoformat(updated.replace("Z", "+00:00")).timestamp() > 900):
                stage = "STALE"
            decision = latest.get("decision") or stage
            display_status = decision
            if (recovering and not logs and campaign.get("active_first_id") is not None
                    and aid >= campaign["active_first_id"] and meta.get("campaign_id") == campaign.get("id")
                    and (aid in recovery.get("attempt_ids", []) or
                         not recovery and campaign.get("active_kind") == "team" and meta.get("team_run"))):
                display_status = "RECOVERY_PENDING" if worker_report else "INTERRUPTED"
                if recovery.get("current_attempt_id") == aid and report_txt:
                    stamp = dt.datetime.fromisoformat(updated.replace("Z", "+00:00")).timestamp() if updated else 0
                    display_status = "EVALUATING" if gate_started and stamp >= recovery.get("started_epoch", 0) else "PENDING_EVAL"
            attempts_out.append({
                "attempt_id": aid,
                "folder": folder.name,
                "lane": lane,
                "team_run": meta.get("team_run"),
                "campaign_id": meta.get("campaign_id"),
                "base_snapshot": meta.get("base_snapshot"),
                "approach_id": meta.get("approach_id"),
                "approach_title": meta.get("approach_title"),
                "approach_mechanism": meta.get("approach_mechanism"),
                "pivot_reason": meta.get("pivot_reason"),
                "role": meta.get("role") or lane.removeprefix("lb_").removeprefix("ub_").replace("_", " "),
                "team_parallelism": meta.get("team_parallelism"),
                "slug": slug,
                "side": "LB" if lane.startswith("lb") else "UB",
                "created_at": meta.get("created_at", latest.get("ts", "")),
                "eval_ts": latest.get("ts", ""),
                "decision": decision,
                "display_status": display_status,
                "updated_at": latest.get("ts") or updated,
                "activity": latest.get("note") or latest.get("reason") or (
                    f"Worker report: {fields['result']}" if stage == "WORKING" and fields["result"]
                    else activity.get("detail", "")
                ),
                "obstacle": fields["obstacle"],
                "blocker_kind": latest.get("blocker_kind"),
                "report_source": report_source,
                "source_sha256": source_hashes,
                "next_lever": fields["next_lever"],
                "work_summary": fields,
                "contributors": participants,
                "events": events,
                "workers": [person["worker"] for person in participants if person["worker"] != "Identity unrecorded"],
                "task": meta.get("task", ""),
                "ctrl": latest.get("ctrl", "—"),
                "cand": latest.get("cand", "—"),
                "snapshot": latest.get("snapshot", ""),
                "bounds": latest.get("bounds", ""),
                "note": latest.get("note", latest.get("reason", meta.get("task", ""))),
                "report": worker_report,
                "work_files": inventory["names"] if inventory else [],
                "work_inventory": {k: inventory[k] for k in ("count", "by_type", "observed_at")} if inventory else None,
                "work_files_url": f"/api/attempts/{aid}/files",
                "eval_history_count": len(logs),
            })
    return sorted(attempts_out, key=lambda x: x["attempt_id"], reverse=True)


def parse_dead_ends(md_text: str) -> list[dict[str, str]]:
    out = []
    for ln in md_text.splitlines():
        ln = ln.strip()
        if not ln or ln.startswith("#") or ln.startswith("**") or ln.startswith("---") or ln.startswith("Never"):
            continue
        if "|" in ln and re.match(r"^\d{4}-\d{2}-\d{2}", ln):
            segs = [s.strip() for s in ln.split("|")]
            entry = {"date": segs[0], "idea": segs[1] if len(segs) > 1 else "", "impl": "", "result": "", "conditions": "", "open": ""}
            for s in segs[2:]:
                if s.startswith("implementation tried:"):
                    entry["impl"] = s.partition(":")[2].strip()
                elif s.startswith("result:"):
                    entry["result"] = s.partition(":")[2].strip()
                elif s.startswith("conditions:"):
                    entry["conditions"] = s.partition(":")[2].strip()
                elif s.startswith("still open:"):
                    entry["open"] = s.partition(":")[2].strip()
            out.append(entry)
    return out


def collect_lean_files(snapshot_dir: Path) -> list[dict[str, Any]]:
    files = []
    locked_dir = SWARM_DIR / "lean_proj" / "Matmul4x4" / "Locked"
    best_lean = snapshot_dir / "lean" / "Matmul4x4"
    targets = [
        ("Locked/Spec.lean", locked_dir / "Spec.lean", True),
        ("Locked/CheckGate.lean", locked_dir / "CheckGate.lean", True),
        ("LowerBound.lean", best_lean / "LowerBound.lean", False),
    ]
    proofs_dir = best_lean / "Proofs"
    if proofs_dir.exists():
        for p in sorted(proofs_dir.glob("*.lean")):
            targets.append((f"Proofs/{p.name}", p, False))
    for rel, p, is_locked in targets:
        if p.exists():
            txt = read_text_safe(p)
            theorems = re.findall(r"^(?:theorem|def|structure|inductive)\s+([A-Za-z0-9_']+)", txt, flags=re.MULTILINE)
            files.append({
                "name": rel,
                "locked": is_locked,
                "lines": len(txt.splitlines()),
                "bytes": len(txt.encode("utf-8")),
                "sha256": hashlib.sha256(txt.encode("utf-8")).hexdigest()[:12],
                "theorems": theorems[:30],
                "preview": "\n".join(txt.splitlines()[:140]),
                "truncated": len(txt.splitlines()) > 140,
            })
    return files


def verify_hashes_status() -> dict[str, Any]:
    manifest_p = SWARM_DIR / ".locked_eval" / "golden_hashes.json"
    if not manifest_p.exists():
        return {"ok": False, "details": {}}
    manifest = json.loads(read_text_safe(manifest_p))
    checks = {
        "matmul.py": REPO_ROOT / "matmul" / "matmul.py",
        "Spec.lean": SWARM_DIR / "lean_proj" / "Matmul4x4" / "Locked" / "Spec.lean",
        "CheckGate.lean": SWARM_DIR / "lean_proj" / "Matmul4x4" / "Locked" / "CheckGate.lean",
    }
    details = {}
    all_ok = True
    for k, p in checks.items():
        actual = hashlib.sha256(p.read_bytes()).hexdigest() if p.exists() else "MISSING"
        exp = manifest.get(k, "")
        ok = actual == exp
        all_ok = all_ok and ok
        details[k] = {"ok": ok, "sha256": actual[:16]}
    return {"ok": all_ok, "evaluator_version": manifest.get("evaluator_version", "1.0.0"), "details": details}


def relevant_snapshot(side: str, measured: dict | None, current: dict) -> bool:
    key = "lb_sha256" if side == "LB" else "ir_sha256"
    score = "lb_score" if side == "LB" else "ub_score"
    return bool(measured and measured.get(key) and measured[key] == current.get(key)
                and measured.get(score) == current.get(score))


def campaign_blockers(members: list[dict], state: dict, snapshots: list[dict]) -> list[dict]:
    if state["status"] in {"complete", "optimal"}:
        return []
    latest_by_lane = {}
    by_id = {s["snapshot_id"]: s for s in snapshots}
    promoted = {s["attempt_id"]: s for s in snapshots}
    recent_waves = list(dict.fromkeys(a["team_run"] for a in members if a["team_run"]))[:2]
    for attempt in sorted(members, key=lambda a: (a["updated_at"] or "", a["attempt_id"]), reverse=True):
        if attempt["decision"] not in {"KEEP", "REJECT_NO_GAIN", "REJECT_UNCHANGED"} or not attempt["work_summary"]["checks"]:
            continue
        kept = promoted.get(attempt["attempt_id"])
        measured = kept or by_id.get(attempt["base_snapshot"])
        if not relevant_snapshot(attempt["side"], measured, snapshots[-1]):
            continue
        if attempt["team_run"] and attempt["team_run"] not in recent_waves and kept != snapshots[-1]:
            continue
        # Reports are written before the gate runs. Pending verification is
        # obsolete once a proof is kept. Show measurements with the next probe.
        evidence = attempt["work_summary"]["checks"] if kept else attempt["obstacle"]
        if evidence and attempt["next_lever"]:
            latest_by_lane.setdefault(attempt["lane"], {**attempt, "evidence": evidence, "measured": measured})
    # Alternate sides so a productive proof lane cannot crowd all scheduling questions off the board.
    reports = list(latest_by_lane.values())
    if not reports:
        return []
    # The universal proof is the campaign's primary target. Within each
    # side the latest observation about the current artifact comes first.
    lower = [a for a in reports if a["side"] == "LB"]
    upper = [a for a in reports if a["side"] == "UB"]
    ordered = [a for pair in zip_longest(lower, upper)
               for a in pair if a is not None]
    return [{"attempt_id": a["attempt_id"], "topic": a["role"], "evidence": a["evidence"],
             "snapshot_id": a["measured"]["snapshot_id"],
             "next_probe": a["next_lever"], "source": "attempts/" + a["folder"] + "/" + a["report_source"],
             "source_label": "Worker report", "side": a["side"], "lane": a["lane"]} for a in ordered[:4]]


def campaign_state_path() -> Path:
    state_home = Path(os.environ.get("XDG_STATE_HOME") or Path.home() / ".local/state")
    return Path(os.environ.get("SUTRO_CAMPAIGN_STATE") or state_home / "sutro-4x4/campaign.json")


def series_progress() -> dict | None:
    try:
        state = json.loads(campaign_state_path().with_name("series.json").read_text(encoding="utf-8"))
        if state["policy"] != "until_equal" or not isinstance(state["windows"], list):
            return None
        view = {k: state.get(k) for k in ("policy", "window_hours", "status", "windows", "current_window",
                "latest_lb", "latest_ub", "latest_snapshot", "heartbeat_epoch", "started_epoch")}
        if state.get("last_service_oom"):
            view["last_service_oom"] = state["last_service_oom"]
        return view
    except (KeyError, TypeError, ValueError, OSError):
        return None


def campaign_progress(attempts: list[dict], snapshots: list[dict]) -> dict | None:
    try:
        campaign = json.loads(campaign_state_path().read_text(encoding="utf-8"))
        campaign_id = campaign["id"]
        start, end = campaign["start_epoch"], campaign["deadline_epoch"]
        baseline_lb, baseline_ub = campaign["baseline_lb"], campaign["baseline_ub"]

        def utc(epoch: float) -> str:
            return dt.datetime.fromtimestamp(epoch, dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        starts_at, deadline = utc(start), utc(end)
    except (FileNotFoundError, KeyError, TypeError, ValueError, OverflowError, OSError):
        return None
    first = campaign.get("first_attempt_id")
    # A supervisor can adopt an already running first wave. Subsequent attempts
    # carry the campaign ID. The time window excludes later, unrelated work.
    members = [a for a in attempts if a["campaign_id"] == campaign_id]
    if not members:
        members = [a for a in attempts if a["campaign_id"] is None and first is not None and a["attempt_id"] >= first
                   and starts_at <= (a["created_at"] or "") <= deadline]
    member_ids = {a["attempt_id"] for a in members}
    kept = [s for s in snapshots if s["attempt_id"] in member_ids]
    # The interval belongs to one shared artifact. A supplemental worker can
    # improve it during the window without belonging to a dispatched team.
    certified = next((s for s in reversed(snapshots) if starts_at <= s["ts"] < deadline), None)
    lb = certified["lb_score"] if certified else baseline_lb
    ub = certified["ub_score"] if certified else baseline_ub
    now = dt.datetime.now(dt.timezone.utc).timestamp()
    heartbeat = campaign.get("heartbeat_epoch")
    service_issue = None
    active_first = campaign.get("active_first_id")
    phase = campaign.get("phase")
    recovering = (phase or "").startswith("Recovering previous wave")
    recovery = campaign.get("recovery")
    if recovering and active_first is not None:
        recovery = dict(recovery or {})
        affected = [a for a in members if a["attempt_id"] in recovery.get("attempt_ids", []) or
                    not recovery.get("attempt_ids") and a["attempt_id"] >= active_first and
                    campaign.get("active_kind") == "team" and a.get("team_run")]
        recovery.update(attempt_ids=[a["attempt_id"] for a in affected],
                        saved_report_ids=[a["attempt_id"] for a in affected if a["report_source"]],
                        missing_report_ids=[a["attempt_id"] for a in affected if not a["report_source"]],
                        decisions=sum(bool(a["eval_history_count"]) for a in affected),
                        latest_decision_at=max((a["eval_ts"] for a in affected if a["eval_ts"]), default=None))
    elif campaign["status"] == "running" and active_first is not None:
        current = [a["display_status"] for a in members if in_active_dispatch(campaign, a, a["attempt_id"])]
        checking = sum(s in {"EVALUATING", "PENDING_EVAL"} for s in current)
        if checking and "WORKING" not in current:
            phase = f"Verifying submitted proposals ({checking} pending). The next wave starts when the queue clears."
    last_issue = campaign.get("last_issue") or ""
    last_recovery = campaign.get("last_recovery")
    if last_recovery is None and re.fullmatch(r"[a-zA-Z0-9_-]+", campaign_id):
        # Older supervisors recorded the recovered wave only in the event log.
        lines = read_text_safe(campaign_state_path().with_name(campaign_id + ".jsonl")).splitlines()
        for line in reversed(lines):
            try:
                row = json.loads(line)
            except ValueError:
                continue
            if row.get("event") == "dispatch_recovered":
                last_recovery = {"wave": row["wave"], "finished_epoch": row["epoch"], "decisions": row["decisions"],
                                 "source": campaign_id + ".jsonl"}
                if "missing_report_ids" in row:
                    last_recovery["missing_report_ids"] = row["missing_report_ids"]
                break
    if campaign["status"] not in {"complete", "optimal"}:
        failure = next((a for a in members if a["blocker_kind"] in {"capacity", "auth"} and (
            a["blocker_kind"] in last_issue.lower() or active_first is not None and a["attempt_id"] >= active_first)), None)
        if failure or re.search(r"\b(?:auth|authentication|capacity|quota)\b", last_issue, re.I):
            service_issue = {"attempt_id": failure["attempt_id"] if failure else None, "topic": "Agent service availability",
                             "evidence": failure["note"] if failure else last_issue,
                             "source": "ATTEMPTS.log" if failure else "campaign.json",
                             "source_label": "Harness decision" if failure else "Campaign supervisor",
                             "next_probe": "Next retry at " + utc(campaign["next_retry_epoch"])
                             if campaign.get("next_retry_epoch") else campaign["phase"]}
    return {
        **{k: campaign.get(k) for k in ("id", "start_epoch", "deadline_epoch", "status", "waves_started",
           "waves_completed", "first_attempt_id", "heartbeat_epoch", "next_retry_epoch", "last_issue")},
        "phase": phase,
        "recovery": recovery, "last_recovery": last_recovery,
        "starts_at": starts_at, "deadline": deadline,
        "heartbeat_at": utc(heartbeat) if heartbeat is not None else None,
        "heartbeat_age_seconds": max(0, int(now - heartbeat)) if heartbeat is not None else None,
        "next_retry_at": utc(campaign["next_retry_epoch"]) if campaign.get("next_retry_epoch") is not None else None,
        "seconds_remaining": max(0, int(end - now)),
        "attempts_started": len(members), "attempts_completed": sum(a["eval_history_count"] > 0 for a in members),
        "latest_team_run": next((a["team_run"] for a in members if a["team_run"]), None),
        "kept_attempts": len({s["attempt_id"] for s in kept}),
        "baseline_lb": baseline_lb, "baseline_ub": baseline_ub, "certified_lb": lb, "certified_ub": ub,
        "certified_snapshot": certified["snapshot_id"] if certified else None,
        "lower_bound_gain": lb - baseline_lb, "upper_bound_gain": baseline_ub - ub,
        "reported_blockers": campaign_blockers(members, campaign, snapshots), "service_issue": service_issue,
    }


@lru_cache(maxsize=8)
def _frontier_summary(path: Path, revision: tuple[int, int, int]) -> dict | None:
    # The Rust probe writes this single report atomically. Keep the detailed
    # group lists on disk and cache only the small per-cap summary for polling.
    if revision[2] > 4 * 1024 * 1024:
        return None
    try:
        data = json.loads(path.read_bytes())
        caps = []
        for row in data["caps"]:
            caps.append({key: row[key] for key in
                         ("cap", "status", "initial_rows", "surviving_rows", "elapsed_ms", "row_limit")
                         if key in row})
        issue = data.get("issue") or None
        if not caps and not issue:
            return None
        return {"snapshot": data["snapshot"], "lower_proof_sha256": data["lower_proof_sha256"],
                "physical_groups_checked": data["physical_groups_checked"], "caps": caps, "issue": issue}
    except (OSError, ValueError, TypeError, KeyError):
        return None


def latest_native_frontier(attempts: list[dict], current_proof: str) -> dict | None:
    for attempt in attempts:  # newest first
        if attempt["lane"] != "lb_native_frontier" or attempt["slug"] != "character_groups":
            continue
        source = Path("attempts") / attempt["folder"] / "work" / "frontier.json"
        path = SWARM_DIR / source
        try:
            stat = path.stat()
        except OSError:
            continue
        summary = _frontier_summary(path, (stat.st_ino, stat.st_mtime_ns, stat.st_size))
        if summary:
            aid = attempt["attempt_id"]
            return {**summary, "experimental": True, "attempt_id": aid,
                    "attempt_url": f"/api/attempts/{aid}", "source": str(source),
                    "current_lower_proof": summary["lower_proof_sha256"] == current_proof}
    return None


def gather_state(workspaces: set[int] | None = None, *, progress_only: bool = False) -> dict[str, Any]:
    snapshots = []
    snap_p = SWARM_DIR / "SNAPSHOTS.jsonl"
    if snap_p.exists():
        for ln in read_text_safe(snap_p).splitlines():
            if ln.strip():
                snapshots.append(json.loads(ln))

    # Only the harness appends to the certified snapshot ledger.
    lb_score = snapshots[-1]["lb_score"]
    ub_score = snapshots[-1]["ub_score"]
    bets_data = parse_bets(read_text_safe(SWARM_DIR / "BETS.md"))
    attempts = parse_attempts_and_folders(workspaces)
    campaign = campaign_progress(attempts, snapshots)
    series = series_progress()
    # Ordered research questions come from the supervisor's ranked portfolio.
    portfolio = [b for b in bets_data["bets"] if re.fullmatch(r"attempt/\d+", b["owner"])]
    by_snapshot = {s["snapshot_id"]: s for s in snapshots}
    attempt_by_id = {a["attempt_id"]: a for a in attempts}
    cards = []
    for b in portfolio:
        if b["status"] != "open":
            continue
        aid = int(b["owner"].split("/")[1])
        if not relevant_snapshot(b["side"], by_snapshot.get(b["snapshot_id"]), snapshots[-1]):
            b.update(status="historical", status_raw="Historical measurement from an earlier snapshot")
            continue
        if aid in attempt_by_id and attempt_by_id[aid]["report_source"]:
            a = attempt_by_id[aid]
            cards.append({"attempt_id": aid, "topic": b["title"], "evidence": b["bottleneck"],
                          "next_probe": b["probe"], "source": "attempts/" + a["folder"] + "/" + a["report_source"],
                          "source_label": "Measured bet · Worker report", "bet_id": b["id"],
                          "side": b["side"], "lane": a["lane"], "snapshot_id": b["snapshot_id"]})
            data_path = b["measurement_source"] or ""
            if re.fullmatch(r"scripts/[a-z0-9_]+_benchmark\.json", data_path):
                raw = read_text_safe(SWARM_DIR / data_path)
                if raw:
                    cards[-1].update(measurement_source=data_path, measurement=json.loads(raw))
    reports = (campaign or {}).get("reported_blockers", [])
    by_attempt = {b["attempt_id"]: b for b in cards}
    reports = [by_attempt.get(b["attempt_id"], b) for b in reports]
    if campaign:
        campaign["reported_blockers"] = reports
    blockers = [*cards, *(report for report in reports if report["attempt_id"] not in by_attempt)]
    if lb_score == ub_score:
        blockers = []
    if campaign and campaign["service_issue"]:
        blockers = [campaign["service_issue"], *blockers]
    ids = {int(b["owner"].split("/")[1]) for b in portfolio}
    team = [
        {k: a[k] for k in ("attempt_id", "lane", "workers", "task", "approach_id", "approach_title", "approach_mechanism", "pivot_reason", "decision", "display_status", "activity", "obstacle",
                           "next_lever", "updated_at", "note", "ctrl", "cand")}
        for i, a in enumerate(attempts) if i < 8 or a["attempt_id"] in ids or a["decision"] in ("WORKING", "EVALUATING", "PENDING_EVAL")
    ]
    working = sum(a["display_status"] == "WORKING" for a in team)
    queued = sum(a["display_status"] in ("PENDING_EVAL", "RECOVERY_PENDING") for a in team)
    evaluating = sum(a["display_status"] == "EVALUATING" for a in team)
    roster = json.loads((SWARM_DIR / "team.json").read_text())
    last_run = next((a for a in attempts if a["team_run"] and
                     (campaign is None or a["team_run"] == campaign["latest_team_run"])), None)
    run_id = last_run["team_run"] if last_run else None
    current = {a["lane"]: a for a in attempts if run_id and a["team_run"] == run_id}
    other_active = [{"attempt_id": a["attempt_id"], "workers": [c["worker"] for c in a["contributors"]],
                     "lane": a["lane"], "status": a["display_status"], "activity": a["activity"],
                     "approach_id": a["approach_id"], "approach_title": a["approach_title"],
                     "approach_mechanism": a["approach_mechanism"], "pivot_reason": a["pivot_reason"]}
                    for a in attempts if (not run_id or a["team_run"] != run_id) and a["decision"] in
                    ("WORKING", "EVALUATING", "PENDING_EVAL")]
    roles = []
    for role in roster:
        attempt = current.get(role["lane"])
        roles.append({"role": role["role"], "lane": role["lane"], "task": attempt["task"] if attempt else role["task"],
                      "side": "lower" if role["lane"].startswith("lb_") else "upper",
                      "status": attempt["display_status"] if attempt else ("QUEUED" if run_id or campaign and campaign["status"] == "running" else "READY"),
                      "workers": [c["worker"] for c in attempt["contributors"]] if attempt else [],
                      "attempt_url": f"/api/attempts/{attempt['attempt_id']}" if attempt else None,
                      **{key: attempt[key] if attempt else None for key in
                         ("attempt_id", "approach_id", "approach_title", "approach_mechanism", "pivot_reason", "activity", "obstacle", "next_lever", "updated_at")}})
    timings = None
    report = json.loads(read_text_safe(SWARM_DIR / "scripts" / "extremal_benchmark.json") or "{}")
    sample = report.get("samples", {}).get("cases 430 --exact-tier-one --arrival --operand-charge")
    if sample:
        timings = {"cost_cap": 430, "rows": sample["rows"], "output_sha256": sample["sha256"],
                   "median_ms": sample["median_ms"], "speedup": sample["launcher_speedup"],
                   "rounds": len(sample["elapsed_ms"]["python"]),
                   "cold_compile_and_run_ms": report["cold_compile_and_run_ms"]}

    batch = json.loads(read_text_safe(SWARM_DIR / "scripts" / "extremal_batch_benchmark.json") or "{}")
    throughput = None
    if batch:
        suite = batch["suite"]
        throughput = {
            "workload": "one lower-bound relaxation row count per cap and flag combination",
            "distinct_queries": batch["workload"]["distinct_queries"], "rounds": batch["workload"]["rounds"],
            "previous_per_second": suite["old_launcher_per_query"]["experiments_per_second"],
            "batch_per_second": suite["batch_launcher"]["experiments_per_second"],
            "batch_median_ms": suite["batch_launcher"]["median_ms"],
            "sustained_per_second": batch["sustained"]["median_experiments_per_second"],
            "sustained_queries": batch["sustained"]["queries_per_run"],
            "parity_queries": batch["parity"]["baseline_queries"] + batch["parity"]["hypothesis_queries"],
        }
        joint = json.loads(read_text_safe(SWARM_DIR / "scripts" / "extremal_joint_benchmark.json") or "{}")
        if joint:
            sample = joint["suite"]["caps_429_436_all_16_flag_combinations"]["copy_charge"]
            throughput["copy_charge"] = {
                "cap_range": [429, 436], "distinct_queries": 128, "batch_median_ms": sample["median_ms"],
                "experiments_per_second": sample["experiments_per_second"], "source_sha256": joint["source_sha256"],
                "reference_queries": joint["parity"]["queries"], "reference_rows": joint["parity"]["original_rows_checked"],
            }
        worker = json.loads(read_text_safe(SWARM_DIR / "scripts" / "extremal_worker_benchmark.json") or "{}")
        if worker:
            throughput["adaptive_round_trip"] = {
                **worker["resident_round_trip"], "fresh_process_median_us": worker["fresh_cached_launcher_per_query"]["median_us"],
                "empty_cache_startup_ms": worker["empty_cache_start_and_first_reply_ms"],
            }

    state = {
        "generated_at": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "lb": lb_score,
        "ub": ub_score,
        "gap": ub_score - lb_score,
        "campaign": campaign,
        "series": series,
        "progress": {"campaign": campaign, "series": series, "working_lanes": working,
                     "verification_queue": queued + evaluating, "queued_for_verification": queued,
                     "in_evaluator": evaluating, "team": team,
                     "role_count": len(roles), "team_run": run_id, "roles": roles, "other_active": other_active,
                     "experiment_timing": timings, "batch_throughput": throughput,
                     "team_parallelism": last_run["team_parallelism"] if last_run else len(roles),
                     "blockers": [dict(b, priority=i) for i, b in enumerate(blockers, 1)]},
        "snapshots": snapshots,
    }
    frontier = latest_native_frontier(attempts, snapshots[-1]["lb_sha256"])
    if frontier:
        state["progress"]["native_frontier"] = frontier
    if progress_only:
        return state
    history = record_history()
    snapshot_dir = SWARM_DIR / "snapshots" / snapshots[-1]["snapshot_id"]
    lean_files = collect_lean_files(snapshot_dir)
    naive = history[0]["ub"]
    return {
        **state,
        "branch": "swarm/matmul-4x4-lean-bounds",
        "closed_pct": round(100.0 * lb_score / ub_score, 2) if ub_score else 0.0,
        "ub_gain_vs_naive": round(100.0 * (naive - ub_score) / naive, 2),
        "hashes": verify_hashes_status(),
        "ir": analyze_ir((snapshot_dir / "best_4x4.ir").read_text(encoding="utf-8")),
        "historical_ub": history,
        "bets": bets_data["bets"],
        "closed_by_measurement": bets_data["closed"],
        "attempts": attempts,
        "dead_ends": parse_dead_ends(read_text_safe(SWARM_DIR / "DEAD_ENDS.md")),
        "lean_files": lean_files,
        "total_lean_lines": sum(f["lines"] for f in lean_files),
        "docs": {
            "CONTRACT.md": read_text_safe(SWARM_DIR / "CONTRACT.md"),
            "BRIEF.md": read_text_safe(SWARM_DIR / "BRIEF.md"),
            "GAPS.md": read_text_safe(SWARM_DIR / "GAPS.md"),
            "PRIOR_ART.md": read_text_safe(SWARM_DIR / "PRIOR_ART.md"),
            "SESSION_HANDOFF.md": read_text_safe(SWARM_DIR / "SESSION_HANDOFF.md"),
        },
    }


HTML_TEMPLATE = r"""<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>Sutro 4×4 Matmul — Agent Swarm Auto-Research Dashboard</title>
  <style>
    :root {
      color-scheme: dark;
      --paper: #08090a;
      --paper-2: #181b1d;
      --card: #111315;
      --inset: #0b0d0e;
      --ink: #f1f3f4;
      --ink-2: #c7ccd1;
      --muted: #a4abb2;
      --line: #32363a;
      --control-edge: #636a70;
      --blue: #8acbea;
      --orange: #ffab82;
      --gold: #eec875;
      --green: #7cdeb0;
      --purple: #cab2fd;
      --blue-bg: #172a34;
      --green-bg: #162d23;
      --orange-bg: #36241c;
      --gold-bg: #312a1d;
      --mono: ui-monospace, SFMono-Regular, Menlo, Monaco, Consolas, monospace;
      --serif: Georgia, "Times New Roman", serif;
      --sans: ui-sans-serif, -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif;
    }
    * { box-sizing: border-box; }
    html { scroll-behavior: smooth; }
    body {
      margin: 0;
      color: var(--ink);
      background: var(--paper);
      font: 16px/1.6 var(--sans);
    }
    code, pre, .mono { font-family: var(--mono); }
    code { padding: .1em .35em; border-radius: 5px; background: var(--paper-2); color: var(--ink); font-size: .9em; }
    a { color: var(--blue); text-decoration-thickness: 1px; text-underline-offset: 3px; }
    a:hover { color: var(--orange); }
    :focus-visible { outline: 2px solid var(--blue); outline-offset: 3px; }
    .wrap { width: min(1280px, calc(100% - 36px)); margin: 0 auto; }

    /* Top bar */
    .topbar {
      position: sticky; top: 0; z-index: 50;
      backdrop-filter: blur(12px);
      background: rgb(8 9 10 / 95%);
      border-bottom: 1px solid var(--line);
      padding: 11px 0;
    }
    .topbar-inner { display: flex; align-items: center; justify-content: space-between; gap: 16px; flex-wrap: wrap; }
    .brand { font: 700 12px/1.2 var(--mono); letter-spacing: .1em; text-transform: uppercase; display: flex; align-items: center; gap: 10px; }
    .live-dot { width: 9px; height: 9px; border-radius: 50%; background: var(--green); box-shadow: 0 0 0 4px var(--green-bg); display: inline-block; }
    .live-dot.static { background: var(--gold); box-shadow: 0 0 0 4px var(--gold-bg); }
    nav { display: flex; flex-wrap: wrap; gap: 8px 16px; align-items: center; }
    nav a { color: var(--ink-2); font: 600 12.5px var(--mono); text-decoration: none; }
    nav a:hover { color: var(--orange); }
    .btn-sm {
      padding: 5px 11px; border-radius: 999px; border: 1px solid var(--control-edge);
      background: var(--paper-2); color: var(--ink); font: 700 11px var(--mono);
      cursor: pointer; text-transform: uppercase; letter-spacing: .06em;
    }
    .btn-sm:hover { border-color: var(--blue); color: var(--blue); }

    /* Hero */
    header.hero { padding: 44px 0 28px; }
    .eyebrow { font: 700 12px/1.2 var(--mono); letter-spacing: .12em; text-transform: uppercase; color: var(--orange); margin: 0 0 12px; }
    h1 { margin: 0; font: 700 clamp(34px, 5.2vw, 64px)/.98 var(--serif); letter-spacing: -.04em; max-width: 1050px; }
    .dek { margin: 18px 0 0; max-width: 880px; font-size: 18px; color: var(--ink-2); line-height: 1.5; }

    /* KPI Strip */
    .kpi-grid { display: grid; grid-template-columns: repeat(5, minmax(0, 1fr)); gap: 14px; margin: 30px 0 24px; }
    @media (max-width: 980px) { .kpi-grid { grid-template-columns: repeat(2, 1fr); } }
    .kpi {
      padding: 20px; border: 1px solid var(--line); border-radius: 18px;
      background: var(--card);
    }
    .kpi.lb-card { border-top: 4px solid var(--green); }
    .kpi.ub-card { border-top: 4px solid var(--orange); }
    .kpi.gap-card { border-top: 4px solid var(--blue); }
    .kpi small { display: block; font: 700 11px var(--mono); text-transform: uppercase; letter-spacing: .08em; color: var(--muted); }
    .kpi strong { display: block; margin: 8px 0 6px; font: 700 clamp(28px, 3.2vw, 44px)/1 var(--serif); letter-spacing: -.03em; font-variant-numeric: tabular-nums; }
    .kpi .sub { font-size: 12.5px; color: var(--muted); }

    /* Interval Ruler */
    .ruler-box {
      padding: 24px 26px; border-radius: 20px; background: var(--card); color: var(--ink);
      margin-bottom: 34px; border: 1px solid var(--line);
    }
    .ruler-head { display: flex; justify-content: space-between; align-items: baseline; flex-wrap: wrap; gap: 12px; margin-bottom: 16px; }
    .ruler-head h3 { margin: 0; font: 700 20px var(--serif); color: var(--ink); }
    .ruler-track {
      position: relative; height: 38px; border-radius: 10px;
      background: var(--inset); overflow: hidden; border: 1px solid var(--line);
    }
    .zone-lb { position: absolute; left: 0; top: 0; bottom: 0; background: linear-gradient(90deg, #18432f, #286448); }
    .zone-gap {
      position: absolute; top: 0; bottom: 0;
      background: repeating-linear-gradient(-45deg, #33383d 0 8px, #212529 8px 16px);
      border-left: 3px solid var(--green); border-right: 3px solid var(--orange);
    }
    .zone-elim { position: absolute; top: 0; bottom: 0; right: 0; background: #583723; }
    .ruler-ticks { position: relative; height: 30px; margin-top: 8px; font: 600 11px var(--mono); color: var(--ink-2); }
    .tick { position: absolute; transform: translateX(-50%); white-space: nowrap; }

    /* Sections */
    section { scroll-margin-top: 64px; padding: 38px 0; border-top: 1px solid var(--line); }
    h2 { margin: 0 0 8px; font: 700 clamp(24px, 3vw, 36px)/1.12 var(--serif); letter-spacing: -.03em; }
    .sec-lead { margin: 0 0 22px; color: var(--muted); max-width: 860px; }

    .two-col { display: grid; grid-template-columns: minmax(0, 1.08fr) minmax(0, .92fr); gap: 18px; }
    .equal-col { display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 18px; }
    @media (max-width: 960px) { .two-col, .equal-col { grid-template-columns: minmax(0, 1fr); } }

    .panel {
      min-width: 0; overflow-wrap: anywhere;
      padding: 22px; border: 1px solid var(--line); border-radius: 18px;
      background: var(--card);
    }
    .panel h3 { margin: 0 0 12px; font: 700 19px/1.25 var(--serif); }
    #campaign-progress { margin-bottom: 22px; }
    #other-active, #blocker-list { overflow-wrap: anywhere; }
    .approach-details { display: block; margin-top: .4rem; overflow-wrap: anywhere; }
    .campaign-stats { display: grid; grid-template-columns: repeat(auto-fit,minmax(min(150px,100%),1fr)); gap: 18px; margin: 16px 0 0; }
    .campaign-stats dt { color: var(--muted); font: 12px var(--mono); }
    .campaign-stats dd { margin: 5px 0 0; font-variant-numeric: tabular-nums; }

    /* Badges */
    .badge {
      display: inline-block; padding: 3px 8px; border-radius: 999px;
      font: 700 10.5px/1.2 var(--mono); letter-spacing: .05em; text-transform: uppercase;
    }
    .badge.keep, .badge.kept, .badge.pass { color: var(--green); background: var(--green-bg); }
    .badge.funded, .badge.live { color: var(--blue); background: var(--blue-bg); }
    .badge.reject, .badge.killed { color: var(--orange); background: var(--orange-bg); }
    .badge.pending { color: var(--gold); background: var(--gold-bg); }
    .badge.lb { color: var(--green); background: var(--green-bg); border: 1px solid #376149; }
    .badge.ub { color: var(--orange); background: var(--orange-bg); border: 1px solid #674737; }

    /* Tables */
    .table-wrap { overflow-x: auto; border: 1px solid var(--line); border-radius: 14px; background: var(--card); }
    table { width: 100%; border-collapse: collapse; font-size: 13.5px; font-variant-numeric: tabular-nums; }
    th, td { padding: 10px 12px; border-bottom: 1px solid var(--line); text-align: left; vertical-align: top; }
    th { background: var(--paper-2); color: var(--muted); font: 700 10.5px var(--mono); text-transform: uppercase; letter-spacing: .07em; }
    tr:last-child td { border-bottom: 0; }
    td.num, th.num { text-align: right; white-space: nowrap; }
    tr.row-keep td { background: #142219; }
    tr.clickable { cursor: pointer; }
    tr.clickable:hover td { background: #1c2830; }

    /* Filter Pills */
    .filters { display: flex; flex-wrap: wrap; gap: 8px; margin-bottom: 16px; }
    .pill-btn {
      padding: 6px 13px; border-radius: 999px; border: 1px solid var(--control-edge);
      background: var(--paper-2); color: var(--ink-2); font: 700 11.5px var(--mono);
      cursor: pointer;
    }
    .pill-btn:hover { color: var(--ink); border-color: var(--blue); }
    .pill-btn.active { background: var(--blue-bg); color: var(--blue); border-color: var(--blue); }

    /* Bet Cards */
    .bets-grid { display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 14px; }
    @media (max-width: 920px) { .bets-grid { grid-template-columns: 1fr; } }
    .bet-card {
      padding: 18px 20px; border: 1px solid var(--line); border-radius: 16px;
      background: var(--card); display: flex; flex-direction: column; gap: 8px;
    }
    .bet-head { display: flex; justify-content: space-between; align-items: center; gap: 8px; }
    .bet-card h4 { margin: 2px 0; font: 700 16.5px/1.3 var(--serif); }
    .kv-line { font-size: 13px; color: var(--ink-2); }
    .kv-line b { font: 700 10.5px var(--mono); text-transform: uppercase; color: var(--muted); margin-right: 6px; }

    /* Architecture Flow */
    .arch-flow {
      display: grid; grid-template-columns: repeat(6, minmax(0, 1fr)); gap: 10px; margin: 16px 0 22px;
    }
    @media (max-width: 980px) { .arch-flow { grid-template-columns: repeat(2, 1fr); } }
    .arch-node {
      padding: 14px; border-radius: 14px; border: 1px solid var(--line); background: var(--paper-2);
    }
    .arch-node strong { display: block; font: 700 12px var(--mono); color: var(--blue); text-transform: uppercase; margin-bottom: 4px; }
    .arch-node span { font-size: 12.5px; color: var(--ink-2); display: block; }

    .checklist-grid { display: grid; grid-template-columns: repeat(4, minmax(0, 1fr)); gap: 12px; }
    @media (max-width: 980px) { .checklist-grid { grid-template-columns: repeat(2, 1fr); } }
    .chk-box { padding: 14px 16px; border: 1px solid var(--line); border-radius: 14px; background: var(--paper-2); }
    .chk-box h4 { margin: 0 0 8px; font: 700 12px var(--mono); text-transform: uppercase; color: var(--orange); }
    .chk-item { font-size: 12.5px; margin: 5px 0; color: var(--ink-2); }
    .chk-item::before { content: "✓ "; color: var(--green); font-weight: 800; }

    /* Tabs */
    .tab-pane { display: none; }
    .tab-pane.active { display: block; }
    pre.code-view {
      margin: 0; padding: 16px; border-radius: 13px; background: var(--inset); color: var(--ink-2);
      font: 12.5px/1.55 var(--mono); overflow-x: auto; max-height: 540px;
    }
    .ir-grid { max-height: 480px; overflow-y: auto; }
    .tier-chip {
      display: inline-block; min-width: 24px; text-align: center; padding: 1px 6px;
      border-radius: 5px; font: 700 11px var(--mono);
    }
    ::selection { background: #345966; color: var(--ink); }
    .t1 { background: var(--green-bg); color: var(--green); }
    .t2 { background: var(--blue-bg); color: var(--blue); }
    .t3 { background: #292338; color: var(--purple); }
    .t4 { background: var(--gold-bg); color: var(--gold); }
    .t5 { background: var(--orange-bg); color: var(--orange); }
    .t6 { background: #351f26; color: #f6aaba; }
    .t7 { background: #362133; color: #ecb5de; }

    footer { padding: 36px 0 60px; border-top: 1px solid var(--line); color: var(--muted); font-size: 13px; }
    @media (max-width: 600px) {
      .topbar { position: static; }
      .arch-flow, .checklist-grid, .bets-grid { grid-template-columns: minmax(0, 1fr); }
      .bet-card, .arch-node, .chk-box { overflow-wrap: anywhere; min-width: 0; }
      .brand { flex-wrap: wrap; }
    }
    .attempt-contrib-search { display:grid; gap:.3rem; margin-bottom:1rem; max-width:28rem; }
    .attempt-contrib-search label { font-weight:650; }
    .attempt-contrib-search input { width:100%; border:1px solid var(--line); border-radius:6px; background:var(--paper-2); color:var(--ink); padding:.5rem .65rem; font:inherit; }
    .attempt-contrib-count,.attempt-contrib-secondary { font-size:.85rem; color:var(--muted); }
    .attempt-contrib-item { border-top:1px solid var(--line); scroll-margin-top:6rem; min-width:0; }
    .attempt-contrib-toggle { width:100%; display:grid; grid-template-columns:minmax(0,1fr) minmax(0,2fr) auto; align-items:start; gap:.5rem 1rem; padding:.85rem .5rem; border:0; color:var(--ink); background:transparent; font:inherit; text-align:left; cursor:pointer; }
    .attempt-contrib-toggle:hover,.attempt-contrib-toggle[aria-expanded="true"] { background:var(--paper-2); }
    .attempt-contrib-toggle span,.attempt-contrib-team td { overflow-wrap:anywhere; }
    .attempt-contrib-toggle small,.attempt-contrib-summary { display:block; margin-top:.2rem; }
    .attempt-contrib-score { text-align:right; }
    .attempt-contrib-panel { border-left:2px solid var(--blue); margin:.25rem .5rem 1.25rem; padding:0 1rem; overflow-wrap:anywhere; }
    .attempt-contrib-panel h4 { margin:1rem 0 .3rem; }
    .attempt-contrib-panel ul,.attempt-contrib-panel ol { padding-left:1.25rem; margin:.3rem 0 .7rem; }
    .attempt-contrib-panel p,.attempt-contrib-panel dl { margin:.3rem 0; }
    .attempt-contrib-panel dt { font-weight:650; margin-top:.6rem; }
    .attempt-contrib-panel dd { margin:0; white-space:pre-wrap; }
    .attempt-contrib-panel pre { white-space:pre-wrap; overflow-wrap:anywhere; font-size:.8rem; }
    .attempt-contrib-meta { display:flex; flex-wrap:wrap; gap:.5rem 1rem; margin-top:1rem; }
    @media (max-width:700px) {
      .attempt-contrib-toggle { grid-template-columns:minmax(0,1fr) auto; }
      .attempt-contrib-toggle > :nth-child(2) { grid-row:2; grid-column:1/-1; }
      .attempt-contrib-team thead { position:absolute; width:1px; height:1px; overflow:hidden; clip-path:inset(50%); }
      .attempt-contrib-team, .attempt-contrib-team tbody, .attempt-contrib-team tr { display:block; }
      .attempt-contrib-team tr { border-bottom:1px solid var(--line); padding:.5rem; }
      .attempt-contrib-team td { display:grid; grid-template-columns:6.2rem minmax(0,1fr); gap:.5rem; padding:.25rem; border:0; }
      .attempt-contrib-team td::before { content:attr(data-label); font-size:.8rem; color:var(--muted); }
      .attempt-contrib-item { scroll-margin-top:1rem; }
    }
  </style>
</head>
<body>
  <div class="topbar">
    <div class="wrap topbar-inner">
      <div class="brand">
        <span id="live-dot" class="live-dot"></span>
        <span>SUTRO MATMUL 4×4 · SWARM PLAYBOOK LOOP</span>
        <span id="poll-label" class="badge live">INITIALIZING</span>
      </div>
      <nav>
        <a href="#bounds">Bounds</a>
        <a href="#team">Team</a>
        <a href="#playbook">Playbook</a>
        <a href="#gaps">Gap Table</a>
        <a href="#bets">Bets</a>
        <a href="#attempts">Attempts</a>
        <a href="#snapshots">Snapshots</a>
        <a href="#explorer">IR &amp; Lean Explorer</a>
        <button class="btn-sm" onclick="refreshNow()">Refresh Now</button>
      </nav>
    </div>
  </div>

  <div class="wrap">
    <header class="hero" id="bounds">
      <p class="eyebrow">Juraj Selep Agent Swarm Optimization Playbook · Simplified Bill Dally Spatial Model (v0)</p>
      <h1>Closing the 4×4 Matrix Multiplication Cost Interval <code>[LB, UB]</code></h1>
      <p class="dek">
        Autonomous multi-lane research loop pairing <b>unconditional pure-kernel Lean 4 lower-bound proofs</b>
        (<code>∀ p, ValidMatmul4x4 p → p.cost ≥ LB</code>) with <b>exact symbolic &amp; combinatorial upper-bound synthesis</b>
        (<code>matmul.score_4x4(ir) = UB</code>) under a SHA-256-locked zero-noise evaluator.
      </p>

      <div class="kpi-grid">
        <div class="kpi lb-card">
          <small>Certified Lower Bound (LB)</small>
          <strong id="kpi-lb">—</strong>
          <div class="sub" id="kpi-lb-sub">Pure Lean 4 kernel theorem</div>
        </div>
        <div class="kpi ub-card">
          <small>Certified Upper Bound (UB)</small>
          <strong id="kpi-ub">—</strong>
          <div class="sub" id="kpi-ub-sub">Exact symbolic Z[x] verified IR</div>
        </div>
        <div class="kpi gap-card">
          <small>Remaining Interval Gap</small>
          <strong id="kpi-gap">—</strong>
          <div class="sub" id="kpi-closed">Closing [LB, UB]</div>
        </div>
        <div class="kpi">
          <small>Swarm Attempts &amp; Snapshots</small>
          <strong id="kpi-attempts">—</strong>
          <div class="sub" id="kpi-snaps">Frozen git-committed snapshots</div>
        </div>
        <div class="kpi">
          <small>Evaluator &amp; Anti-Cheat</small>
          <strong id="kpi-eval">v1.0.0</strong>
          <div class="sub" id="kpi-hashes">A/A noise ±0 · Hashes locked</div>
        </div>
      </div>

      <div class="ruler-box">
        <div class="ruler-head">
          <h3>Certified read cost and the naive baseline</h3>
          <span class="mono" style="font-size:12.5px;color:var(--ink-2)" id="ruler-caption"></span>
        </div>
        <div class="ruler-track" id="ruler-track"></div>
        <div class="ruler-ticks" id="ruler-ticks"></div>
      </div>

      <div class="two-col">
        <div class="panel">
          <h3>Interval Convergence Trajectory (LB Climb vs UB Descent)</h3>
          <div id="conv-chart"></div>
        </div>
        <div class="panel">
          <h3>Locked Verification &amp; Axiom Audit</h3>
          <div id="audit-box"></div>
        </div>
      </div>
    </header>

    <section id="team">
      <h2>Team progress</h2>
      <div id="campaign-progress" class="panel" hidden></div>
      <details id="series-windows" hidden><summary>Window history</summary><ol id="series-window-list"></ol></details>
      <p class="sec-lead" id="team-summary"></p>
      <div class="table-wrap" id="team-table"></div>
      <div id="other-active" aria-live="polite"></div>
      <p id="experiment-timing" hidden></p>
      <p id="batch-throughput" hidden></p>
      <div id="native-frontier" hidden></div>
      <p><a href="#attempts">Browse work from every attempt</a></p>
      <h3>Biggest open questions</h3>
      <p id="no-blockers" hidden>No measured blocker has been reported for the current proof or program.</p>
      <ol id="blocker-list"></ol>
      <a href="/api/progress">Progress API (JSON)</a>
    </section>
    <section id="playbook">
      <h2>Auto-Research Playbook System &amp; 21-Gate Checklist</h2>
      <p class="sec-lead">
        Agents only propose changes inside isolated <code>attempts/attempt_NNNN_lane/</code> folders;
        <code>harness.py</code> holds the exclusive <code>.eval.lock</code>, runs interleaved <code>K</code>-copy evaluations via
        <code>.locked_eval/evaluator.py</code>, enforces the Keep Rule, and freezes snapshots into <code>BEST/</code>.
      </p>
      <div class="arch-flow">
        <div class="arch-node"><strong>1. Contract</strong><span><code>CONTRACT.md</code> fixes exact LB/UB commands, pure-kernel rules &amp; stop criteria.</span></div>
        <div class="arch-node"><strong>2. Evaluator</strong><span><code>evaluator.py v1.0.0</code>: SHA-256 lock, 20×2 poisoned fuzzer, sandboxed <code>lake build</code>.</span></div>
        <div class="arch-node"><strong>3. Fresh Worker</strong><span>1 lever per attempt in private folder; reads <code>GAPS</code>, <code>BETS</code>, <code>DEAD_ENDS</code>, <code>PRIOR_ART</code>.</span></div>
        <div class="arch-node"><strong>4. Keep Rule</strong><span><code>fcntl.flock</code> + interleaved control/candidate runs; zero AI judgment.</span></div>
        <div class="arch-node"><strong>5. Integrator</strong><span>Merges UB IR + LB Lean proof, runs <code>--mode full</code> &amp; checks <code>LB ≤ UB</code>.</span></div>
        <div class="arch-node"><strong>6. Memory Files</strong><span>Immutable <code>ATTEMPTS.log</code>, <code>SNAPSHOTS.jsonl</code>, git auto-commits.</span></div>
      </div>
      <div class="checklist-grid">
        <div class="chk-box">
          <h4>Before Optimization</h4>
          <div class="chk-item">Contract written as runnable command</div>
          <div class="chk-item">Calibrated bit-exact on all 10 repo IRs</div>
          <div class="chk-item">A/A noise band measured (spread = 0)</div>
          <div class="chk-item">7 broken UB/LB artifacts rejected</div>
          <div class="chk-item">Evaluator <code>chmod 555</code> + SHA-256 locked</div>
        </div>
        <div class="chk-box">
          <h4>Before First Worker</h4>
          <div class="chk-item">All 10 prior 4×4 solutions scored</div>
          <div class="chk-item"><code>best_667.ir</code> assembled as UB base</div>
          <div class="chk-item"><code>PRIOR_ART.md</code> cited &amp; maintained</div>
          <div class="chk-item"><code>GAPS.md</code> Abel + UB stages measured</div>
          <div class="chk-item"><code>BETS.md</code> ranked with kill rules</div>
        </div>
        <div class="chk-box">
          <h4>The Worker Loop</h4>
          <div class="chk-item">Fresh isolated agent per attempt</div>
          <div class="chk-item"><code>.eval.lock</code> serializes runs</div>
          <div class="chk-item">Keep Rule rejects no-op changes</div>
          <div class="chk-item">Only <code>harness.py</code> writes <code>BEST/</code></div>
          <div class="chk-item">Disjoint UB/LB lanes + full integrator</div>
        </div>
        <div class="chk-box">
          <h4>Operating Discipline</h4>
          <div class="chk-item">40-line 6-key <code>REPORT.md</code> enforced</div>
          <div class="chk-item">Dead-ends name exact build &amp; score</div>
          <div class="chk-item">Pure Lean axioms checked every build</div>
          <div class="chk-item">Automatic git snapshot commits</div>
          <div class="chk-item">Live telemetry &amp; stall detection</div>
        </div>
      </div>
    </section>

    <section id="gaps">
      <h2>Measured Gap Table (<code>GAPS.md</code> &amp; Live Artifact Telemetry)</h2>
      <p class="sec-lead">
        Exact Abel summation <code>⌈√a⌉ = ∑_{S ∈ {0,1,4,9,16,25,36}} 1[a &gt; S]</code> decomposes total Dally cost into slow-memory reads
        outside scratchpads of capacity <code>S</code>, alongside the UB operational stage breakdown and live-register pressure curve.
      </p>
      <div class="equal-col">
        <div class="panel">
          <h3>LB Abel Scratchpad Decomposition on <code>BEST/best_4x4.ir</code></h3>
          <div class="table-wrap" id="abel-table"></div>
          <div id="abel-bars" style="margin-top:16px"></div>
        </div>
        <div class="panel">
          <h3>UB Stage Costs &amp; Live Register Pressure Across 132 Ops</h3>
          <div class="table-wrap" id="ub-stage-table"></div>
          <div id="liveness-chart" style="margin-top:16px"></div>
        </div>
      </div>
    </section>

    <section id="bets">
      <h2>Ranked Portfolio of Bets (<code>BETS.md</code>)</h2>
      <p class="sec-lead">Every funded bet targets a specific measured row in <code>GAPS.md</code> with an explicit probe and pre-registered kill rule.</p>
      <div class="filters" id="bet-filters">
        <button class="pill-btn active" onclick="setBetFilter('ALL', this)">All Bets</button>
        <button class="pill-btn" onclick="setBetFilter('LB', this)">LB Lanes (Higher is Better)</button>
        <button class="pill-btn" onclick="setBetFilter('UB', this)">UB Lanes (Lower is Better)</button>
        <button class="pill-btn" onclick="setBetFilter('kept', this)">Kept Wins</button>
        <button class="pill-btn" onclick="setBetFilter('funded', this)">Active / Funded</button>
        <button class="pill-btn" onclick="setBetFilter('killed', this)">Killed</button>
      </div>
      <div class="bets-grid" id="bets-grid"></div>
      <div class="panel" style="margin-top:18px">
        <h3>Not Funded: Closed by Measurement (Step 3d Probes)</h3>
        <ul id="closed-list" style="margin:0;padding-left:20px;color:var(--ink-2)"></ul>
      </div>
    </section>

    <section id="attempts">
      <h2>Attempt history</h2>
      <div class="attempt-contrib-search">
        <label for="attempt-query">Find a worker, role or lane</label>
        <input id="attempt-query" type="search" list="attempt-options" autocomplete="off" oninput="renderAttempts(STATE)">
        <datalist id="attempt-options"></datalist>
      </div>
      <div class="filters" id="attempt-filters">
        <button class="pill-btn active" onclick="setAttemptFilter('ALL', this)">All Attempts</button>
        <button class="pill-btn" onclick="setAttemptFilter('KEEP', this)">Kept Only</button>
        <button class="pill-btn" onclick="setAttemptFilter('LB', this)">LB Attempts</button>
        <button class="pill-btn" onclick="setAttemptFilter('UB', this)">UB Attempts</button>
      </div>
      <p class="attempt-contrib-count" id="attempt-count" role="status"></p>
      <div id="attempts-table"></div>
    </section>

    <section id="snapshots">
      <h2>Integrated Snapshot Ledger (<code>SNAPSHOTS.jsonl</code>) &amp; Dead Ends</h2>
      <div class="two-col">
        <div class="panel">
          <h3>Frozen Certified Snapshots</h3>
          <div class="table-wrap" id="snapshots-table"></div>
        </div>
        <div class="panel">
          <h3>Structured Dead Ends (<code>DEAD_ENDS.md</code>)</h3>
          <div id="dead-ends-box" style="max-height:420px;overflow-y:auto;display:flex;flex-direction:column;gap:10px"></div>
        </div>
      </div>
    </section>

    <section id="explorer">
      <h2>Artifact &amp; Shared Memory Explorer</h2>
      <div class="filters" id="explorer-tabs">
        <button class="pill-btn active" onclick="switchTab('tab-ir', this)">BEST/best_4x4.ir Trace</button>
        <button class="pill-btn" onclick="switchTab('tab-lean', this)">Lean 4 Proof Suite</button>
        <button class="pill-btn" onclick="switchTab('tab-contract', this)">CONTRACT.md &amp; BRIEF.md</button>
        <button class="pill-btn" onclick="switchTab('tab-prior', this)">PRIOR_ART.md</button>
      </div>

      <div id="tab-ir" class="tab-pane active panel">
        <h3>Interactive Step-by-Step <code>BEST/best_4x4.ir</code> Cost &amp; Tier Inspector</h3>
        <p class="mono" style="font-size:12px;color:var(--muted)" id="ir-summary-line"></p>
        <div class="table-wrap ir-grid" id="ir-trace-table"></div>
      </div>

      <div id="tab-lean" class="tab-pane panel">
        <h3>Pure-Kernel Lean 4 Formalization &amp; Lower Bound Proofs (<span id="lean-loc"></span> lines)</h3>
        <div class="filters" id="lean-file-btns"></div>
        <div id="lean-meta" style="margin-bottom:10px;font-size:13px;color:var(--muted)"></div>
        <pre class="code-view" id="lean-code-view"></pre>
      </div>

      <div id="tab-contract" class="tab-pane panel">
        <div class="equal-col">
          <div>
            <h3>Optimization Contract (<code>CONTRACT.md</code>)</h3>
            <pre class="code-view" id="doc-contract"></pre>
          </div>
          <div>
            <h3>Worker Standing Brief (<code>BRIEF.md</code>)</h3>
            <pre class="code-view" id="doc-brief"></pre>
          </div>
        </div>
      </div>

      <div id="tab-prior" class="tab-pane panel">
        <h3>Prior Art &amp; Mathematical Literature (<code>PRIOR_ART.md</code>)</h3>
        <pre class="code-view" id="doc-prior"></pre>
      </div>
    </section>

    <footer>
      Sutro Group Energy-Efficient Computing Benchmark · 4×4 Matmul Swarm Campaign (`swarm_4x4/`) ·
      Last state timestamp: <code id="footer-ts">—</code>
    </footer>
  </div>

  <script id="embedded-state" type="application/json">__EMBEDDED_JSON__</script>
  <script>
    let STATE = JSON.parse(document.getElementById('embedded-state').textContent);
    let betFilter = 'ALL';
    let attemptFilter = 'ALL';
    let expandedAttempts = new Set();
    let selectedLeanIdx = 2;

    function esc(s) {
      return String(s ?? '').replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;');
    }

    function badgeClass(s) {
      const k = String(s).toLowerCase();
      if (k.includes('keep') || k === 'kept') return 'keep';
      if (k.includes('fund') || k.includes('in_progress')) return 'funded';
      if (k.includes('pend')) return 'pending';
      return 'reject';
    }

    function renderAll() {
      const S = STATE;
      document.getElementById('kpi-lb').textContent = S.lb;
      document.getElementById('kpi-lb-sub').textContent = `Lean 4 proved (${S.total_lean_lines.toLocaleString()} LOC, pure kernel)`;
      document.getElementById('kpi-ub').textContent = S.ub;
      document.getElementById('kpi-ub-sub').textContent = `-${S.ub_gain_vs_naive}% vs naive (${S.ir.num_ops} ops, max addr ${S.ir.max_addr})`;
      document.getElementById('kpi-gap').textContent = S.gap;
      document.getElementById('kpi-closed').textContent = `${S.closed_pct}% of [0, ${S.ub}] closed from below`;
      document.getElementById('kpi-attempts').textContent = `${S.attempts.length} / ${S.snapshots.length}`;
      document.getElementById('kpi-snaps').textContent = `${S.attempts.length} attempts · ${S.snapshots.length} kept snapshots`;
      document.getElementById('kpi-eval').textContent = `v${S.hashes.evaluator_version || '1.0.0'}`;
      document.getElementById('kpi-hashes').textContent = S.hashes.ok ? 'SHA-256 Golden Hashes OK · A/A ±0' : 'WARNING: Hash mismatch';
      document.getElementById('footer-ts').textContent = S.generated_at;

      // Scale against the official naive witness.
      const maxScale = S.historical_ub[0].ub;
      const lbPct = (S.lb / maxScale) * 100;
      const ubPct = (S.ub / maxScale) * 100;
      document.getElementById('ruler-caption').textContent =
        `Certified: ${S.lb} ≤ Optimal 4×4 Cost ≤ ${S.ub} (Remaining uncertainty: ${S.gap} read-cost units)`;
      document.getElementById('ruler-track').innerHTML = `
        <div class="zone-lb" style="width:${lbPct}%"></div>
        <div class="zone-gap" style="left:${lbPct}%;width:${ubPct - lbPct}%"></div>
        <div class="zone-elim" style="left:${ubPct}%"></div>
      `;
      const marks = [
        {v: 0, lbl: '0'},
        {v: 187, lbl: '187'},
        {v: S.lb, lbl: `LB=${S.lb}`, hi: 'var(--green)'},
        {v: S.ub, lbl: `UB=${S.ub}`, hi: 'var(--orange)'},
        {v: maxScale, lbl: String(maxScale)}
      ];
      document.getElementById('ruler-ticks').innerHTML = marks.map(m => {
        const p = Math.min(98.5, Math.max(1.5, (m.v / maxScale) * 100));
        const st = m.hi ? `color:${m.hi};font-weight:800` : '';
        return `<span class="tick" style="left:${p}%;${st}">▲ ${esc(m.lbl)}</span>`;
      }).join('');

      // Convergence SVG
      renderConvergenceChart(S);
      renderCampaign(S.progress.campaign, S.progress.series, S.lb, S.ub);
      const roles = S.progress.roles;
      document.getElementById('team-summary').textContent = `${roles.filter(r => r.side === 'lower').length} lower-bound roles · ${roles.filter(r => r.side === 'upper').length} upper-bound roles · ${S.progress.working_lanes} working · ${S.progress.queued_for_verification} queued for verification · ${S.progress.in_evaluator} verifying · Parallel worker limit ${S.progress.team_parallelism}`;
      const byId = new Map(S.attempts.map(a => [a.attempt_id, a]));
      const teamRows = roles.map(r => {
        const a = byId.get(r.attempt_id);
        const people = a ? researcherNames(a).join(', ') : '';
        return `<tr><td data-label="Role"><span><strong>${esc(r.role)}</strong><br><small>${esc(people || r.lane)}</small></span></td>
          <td data-label="Attempt">${r.attempt_id ? attemptLink(r.attempt_id, 'team-attempt') : '—'}</td>
          <td data-label="Status"><span>${statusBadge(r.status)}<br><small>${esc(r.updated_at ? r.updated_at.slice(11, 19) + ' UTC' : '')}</small></span></td>
          <td data-label="Latest work">${esc(r.activity || r.task)}${approachDetails(r)}</td><td data-label="Obstacle">${esc(r.obstacle || '—')}</td></tr>`;
      }).join('');
      updateMarkup('team-table', `<table class="attempt-contrib-team"><thead><tr><th>Role and worker</th><th>Attempt</th><th>Status</th><th>Latest work</th><th>Reported obstacle</th></tr></thead><tbody>${teamRows}</tbody></table>`);
      updateMarkup('other-active', (S.progress.other_active || []).map(a =>
        `<p><a href="#attempt-${Number(a.attempt_id)}">Attempt #${Number(a.attempt_id)}</a> · ${esc(a.workers.join(', '))} · ${statusBadge(a.status)}<br>${esc(a.activity)}${approachDetails(a)}</p>`).join(''));
      const timing = S.progress.experiment_timing;
      const timingLine = document.getElementById('experiment-timing');
      timingLine.hidden = !timing;
      if (timing) timingLine.textContent = `Cost-${timing.cost_cap} search · ${timing.median_ms.rust_launcher.toFixed(1)} ms in cached Rust · ${(timing.median_ms.python/1000).toFixed(2)} s in Python. Both produced the same ${timing.rows} rows over ${timing.rounds} paired runs. First Rust build and run took ${Math.round(timing.cold_compile_and_run_ms)} ms.`;
      const batch = S.progress.batch_throughput;
      const batchLine = document.getElementById('batch-throughput');
      batchLine.hidden = !batch;
      if (batch) batchLine.textContent = `Rust batch search checked ${batch.distinct_queries} distinct lower-bound configurations in ${batch.batch_median_ms.toFixed(1)} ms on one core. Throughput rose from ${batch.previous_per_second.toLocaleString()} to ${batch.batch_per_second.toLocaleString()} experiments/s. Repeating those configurations across ${batch.sustained_queries.toLocaleString()} queries sustained ${Math.round(batch.sustained_per_second).toLocaleString()}/s. All ${batch.parity_queries} reference checks matched.`;
      if (batch?.copy_charge) {
        const q = batch.copy_charge;
        batchLine.textContent += ` With copy charges enabled at costs ${q.cap_range.join('–')}, ${q.distinct_queries} configurations took ${q.batch_median_ms.toFixed(1)} ms (${Math.round(q.experiments_per_second).toLocaleString()}/s).`;
      }
      if (batch?.adaptive_round_trip) {
        const a = batch.adaptive_round_trip;
        batchLine.textContent += ` For ${a.requests} sequential queries to a running worker, median reply time was ${a.median_us.toFixed(1)} µs and p95 was ${a.p95_us.toFixed(1)} µs.`;
      }
      renderNativeFrontier(S.progress.native_frontier);
      document.getElementById('no-blockers').hidden = S.progress.blockers.length > 0;
      updateMarkup('blocker-list', S.progress.blockers.map(b =>
        `<li><strong>${esc(b.topic)}</strong><p>${esc(b.evidence)}</p><p><b>Next</b> ${esc(b.next_probe)}</p>
          ${projectionTable(b)}
          <small>${esc(b.source_label)}${b.attempt_id ? ' · ' + attemptLink(b.attempt_id, 'blocker-attempt') : ''}${b.snapshot_id ? ' · <code>' + esc(b.snapshot_id) + '</code>' : ''}</small></li>`).join(''));
      renderAuditBox(S);
      renderGapTables(S);
      renderBets(S);
      renderAttempts(S);
      renderSnapshotsAndDeadEnds(S);
      renderExplorer(S);
    }

    function renderNativeFrontier(result) {
      document.getElementById('native-frontier').hidden = !result;
      if (!result) return;
      const proof = result.current_lower_proof ? 'Current lower-bound proof' : 'Earlier lower-bound proof';
      const number = value => typeof value === 'number' ? value.toLocaleString() : '—';
      const rows = result.caps.map(row => `<tr><td>${number(row.cap)}</td>
        <td class="num">${number(row.initial_rows)}</td><td class="num">${number(row.surviving_rows)}</td>
        <td class="num">${number(row.elapsed_ms)}</td><td>${esc(row.status)}${row.row_limit != null ? ' · ' + number(row.row_limit) + ' row cap' : ''}</td></tr>`).join('');
      const table = rows ? `<div class="table-wrap"><table aria-label="Experimental Rust lower-bound search"><thead><tr>
        <th>Cost cap</th><th class="num">Initial rows</th><th class="num">Surviving rows</th>
        <th class="num">Time (ms)</th><th>Status</th></tr></thead><tbody>${rows}</tbody></table></div>` : '';
      updateMarkup('native-frontier', `<h3>Experimental Rust lower-bound search</h3>
        <p>Attempt ${attemptLink(result.attempt_id, 'frontier-attempt')} · ${number(result.physical_groups_checked)} physical groups checked ·
        ${proof} <code>${esc(result.snapshot)}</code></p>${table}
        ${result.issue ? '<p><strong>Probe stopped</strong> ' + esc(result.issue) + '</p>' : ''}`);
    }

    function projectionTable(blocker) {
      if (!blocker.measurement?.caps) return '';
      const caps = Object.entries(blocker.measurement.caps);
      const columns = [];
      if (blocker.measurement.mode === 'rounded-covers') {
        for (const n of [35, 36]) {
          columns.push({title: n + ' products', value: row => row.products?.[n] ?? 0});
        }
      } else {
        const rankLoss = blocker.measurement.mode === 'rank-loss';
        const key = rankLoss ? 'r25' : 'r16_plus_r25';
        const threshold = rankLoss ? 11 : 29;
        if (caps.some(([, row]) => row[key])) {
          columns.push({title: rankLoss ? 'R25 ≥ 11' : 'R16 + R25 ≥ 29', value: row => row[key]
            ? Object.entries(row[key]).reduce((n, [v, count]) => n + (Number(v) >= threshold ? count : 0), 0)
            : '—'});
        }
      }
      const rows = caps.map(([cap, row]) =>
        `<tr><td>${esc(cap)}</td><td>${esc(row.rows)}</td>${columns.map(col => '<td>' + esc(col.value(row)) + '</td>').join('')}
          <td>${Number(row.binary_median_ms).toFixed(2)} ms</td><td>${Number(row.reference_median_ms).toFixed(2)} ms</td></tr>`).join('');
      return `<details><summary>Rust and CP-SAT measurements</summary><div class="table-wrap">
        <table><thead><tr><th>Cost cap</th><th>Tuples</th>${columns.map(col => '<th>' + esc(col.title) + '</th>').join('')}
        <th>Rust median</th><th>CP-SAT median</th></tr></thead><tbody>${rows}</tbody></table></div>
        <small>${esc(blocker.measurement_source)}</small></details>`;
    }

    function renderCampaign(c, series, lb, ub) {
      document.getElementById('campaign-progress').hidden = !c && !series;
      document.getElementById('series-windows').hidden = !series?.windows?.length;
      if (!c && !series) return;
      const utc = t => t ? t.replace('T',' ').replace('Z',' UTC') : '—';
      const epoch = t => Number.isFinite(t) ? utc(new Date(t * 1000).toISOString().slice(0,19) + 'Z') : '—';
      const signed = n => n > 0 ? '+' + n : String(n);
      const hours = c ? (c.deadline_epoch - c.start_epoch) / 3600 : null;
      const heading = series ? 'Research until the bounds meet' : (Number.isInteger(hours) ? hours + '-hour research run' : 'Research run');
      const stats = [];
      if (series) {
        const matched = series.windows.findIndex(w => w.id === c?.id);
        const window = matched >= 0 ? matched + 1 : series.current_window;
        stats.push(['Series started', epoch(series.started_epoch)], ['Window', window], ['Series status', series.status],
          ['Renewal checked', epoch(series.heartbeat_epoch)]);
        updateMarkup('series-window-list', series.windows.map(w => `<li>${esc(epoch(w.start_epoch))} to ${esc(epoch(w.deadline_epoch))}
          · Starting bounds ${esc(w.baseline_lb)}–${esc(w.baseline_ub)}</li>`).join(''));
      }
      const minutes = c ? Math.ceil(c.seconds_remaining / 60) : 0;
      if (c) stats.push(
        [series ? 'Window started' : 'Started', utc(c.starts_at)], [series ? 'Window ends' : 'Search deadline', utc(c.deadline)],
        [series ? 'Time left in window' : 'Time remaining', Math.floor(minutes / 60) + 'h ' + (minutes % 60) + 'm'],
        ['Waves completed', c.waves_completed + ' of ' + c.waves_started],
        ['Attempts finished', c.attempts_completed + ' of ' + c.attempts_started + ' · ' + c.kept_attempts + ' kept'],
        ['Certified interval', c.certified_lb + '–' + c.certified_ub + ' (from ' + c.baseline_lb + '–' + c.baseline_ub + ')'],
        ['Change in bounds', 'Lower ' + signed(c.lower_bound_gain) + ' · upper ' + signed(-c.upper_bound_gain)],
        ['Supervisor heartbeat', utc(c.heartbeat_at)]
      );
      if (c?.next_retry_at) stats.push(['Next retry', utc(c.next_retry_at)]);
      const recovery = c?.recovery;
      if (recovery?.attempt_ids) {
        stats.push(['Interrupted attempts', recovery.attempt_ids.length],
          ['Saved reports', recovery.saved_report_ids.length + ' of ' + recovery.attempt_ids.length],
          ['Recovery decisions', recovery.decisions + ' of ' + recovery.attempt_ids.length]);
        if (recovery.current_attempt_id) stats.push(['Checking saved report', '#' + recovery.current_attempt_id]);
        if (recovery.latest_decision_at) stats.push(['Latest recovery decision', utc(recovery.latest_decision_at)]);
        if (recovery.missing_report_ids.length) stats.push(['Missing reports', recovery.missing_report_ids.map(n => '#' + n).join(', ')]);
      } else if (c?.last_recovery?.finished_epoch) {
        const r = c.last_recovery;
        stats.push(['Last recovered wave', r.wave + ' · ' + r.decisions + ' decisions · ' + epoch(r.finished_epoch)]);
        if (r.missing_report_ids?.length) stats.push(['Missing reports at recovery', r.missing_report_ids.map(n => '#' + n).join(', ')]);
      }
      const oom = series?.last_service_oom;
      const incident = oom ? `<p><strong>Last service interruption</strong> ${esc(epoch(oom.epoch))} ·
        The out-of-memory killer terminated a process in the campaign service. <small>${esc(oom.source)} · ${esc(oom.unit)}</small></p>` : '';
      const phase = [c?.status, c?.phase].filter(Boolean).map(esc).join(' · ');
      const renewal = !series ? '' : (lb === ub ? `The certified bounds meet at ${esc(lb)}.` :
        `The supervisor renews each ${esc(series.window_hours)}-hour window until the certified bounds meet.`);
      updateMarkup('campaign-progress', `<h3>${heading}</h3>${renewal ? `<p>${renewal}</p>` : ''}${phase ? `<p>${phase}</p>` : ''}
        <dl class="campaign-stats">${stats.map(([label, value]) => `<div><dt>${esc(label)}</dt><dd>${esc(value)}</dd></div>`).join('')}</dl>
        ${incident}${c?.last_issue ? `<p><strong>Last issue</strong> ${esc(c.last_issue)}</p>` : ''}`);
    }

    function renderConvergenceChart(S) {
      const W = 580, H = 250, padL = 44, padR = 20, padT = 18, padB = 34;
      const ubPts = S.historical_ub.map((h, i) => ({x: i, y: h.ub, lbl: `${h.label} (${h.ub})`}));
      const baseIdx = ubPts.length - 1;
      const lbPts = [{x: baseIdx, y: 0, lbl: 'Start LB=0'}];
      S.snapshots.forEach((sn, idx) => {
        lbPts.push({x: baseIdx + idx + 1, y: sn.lb_score, lbl: `Attempt #${sn.attempt_id}: LB=${sn.lb_score}`});
        ubPts.push({x: baseIdx + idx + 1, y: sn.ub_score, lbl: `Attempt #${sn.attempt_id}: UB=${sn.ub_score}`});
      });
      const maxX = Math.max(ubPts[ubPts.length - 1].x, 1);
      const sx = x => padL + (x / maxX) * (W - padL - padR);
      const sy = y => padT + (1 - y / S.historical_ub[0].ub) * (H - padT - padB);

      const ubPath = ubPts.map((p, i) => `${i===0?'M':'L'}${sx(p.x).toFixed(1)},${sy(p.y).toFixed(1)}`).join(' ');
      const lbPath = lbPts.map((p, i) => `${i===0?'M':'L'}${sx(p.x).toFixed(1)},${sy(p.y).toFixed(1)}`).join(' ');

      let grid = '';
      [0, 300, 600, 900, 1200].forEach(yv => {
        const yy = sy(yv).toFixed(1);
        grid += `<line x1="${padL}" y1="${yy}" x2="${W-padR}" y2="${yy}" stroke="var(--line)" stroke-dasharray="3,3"/>`;
        grid += `<text x="${padL-8}" y="${Number(yy)+4}" text-anchor="end" font-family="monospace" font-size="10" fill="var(--muted)">${yv}</text>`;
      });

      const ubDots = ubPts.map(p => `<circle cx="${sx(p.x).toFixed(1)}" cy="${sy(p.y).toFixed(1)}" r="4" fill="var(--orange)"><title>${esc(p.lbl)}</title></circle>`).join('');
      const lbDots = lbPts.map(p => `<circle cx="${sx(p.x).toFixed(1)}" cy="${sy(p.y).toFixed(1)}" r="4.5" fill="var(--green)"><title>${esc(p.lbl)}</title></circle>`).join('');

      const lastUb = ubPts[ubPts.length - 1];
      const lastLb = lbPts[lbPts.length - 1];

      document.getElementById('conv-chart').innerHTML = `
        <svg viewBox="0 0 ${W} ${H}" width="100%" height="auto" role="img">
          ${grid}
          <path d="${ubPath}" fill="none" stroke="var(--orange)" stroke-width="2.6"/>
          <path d="${lbPath}" fill="none" stroke="var(--green)" stroke-width="2.8"/>
          ${ubDots}${lbDots}
          <text x="${sx(lastUb.x)-6}" y="${sy(lastUb.y)-10}" text-anchor="end" font-family="monospace" font-weight="700" font-size="11" fill="var(--orange)">UB = ${lastUb.y}</text>
          <text x="${sx(lastLb.x)-6}" y="${sy(lastLb.y)+16}" text-anchor="end" font-family="monospace" font-weight="700" font-size="11" fill="var(--green)">LB = ${lastLb.y}</text>
          <text x="${(padL+W-padR)/2}" y="${H-6}" text-anchor="middle" font-family="monospace" font-size="10.5" fill="var(--muted)">Historical Priors (0..${baseIdx}) → Certified Swarm Snapshots</text>
        </svg>
      `;
    }

    function renderAuditBox(S) {
      const hRows = Object.entries(S.hashes.details || {}).map(([k, v]) => `
        <tr>
          <td><code>${esc(k)}</code></td>
          <td><code>${esc(v.sha256)}…</code></td>
          <td><span class="badge ${v.ok?'pass':'reject'}">${v.ok?'LOCKED':'TAMPER'}</span></td>
        </tr>
      `).join('');
      document.getElementById('audit-box').innerHTML = `
        <div class="table-wrap" style="margin-bottom:12px">
          <table>
            <thead><tr><th>Protected File</th><th>SHA-256 Prefix</th><th>Integrity</th></tr></thead>
            <tbody>${hRows}</tbody>
          </table>
        </div>
        <div style="font-size:13px;color:var(--ink-2)">
          <div><b>Allowed Lean 4 Kernel Axioms:</b> <code>propext</code>, <code>Classical.choice</code>, <code>Quot.sound</code></div>
          <div style="margin-top:4px"><b>Blocked Soundness Bypasses:</b> <code>sorryAx</code>, custom <code>axiom</code>, <code>Lean.ofReduceBool</code> (<code>native_decide</code>), <code>unsafe</code></div>
          <div style="margin-top:4px"><b>Best IR SHA-256:</b> <code>${esc((S.ir.sha256||'').slice(0,24))}…</code></div>
          <div style="margin-top:4px"><b>Check Command:</b> <code>swarm_4x4/.venv/bin/python swarm_4x4/.locked_eval/evaluator.py --mode full</code></div>
        </div>
      `;
    }

    function renderGapTables(S) {
      const tiers = S.ir.abel_tiers || [];
      document.getElementById('abel-table').innerHTML = `
        <table>
          <thead>
            <tr>
              <th>Threshold <code>&gt;S</code></th>
              <th class="num">Non-Mul QZ (<code>N_S</code>)</th>
              <th class="num">Mul QZ (<code>M_S</code>)</th>
              <th class="num">Quad (<code>QNZ_S</code>)</th>
              <th class="num">Exit (<code>&gt;S</code>)</th>
              <th class="num"><code>best_${S.ub}</code> Reads</th>
            </tr>
          </thead>
          <tbody>
            ${tiers.map(r => `
              <tr>
                <td><code>a &gt; ${r.S}</code></td>
                <td class="num">${r.N_S}</td>
                <td class="num">${r.M_S}</td>
                <td class="num">${r.QNZ_S}</td>
                <td class="num">${r.Exit_S}</td>
                <td class="num"><b>${r.Total_S}</b></td>
              </tr>
            `).join('')}
            <tr class="row-keep">
              <td><b>Sum (= Cost)</b></td>
              <td class="num">${tiers.reduce((a,r)=>a+r.N_S,0)}</td>
              <td class="num">${tiers.reduce((a,r)=>a+r.M_S,0)}</td>
              <td class="num">${tiers.reduce((a,r)=>a+r.QNZ_S,0)}</td>
              <td class="num">${tiers.reduce((a,r)=>a+r.Exit_S,0)}</td>
              <td class="num"><b>${S.ub}</b></td>
            </tr>
          </tbody>
        </table>
      `;

      // Tier distribution bars
      const hist = S.ir.tier_read_hist || {};
      const tierInfo = [
        {t:1, rng:'1'}, {t:2, rng:'2..4'}, {t:3, rng:'5..9'}, {t:4, rng:'10..16'},
        {t:5, rng:'17..25'}, {t:6, rng:'26..36'}, {t:7, rng:'37..49'}
      ];
      document.getElementById('abel-bars').innerHTML = `
        <div style="font:700 11px var(--mono);color:var(--muted);text-transform:uppercase;margin-bottom:6px">Read Count by Cost Tier t = ⌈√a⌉ in BEST/best_4x4.ir</div>
        ${tierInfo.map(ti => {
          const cnt = hist[String(ti.t)] || 0;
          const pct = Math.min(100, (cnt / 90) * 100);
          return `<div style="display:flex;align-items:center;gap:8px;margin:4px 0;font-size:12px">
            <span class="tier-chip t${ti.t}" style="width:78px">T${ti.t} (${ti.rng})</span>
            <div style="flex:1;height:12px;background:var(--line);border-radius:6px;overflow:hidden">
              <div style="width:${pct}%;height:100%;background:var(--blue)"></div>
            </div>
            <span class="mono" style="width:92px;text-align:right">${cnt} × ${ti.t} = <b>${cnt*ti.t}</b></span>
          </div>`;
        }).join('')}
      `;

      // UB stage table
      const oc = S.ir.op_costs || {};
      const cnts = S.ir.op_counts || {};
      const stages = Object.entries(cnts).map(([k, ops]) => ({
        k, ops, reads: ops * (k === 'copy' ? 1 : 2), cost: oc[k]
      }));
      stages.push({k: 'exit', ops: S.ir.outputs.length, reads: S.ir.outputs.length, cost: oc.exit});
      document.getElementById('ub-stage-table').innerHTML = `
        <table>
          <thead><tr><th>Stage</th><th class="num">Ops</th><th class="num">Reads</th><th class="num">Cost</th></tr></thead>
          <tbody>
            ${stages.map(st => `
              <tr>
                <td><code>${st.k}</code></td>
                <td class="num">${st.ops}</td>
                <td class="num">${st.reads}</td>
                <td class="num"><b>${st.cost}</b></td>
              </tr>
            `).join('')}
          </tbody>
        </table>
      `;

      // Liveness SVG
      const lc = S.ir.live_curve || [];
      if (lc.length) {
        const W = 520, H = 145, pL = 34, pR = 12, pT = 14, pB = 24;
        const sx = i => pL + (i / (lc.length - 1)) * (W - pL - pR);
        const sy = v => pT + (1 - (v - 14) / (40 - 14)) * (H - pT - pB);
        const pts = lc.map((v, i) => `${i===0?'M':'L'}${sx(i).toFixed(1)},${sy(v).toFixed(1)}`).join(' ');
        const y36 = sy(36).toFixed(1);
        document.getElementById('liveness-chart').innerHTML = `
          <div style="font:700 11px var(--mono);color:var(--muted);text-transform:uppercase;margin-bottom:4px">Live SSA Values Across Steps 1..${lc.length} (Peak = ${S.ir.max_live}; Tier-6 Cap = 36)</div>
          <svg viewBox="0 0 ${W} ${H}" width="100%" height="auto">
            <line x1="${pL}" y1="${y36}" x2="${W-pR}" y2="${y36}" stroke="var(--orange)" stroke-dasharray="4,3"/>
            <text x="${W-pR-4}" y="${Number(y36)-4}" text-anchor="end" font-family="monospace" font-size="9.5" fill="var(--orange)">Tier 6 Cap (36 addrs)</text>
            <path d="${pts}" fill="none" stroke="var(--blue)" stroke-width="2"/>
            <text x="${pL-5}" y="${sy(36)+3}" text-anchor="end" font-family="monospace" font-size="9.5" fill="var(--muted)">36</text>
            <text x="${pL-5}" y="${sy(24)+3}" text-anchor="end" font-family="monospace" font-size="9.5" fill="var(--muted)">24</text>
            <text x="${(pL+W-pR)/2}" y="${H-4}" text-anchor="middle" font-family="monospace" font-size="9.5" fill="var(--muted)">Instruction Step (0 → ${lc.length})</text>
          </svg>
        `;
      }
    }

    function setBetFilter(f, btn) {
      betFilter = f;
      document.querySelectorAll('#bet-filters .pill-btn').forEach(b => b.classList.remove('active'));
      btn.classList.add('active');
      renderBets(STATE);
    }

    function renderBets(S) {
      const filtered = (S.bets || []).filter(b => {
        if (betFilter === 'ALL') return true;
        if (betFilter === 'LB' || betFilter === 'UB') return b.side === betFilter;
        return b.status === betFilter;
      });
      document.getElementById('bets-grid').innerHTML = filtered.map(b => `
        <div class="bet-card">
          <div class="bet-head">
            <div>
              <span class="badge ${b.side.toLowerCase()}">${esc(b.id)}</span>
              <code style="margin-left:6px;font-size:11.5px">${esc(b.owner)}</code>
            </div>
            <span class="badge ${badgeClass(b.status)}">${esc(b.status_raw)}</span>
          </div>
          <h4>${esc(b.title)}</h4>
          <div class="kv-line"><b>Bottleneck</b>${esc(b.bottleneck)}</div>
          <div class="kv-line"><b>Mechanism</b>${esc(b.mechanism)}</div>
          <div class="kv-line"><b>Expected</b>${esc(b.expected)}</div>
          <div class="kv-line"><b>Kill Rule</b>${esc(b.kill_rule)}</div>
        </div>
      `).join('');
      document.getElementById('closed-list').innerHTML = (S.closed_by_measurement || [])
        .map(c => `<li style="margin:6px 0;font-size:13.5px">${esc(c)}</li>`).join('');
    }

    function updateMarkup(id, markup) {
      const el = document.getElementById(id);
      if (el._rendered === markup) return;
      const active = el.contains(document.activeElement) ? document.activeElement.id : '';
      el.innerHTML = markup;
      el._rendered = markup;
      if (active) document.getElementById(active)?.focus({preventScroll:true});
    }

    function attemptLink(id, prefix) {
      const n = Number(id);
      return Number.isSafeInteger(n) && n > 0 ? `<a id="${prefix}-${n}" href="#attempt-${n}">#${n}</a>` : '';
    }

    function statusBadge(raw) {
      const status = String(raw || 'UNKNOWN');
      const states = {KEEP:['keep','Kept'], WORKING:['live','Working'], EVALUATING:['live','Verifying'],
        RECOVERY_PENDING:['pending','Saved report awaiting recovery'], INTERRUPTED:['pending','Interrupted'],
        PENDING_EVAL:['pending','Queued for verification'], QUEUED:['pending','Queued'], READY:['pending','Ready'],
        PREPARED:['pending','Prepared'], STALE:['pending','Stale'], BLOCKED:['reject','Blocked'],
        WORKER_FAILED:['reject','Worker failed'], REJECT_NO_GAIN:['reject','No gain'], REJECT_UNCHANGED:['pending','Unchanged'],
        REJECT_GATE:['reject','Failed verification'], EVALUATOR_LIMIT:['pending','Verifier memory limit'], REJECT_REPORT:['reject','Incomplete report'],
        REJECT_INTEGRATION:['reject','Integration failed'], SUSPECT_CTRL_DRIFT:['pending','Control drift']};
      const [css, text] = states[status] || ['pending', status.replaceAll('_', ' ').toLowerCase()];
      return `<span class="badge ${css}">${esc(text)}</span>`;
    }

    function researcherNames(a) {
      const names = a.contributors?.length ? a.contributors.map(c => c.worker) : (a.workers || []);
      return [...new Set(names.filter(Boolean))];
    }

    function participantLabels(a) {
      return [...new Set([...(a.contributors || []).map(c => c.role), ...researcherNames(a), a.lane].filter(Boolean))];
    }

    function setAttemptFilter(f, btn) {
      attemptFilter = f;
      document.querySelectorAll('#attempt-filters .pill-btn').forEach(b => {
        b.classList.toggle('active', b === btn);
        b.setAttribute('aria-pressed', b === btn);
      });
      renderAttempts(STATE);
    }

    function toggleAttempt(id) {
      if (expandedAttempts.has(id)) {
        expandedAttempts.delete(id);
        if (location.hash === '#attempt-' + id) history.replaceState(null, '', '#attempts');
      } else {
        expandedAttempts.add(id);
        if (location.protocol.startsWith('http')) refreshNow();
      }
      renderAttempts(STATE);
    }

    function revealLinkedAttempt() {
      const match = /^#attempt-(\d+)$/.exec(location.hash);
      if (!match) return;
      const id = Number(match[1]);
      if (!STATE.attempts.some(a => a.attempt_id === id)) return;
      expandedAttempts.add(id);
      if (!document.getElementById('attempt-' + id)) {
        document.getElementById('attempt-query').value = '';
        setAttemptFilter('ALL', document.querySelector('#attempt-filters button'));
      } else renderAttempts(STATE);
      const button = document.getElementById('attempt-toggle-' + id);
      button.focus({preventScroll:true});
      document.getElementById('attempt-' + id).scrollIntoView({block:'start',behavior:'instant'});
    }

    function approachDetails(a) {
      if (!a.approach_id && !a.approach_title && !a.approach_mechanism) return '';
      const title = a.approach_title ? `<strong>${esc(a.approach_title)}</strong>` : '';
      const id = a.approach_id ? `<code>${esc(a.approach_id)}</code>` : '';
      const method = a.approach_mechanism ? `<br>${esc(a.approach_mechanism)}` : '';
      return `<span class="approach-details"><small>Approach ${[title, id].filter(Boolean).join(' · ')}${method}</small></span>`;
    }

    function workPanel(a) {
      const people = a.contributors || [];
      const fields = [['result','Result'], ['change','Change'], ['checks','Checks'], ['obstacle','What did not work'],
                      ['risks','Risks'], ['next_lever','Next step']];
      const report = fields.filter(([key]) => a.work_summary?.[key]).map(([key,label]) =>
        `<dt>${label}</dt><dd>${esc(a.work_summary[key])}</dd>`).join('');
      const contributions = people.map(person => {
        const name = person.worker || person.role || 'Unnamed worker';
        const role = person.role && person.role !== name ? ` <small class="attempt-contrib-secondary">· ${esc(person.role)}</small>` : '';
        const actions = (person.actions || []).map(action => `<li>${esc(action)}</li>`).join('');
        const source = person.source ? `<small class="attempt-contrib-secondary">${esc(person.source)}</small>` : '';
        return `<li><b>${esc(name)}</b>${role}${actions ? `<ul>${actions}</ul>` : ' '}${source}</li>`;
      }).join('');
      const events = (a.events || []).map(e =>
        `<li><time class="attempt-contrib-secondary">${esc(e.at)}</time> ${esc(e.action)}</li>`).join('');
      const inventory = a.work_inventory;
      let files = '';
      if (inventory?.count) {
        if (inventory.count <= 32) {
          files = (a.work_files || []).map(f => `<code>${esc(f)}</code>`).join(' ');
        } else {
          const groups = inventory.by_type.map(g => `<tr><td>${esc(g.type)}</td><td>${esc(g.count)}</td>
            <td>${g.examples.map(f => '<code>' + esc(f) + '</code>').join(' ')}</td><td>${esc(g.latest_modified_at)}</td></tr>`).join('');
          files = `<p>${Number(inventory.count).toLocaleString()} work files as of ${esc(inventory.observed_at)}</p>
            <div class="table-wrap"><table><thead><tr><th>File type</th><th>Count</th><th>Examples</th><th>Last modified (UTC)</th></tr></thead>
            <tbody>${groups}</tbody></table></div>`;
        }
        if (location.protocol !== 'file:') files += `<p><a href="/api/attempts/${Number(a.attempt_id)}/files">Browse file names (JSON)</a></p>`;
      }
      const names = researcherNames(a);
      const heading = names.length > 1 ? 'Shared attempt report' : 'Attempt report';
      const id = Number(a.attempt_id);
      return `<h4>Assignment</h4><p>${esc(a.task || a.lane)}</p>
        ${approachDetails(a)}
        ${a.pivot_reason ? `<dl><dt>Reason for approach</dt><dd>${esc(a.pivot_reason)}</dd></dl>` : ''}
        <h4>Contributors</h4>${contributions ? `<ul>${contributions}</ul>` : `<p>${esc(names.join(', ') || 'Individual worker identity was not recorded.')}</p>`}
        <h4>${heading}</h4>${report ? `<dl>${report}</dl>` : a.report ? `<pre>${esc(a.report)}</pre>` : `<p>${esc(a.activity || 'No report recorded.')}</p>`}
        ${events ? `<h4>Activity</h4><ol>${events}</ol>` : ''}
        ${files ? `<h4>Work files</h4>${files}` : ''}
        <div class="attempt-contrib-meta"><a id="attempt-permalink-${id}" href="#attempt-${id}">Link to this attempt</a>
        ${location.protocol !== 'file:' ? `<a id="attempt-api-${id}" href="/api/attempts/${id}">Attempt JSON</a>` : ''} <code>${esc(a.folder)}</code></div>`;
    }

    function renderAttempts(S) {
      const attempts = S.attempts || [];
      const tokens = document.getElementById('attempt-query').value.toLowerCase().trim().split(/\s+/).filter(Boolean);
      const labels = [...new Set(attempts.flatMap(participantLabels))].sort();
      updateMarkup('attempt-options', labels.map(s => `<option>${esc(s)}</option>`).join(''));
      const matches = attempts.filter(a => {
        const labels = participantLabels(a).join(' ').toLowerCase();
        return (attemptFilter === 'ALL' || attemptFilter === a.side || attemptFilter === a.decision) &&
          tokens.every(word => labels.includes(word));
      });
      document.getElementById('attempt-count').textContent = `${matches.length} of ${attempts.length} attempts`;
      const rows = matches.map(a => {
        const id = Number(a.attempt_id);
        const open = expandedAttempts.has(id);
        const people = participantLabels(a).filter(name => name !== a.lane);
        const measured = a.ctrl !== '—' && a.cand !== '—' && a.ctrl != null && a.cand != null;
        return `<article id="attempt-${id}" class="attempt-contrib-item">
          <button id="attempt-toggle-${id}" type="button" class="attempt-contrib-toggle" aria-expanded="${open}" aria-controls="attempt-work-${id}" onclick="toggleAttempt(${id})">
            <span><b>#${id} · ${esc(a.slug.replaceAll('_',' '))}</b><small class="attempt-contrib-secondary">${esc(a.lane)}</small></span>
            <span>${esc(people.join(' · ') || 'Worker identity unrecorded')}<small class="attempt-contrib-summary">${esc(a.work_summary?.result || a.activity || a.note || a.task)}</small></span>
            <span class="attempt-contrib-score">${statusBadge(a.display_status || a.decision)}<small>${measured ? `${esc(a.ctrl)} → ${esc(a.cand)} · ` : ''}${open ? 'Collapse ▴' : 'Details ▾'}</small></span>
          </button><div id="attempt-work-${id}" class="attempt-contrib-panel" ${open ? '' : 'hidden'}>${open ? workPanel(a) : ''}</div>
        </article>`;
      }).join('');
      updateMarkup('attempts-table', rows || '<p>No attempts match these filters.</p>');
    }

    function renderSnapshotsAndDeadEnds(S) {
      const snaps = (S.snapshots || []).slice().reverse();
      document.getElementById('snapshots-table').innerHTML = `
        <table>
          <thead><tr><th>Snapshot ID</th><th>Lane</th><th class="num">[LB, UB]</th><th class="num">Gap</th><th>Commit</th></tr></thead>
          <tbody>
            ${snaps.map(sn => `
              <tr class="row-keep">
                <td><code>${esc(sn.snapshot_id)}</code><div style="font-size:11px;color:var(--muted)">${esc(sn.ts)}</div></td>
                <td><code>${esc(sn.lane)}</code></td>
                <td class="num"><b>[${sn.lb_score}, ${sn.ub_score}]</b></td>
                <td class="num">${sn.gap}</td>
                <td><code>${esc(sn.git_commit)}</code></td>
              </tr>
            `).join('')}
          </tbody>
        </table>
      `;

      document.getElementById('dead-ends-box').innerHTML = (S.dead_ends || []).map(d => `
        <div style="padding:12px 14px;border:1px solid var(--line);border-radius:12px;background:var(--paper-2)">
          <div style="display:flex;justify-content:space-between;gap:8px;margin-bottom:4px">
            <b style="font-size:13.5px">${esc(d.idea)}</b>
            <span class="badge reject">${esc(d.result.slice(0,26))}</span>
          </div>
          <div style="font-size:12px;color:var(--ink-2)"><b>Tried:</b> ${esc(d.impl)}</div>
          <div style="font-size:12px;color:var(--green);margin-top:3px"><b>Still Open:</b> ${esc(d.open)}</div>
        </div>
      `).join('');
    }

    function switchTab(id, btn) {
      document.querySelectorAll('.tab-pane').forEach(p => p.classList.remove('active'));
      document.getElementById(id).classList.add('active');
      document.querySelectorAll('#explorer-tabs .pill-btn').forEach(b => b.classList.remove('active'));
      btn.classList.add('active');
    }

    function selectLean(idx) {
      selectedLeanIdx = idx;
      renderLeanViewer(STATE);
    }

    function renderLeanViewer(S) {
      const files = S.lean_files || [];
      document.getElementById('lean-loc').textContent = S.total_lean_lines.toLocaleString();
      if (!files.length) return;
      if (selectedLeanIdx >= files.length) selectedLeanIdx = 0;
      document.getElementById('lean-file-btns').innerHTML = files.map((f, idx) => `
        <button class="pill-btn ${idx===selectedLeanIdx?'active':''}" onclick="selectLean(${idx})">
          ${f.locked?'🔒 ':''}${esc(f.name)} (${f.lines})
        </button>
      `).join('');
      const cur = files[selectedLeanIdx];
      document.getElementById('lean-meta').innerHTML = `
        <b>File:</b> <code>Matmul4x4/${esc(cur.name)}</code> ·
        <b>Lines:</b> ${cur.lines} · <b>SHA-256:</b> <code>${esc(cur.sha256)}</code> ·
        <b>Declarations:</b> ${cur.theorems.map(t=>`<code>${esc(t)}</code>`).join(' ')}
      `;
      document.getElementById('lean-code-view').textContent =
        cur.preview + (cur.truncated ? `\n\n-- [Showing first 140 of ${cur.lines} lines]` : '');
    }

    function renderExplorer(S) {
      document.getElementById('ir-summary-line').textContent =
        `Total Cost = ${S.ir.score} | Ops = ${S.ir.num_ops} | Inputs (32): [${(S.ir.inputs||[]).join(', ')}] | Outputs (16): [${(S.ir.outputs||[]).join(', ')}]`;
      const tr = S.ir.trace || [];
      document.getElementById('ir-trace-table').innerHTML = `
        <table>
          <thead><tr><th>Step</th><th>Opcode</th><th>Dest Addr</th><th>Source Addrs &amp; Read Costs</th><th class="num">Step Cost</th><th class="num">Cumulative</th></tr></thead>
          <tbody>
            ${tr.map(r => `
              <tr>
                <td><code>${r.step}</code></td>
                <td><code>${esc(r.op)}</code></td>
                <td><span class="tier-chip t${Math.min(7, Math.floor(Math.sqrt(r.dst-1))+1)}">@${r.dst}</span></td>
                <td>${r.srcs.map((s, idx) => `<span class="tier-chip t${Math.min(7, r.src_costs[idx])}">@${s} (cost ${r.src_costs[idx]})</span>`).join(' + ')}</td>
                <td class="num">+${r.step_cost}</td>
                <td class="num"><b>${r.cum_cost}</b></td>
              </tr>
            `).join('')}
          </tbody>
        </table>
      `;
      renderLeanViewer(S);
      document.getElementById('doc-contract').textContent = S.docs['CONTRACT.md'] || '';
      document.getElementById('doc-brief').textContent = S.docs['BRIEF.md'] || '';
      document.getElementById('doc-prior').textContent = S.docs['PRIOR_ART.md'] || '';
    }

    async function refreshNow() {
      const dot = document.getElementById('live-dot');
      const lbl = document.getElementById('poll-label');
      if (location.protocol === 'file:') {
        dot.className = 'live-dot static';
        lbl.textContent = 'STATIC FILE SNAPSHOT';
        return;
      }
      try {
        const resp = await fetch('/api/state?workspaces=' + Array.from(expandedAttempts).join(',') + '&t=' + Date.now(), {cache: 'no-store'});
        if (!resp.ok) throw new Error(String(resp.status));
        STATE = await resp.json();
        renderAll();
        dot.className = 'live-dot';
        lbl.textContent = 'LIVE POLLING (3s)';
      } catch (e) {
        dot.className = 'live-dot static';
        lbl.textContent = 'OFFLINE SNAPSHOT';
      }
    }

    document.querySelectorAll('#attempt-filters .pill-btn').forEach(b => b.setAttribute('aria-pressed', b.classList.contains('active')));
    window.addEventListener('hashchange', revealLinkedAttempt);
    document.addEventListener('click', event => {
      const link = event.target.closest('a[href^="#attempt-"]');
      if (link && link.hash === location.hash && !event.metaKey && !event.ctrlKey && !event.shiftKey && !event.altKey) {
        event.preventDefault();
        revealLinkedAttempt();
      }
    });
    renderAll();
    revealLinkedAttempt();
    if (location.protocol.startsWith('http')) {
      refreshNow();
      setInterval(refreshNow, 3000);
    } else {
      document.getElementById('live-dot').className = 'live-dot static';
      document.getElementById('poll-label').textContent = 'STATIC SNAPSHOT';
    }
  </script>
</body>
</html>
"""


def render_html(state: dict[str, Any]) -> str:
    return HTML_TEMPLATE.replace("__EMBEDDED_JSON__", json.dumps(state).replace("<", "\\u003c"))


class DashboardHandler(BaseHTTPRequestHandler):
    def log_message(self, format: str, *args: Any) -> None:
        return

    def send_payload(self, payload: bytes, content_type: str) -> None:
        accepts = self.headers.get("Accept-Encoding", "")
        compressed = len(payload) >= 8192 and re.search(r"(?:^|,)\s*gzip\s*(?:,|$)", accepts, re.I)
        if compressed:
            payload = gzip.compress(payload, compresslevel=1, mtime=0)
        self.send_response(200)
        self.send_header("Content-Type", content_type)
        self.send_header("Cache-Control", "no-store")
        self.send_header("Vary", "Accept-Encoding")
        if compressed:
            self.send_header("Content-Encoding", "gzip")
        self.send_header("Content-Length", str(len(payload)))
        self.end_headers()
        self.wfile.write(payload)

    def do_GET(self) -> None:
        url = urlsplit(self.path)
        path = url.path
        attempt_route = re.fullmatch(r"/api/attempts(?:/([0-9]{1,9}))?/?", path)
        file_route = re.fullmatch(r"/api/attempts/([0-9]{1,9})/files/?", path)
        if path in ("/api/state", "/api/progress") or attempt_route or file_route:
            if file_route:
                aid = int(file_route[1])
                folder = next((SWARM_DIR / "attempts").glob(f"attempt_{aid:04d}_*"), None)
                if folder is None or not (folder / "meta.json").is_file():
                    self.send_error(404, "Unknown attempt")
                    return
                query = parse_qs(url.query)
                limit = query.get("limit", ["50"])[0]
                if not re.fullmatch(r"[0-9]{1,3}", limit) or not 1 <= int(limit) <= 100:
                    self.send_error(400, "Use a page size between 1 and 100")
                    return
                page = workfile_page(folder / "work", query.get("after", [""])[0], int(limit))
                state = {"attempt_id": aid, "source": f"attempts/{folder.name}/work", **page,
                         "next_url": path + "?" + urlencode({"after": page["next_after"], "limit": limit})
                         if page["next_after"] else None}
            elif attempt_route:
                if attempt_route[1]:
                    attempts = parse_attempts_and_folders(attempt_id=int(attempt_route[1]))
                    state = next(iter(attempts), None)
                    if state is None:
                        self.send_error(404, "Unknown attempt")
                        return
                else:
                    attempts = parse_attempts_and_folders(set())
                    state = {"count": len(attempts), "attempts": [
                        {k: a[k] for k in ("attempt_id", "lane", "team_run", "approach_id", "approach_title", "approach_mechanism", "pivot_reason", "decision", "display_status",
                                           "updated_at", "contributors", "work_summary")}
                        for a in attempts]}
            else:
                # Full API responses and static exports retain every workspace.
                # Browser polling only needs file inventories for expanded rows.
                query = parse_qs(url.query, keep_blank_values=True)
                workspaces = None
                if path == "/api/progress":
                    workspaces = set()
                elif "workspaces" in query:
                    workspaces = {int(n) for n in query["workspaces"][0].split(",") if re.fullmatch(r"[0-9]{1,9}", n)}
                state = gather_state(workspaces, progress_only=path == "/api/progress")
            if path == "/api/progress":
                certificate = state["snapshots"][-1]
                state = {**{k: state[k] for k in ("generated_at", "lb", "ub", "gap")},
                         "snapshot": certificate["snapshot_id"], "certified_at": certificate["ts"],
                         "evaluator_version": certificate["evaluator_version"],
                         "git_commit": certificate["git_commit"], **state["progress"]}
            self.send_payload(json.dumps(state, separators=(",", ":")).encode("utf-8"), "application/json; charset=utf-8")
            return

        if path in ("/", "/index.html"):
            payload = render_html(gather_state(set())).encode("utf-8")
            self.send_payload(payload, "text/html; charset=utf-8")
            return

        self.send_response(404)
        self.end_headers()


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--build", action="store_true", help="Build swarm_4x4/index.html and exit")
    parser.add_argument("--serve", action="store_true", help="Run live HTTP server")
    parser.add_argument("--host", default="127.0.0.1")
    parser.add_argument("--port", type=int, default=8765)
    args = parser.parse_args()

    if args.build or not args.serve:
        out = SWARM_DIR / "index.html"
        out.write_text(render_html(gather_state()), encoding="utf-8")
        print(f"Built {out} ({out.stat().st_size:,} bytes)")

    if args.serve:
        srv = ThreadingHTTPServer((args.host, args.port), DashboardHandler)
        print(f"Dashboard serving at http://{args.host}:{args.port}/", flush=True)
        srv.serve_forever()


if __name__ == "__main__":
    main()
