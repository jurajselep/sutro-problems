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
import hashlib
import json
import math
import re
import sys
from collections import Counter
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any
from urllib.parse import urlsplit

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


def read_text_safe(p: Path) -> str:
    try:
        return p.read_text(encoding="utf-8")
    except Exception:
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
                m = re.match(r"^(BOTTLENECK|MECHANISM|EXPECTED|PROBE|KILL RULE|OWNER|STATUS)\s+(.*)", ln)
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


def parse_attempts_and_folders() -> list[dict[str, Any]]:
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
        for folder in sorted(attempts_dir.glob("attempt_*")):
            meta_p = folder / "meta.json"
            try:
                meta = json.loads(meta_p.read_text())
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
            activity = json.loads(activity_path.read_text()) if activity_path.is_file() else {}
            updated = activity.get("updated_at") or meta.get("created_at")
            stage = activity.get("stage", "PREPARED")
            worker_report = report_txt or (read_text_safe(folder / "work" / "REPORT.md") if stage == "WORKING" else "")
            if stage == "WORKING" and worker_report:
                mtime = (folder / "work" / "REPORT.md")
                if mtime.is_file():
                    updated = dt.datetime.fromtimestamp(mtime.stat().st_mtime, dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
            fields = dict(re.findall(r"^(RESULT|DID NOT WORK|NEXT LEVER)\b[: \t]+([^\n]*)", worker_report, re.MULTILINE))
            if stage in ("WORKING", "EVALUATING", "PREPARED") and updated and (
                dt.datetime.now(dt.timezone.utc) - dt.datetime.fromisoformat(updated.replace("Z", "+00:00"))
            ).total_seconds() > 900:
                stage = "STALE"
            decision = latest.get("decision") or (stage if stage in ("EVALUATING", "BLOCKED") or not report_txt else "PENDING_EVAL")
            work_files = sorted([p.name for p in (folder / "work").glob("*") if p.is_file()][:12]) if (folder / "work").exists() else []
            attempts_out.append({
                "attempt_id": aid,
                "folder": folder.name,
                "lane": lane,
                "team_run": meta.get("team_run"),
                "team_parallelism": meta.get("team_parallelism"),
                "slug": slug,
                "side": "LB" if lane.startswith("lb") else "UB",
                "created_at": meta.get("created_at", latest.get("ts", "")),
                "eval_ts": latest.get("ts", ""),
                "decision": decision,
                "updated_at": latest.get("ts") or updated,
                "activity": latest.get("note") or latest.get("reason") or (
                    f"Worker report: {fields['RESULT']}" if stage == "WORKING" and "RESULT" in fields
                    else activity.get("detail", "")
                ),
                "obstacle": fields.get("DID NOT WORK", ""),
                "next_lever": fields.get("NEXT LEVER", ""),
                "workers": activity.get("workers", []),
                "task": meta.get("task", ""),
                "ctrl": latest.get("ctrl", "—"),
                "cand": latest.get("cand", "—"),
                "snapshot": latest.get("snapshot", ""),
                "bounds": latest.get("bounds", ""),
                "note": latest.get("note", latest.get("reason", meta.get("task", ""))),
                "report": report_txt,
                "work_files": work_files,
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


def gather_state() -> dict[str, Any]:
    snapshots = []
    snap_p = SWARM_DIR / "SNAPSHOTS.jsonl"
    if snap_p.exists():
        for ln in read_text_safe(snap_p).splitlines():
            if ln.strip():
                snapshots.append(json.loads(ln))

    # Only the harness appends to the certified snapshot ledger.
    history = record_history()
    snapshot_dir = SWARM_DIR / "snapshots" / snapshots[-1]["snapshot_id"]
    ir_info = analyze_ir((snapshot_dir / "best_4x4.ir").read_text(encoding="utf-8"))
    naive = history[0]["ub"]
    lb_score = snapshots[-1]["lb_score"]
    ub_score = snapshots[-1]["ub_score"]
    bets_data = parse_bets(read_text_safe(SWARM_DIR / "BETS.md"))
    attempts = parse_attempts_and_folders()
    dead_ends = parse_dead_ends(read_text_safe(SWARM_DIR / "DEAD_ENDS.md"))
    lean_files = collect_lean_files(snapshot_dir)
    hashes = verify_hashes_status()

    total_lean_lines = sum(f["lines"] for f in lean_files)
    # Ordered research questions come from the supervisor's ranked portfolio.
    portfolio = [b for b in bets_data["bets"] if re.fullmatch(r"attempt/\d+", b["owner"])]
    priorities = [b for b in portfolio if b["status"] == "open"]
    ids = {int(b["owner"].split("/")[1]) for b in portfolio}
    team = [
        {k: a[k] for k in ("attempt_id", "lane", "workers", "task", "decision", "activity", "obstacle",
                           "next_lever", "updated_at", "note", "ctrl", "cand")}
        for i, a in enumerate(attempts) if i < 8 or a["attempt_id"] in ids or a["decision"] in ("WORKING", "EVALUATING", "PENDING_EVAL")
    ]
    working = sum(a["decision"] == "WORKING" for a in team)
    checking = sum(a["decision"] in ("EVALUATING", "PENDING_EVAL") for a in team)
    roster = json.loads((SWARM_DIR / "team.json").read_text())
    last_run = next((a for a in attempts if a["team_run"]), None)
    run_id = last_run["team_run"] if last_run else None
    current = {a["lane"]: a for a in attempts if run_id and a["team_run"] == run_id}
    roles = []
    for role in roster:
        attempt = current.get(role["lane"])
        roles.append({"role": role["role"], "lane": role["lane"], "task": role["task"],
                      "side": "lower" if role["lane"].startswith("lb_") else "upper",
                      "status": attempt["decision"] if attempt else ("QUEUED" if run_id else "READY"),
                      **{key: attempt[key] if attempt else None for key in
                         ("attempt_id", "activity", "obstacle", "next_lever", "updated_at")}})

    return {
        "generated_at": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "branch": "swarm/matmul-4x4-lean-bounds",
        "lb": lb_score,
        "ub": ub_score,
        "gap": ub_score - lb_score,
        "progress": {"working_lanes": working, "verification_queue": checking, "team": team,
                     "role_count": len(roles), "team_run": run_id, "roles": roles,
                     "team_parallelism": last_run["team_parallelism"] if last_run else len(roles), "blockers": [
            {"priority": i, "attempt_id": int(b["owner"].split("/")[1]), "topic": b["title"],
             "evidence": b["bottleneck"], "next_probe": b["probe"]} for i, b in enumerate(priorities, 1)
        ]},
        "closed_pct": round(100.0 * lb_score / ub_score, 2) if ub_score else 0.0,
        "ub_gain_vs_naive": round(100.0 * (naive - ub_score) / naive, 2),
        "hashes": hashes,
        "ir": ir_info,
        "historical_ub": history,
        "snapshots": snapshots,
        "bets": bets_data["bets"],
        "closed_by_measurement": bets_data["closed"],
        "attempts": attempts,
        "dead_ends": dead_ends,
        "lean_files": lean_files,
        "total_lean_lines": total_lean_lines,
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
      --ink: #10223c;
      --ink-2: #2d3f58;
      --paper: #f6f2e9;
      --paper-2: #fffaf1;
      --card: rgba(255, 255, 255, 0.80);
      --blue: #155f77;
      --orange: #b63e1e;
      --gold: #c98a18;
      --green: #16735f;
      --purple: #5b3e82;
      --line: rgba(16, 34, 60, 0.15);
      --muted: #58677a;
      --mono: ui-monospace, SFMono-Regular, Menlo, Monaco, Consolas, monospace;
      --serif: Georgia, "Times New Roman", serif;
      --sans: ui-sans-serif, -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif;
    }
    * { box-sizing: border-box; }
    html { scroll-behavior: smooth; }
    body {
      margin: 0;
      color: var(--ink);
      background:
        radial-gradient(circle at 86% 3%, rgba(182, 62, 30, 0.13), transparent 32rem),
        radial-gradient(circle at 8% 24%, rgba(21, 95, 119, 0.11), transparent 36rem),
        var(--paper);
      font: 16px/1.6 var(--sans);
    }
    code, pre, .mono { font-family: var(--mono); }
    code { padding: .1em .35em; border-radius: 5px; background: rgba(21,95,119,.09); font-size: .9em; }
    a { color: var(--blue); text-decoration-thickness: 1px; text-underline-offset: 3px; }
    a:hover { color: var(--orange); }
    .wrap { width: min(1280px, calc(100% - 36px)); margin: 0 auto; }

    /* Top bar */
    .topbar {
      position: sticky; top: 0; z-index: 50;
      backdrop-filter: blur(12px);
      background: rgba(246, 242, 233, 0.90);
      border-bottom: 1px solid var(--line);
      padding: 11px 0;
    }
    .topbar-inner { display: flex; align-items: center; justify-content: space-between; gap: 16px; flex-wrap: wrap; }
    .brand { font: 700 12px/1.2 var(--mono); letter-spacing: .1em; text-transform: uppercase; display: flex; align-items: center; gap: 10px; }
    .live-dot { width: 9px; height: 9px; border-radius: 50%; background: var(--green); box-shadow: 0 0 0 4px rgba(22,115,95,.18); display: inline-block; }
    .live-dot.static { background: var(--gold); box-shadow: 0 0 0 4px rgba(201,138,24,.18); }
    nav { display: flex; flex-wrap: wrap; gap: 8px 16px; align-items: center; }
    nav a { color: var(--ink-2); font: 600 12.5px var(--mono); text-decoration: none; }
    nav a:hover { color: var(--orange); }
    .btn-sm {
      padding: 5px 11px; border-radius: 999px; border: 1px solid var(--line);
      background: white; color: var(--ink); font: 700 11px var(--mono);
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
      background: var(--card); box-shadow: 0 12px 34px rgba(16,34,60,.05);
    }
    .kpi.lb-card { border-top: 4px solid var(--green); }
    .kpi.ub-card { border-top: 4px solid var(--orange); }
    .kpi.gap-card { border-top: 4px solid var(--blue); }
    .kpi small { display: block; font: 700 11px var(--mono); text-transform: uppercase; letter-spacing: .08em; color: var(--muted); }
    .kpi strong { display: block; margin: 8px 0 6px; font: 700 clamp(28px, 3.2vw, 44px)/1 var(--serif); letter-spacing: -.03em; font-variant-numeric: tabular-nums; }
    .kpi .sub { font-size: 12.5px; color: var(--muted); }

    /* Interval Ruler */
    .ruler-box {
      padding: 24px 26px; border-radius: 20px; background: var(--ink); color: #fffaf1;
      margin-bottom: 34px; box-shadow: 0 18px 46px rgba(16,34,60,.14);
    }
    .ruler-head { display: flex; justify-content: space-between; align-items: baseline; flex-wrap: wrap; gap: 12px; margin-bottom: 16px; }
    .ruler-head h3 { margin: 0; font: 700 20px var(--serif); color: #fffaf1; }
    .ruler-track {
      position: relative; height: 38px; border-radius: 10px;
      background: rgba(255,255,255,.09); overflow: hidden; border: 1px solid rgba(255,255,255,.18);
    }
    .zone-lb { position: absolute; left: 0; top: 0; bottom: 0; background: linear-gradient(90deg, rgba(22,115,95,.65), rgba(30,158,130,.88)); }
    .zone-gap {
      position: absolute; top: 0; bottom: 0;
      background: repeating-linear-gradient(-45deg, rgba(255,189,141,.18), rgba(255,189,141,.18) 8px, rgba(255,255,255,.05) 8px, rgba(255,255,255,.05) 16px);
      border-left: 3px solid #5fe3c3; border-right: 3px solid #ff9c73;
    }
    .zone-elim { position: absolute; top: 0; bottom: 0; right: 0; background: rgba(182,62,30,.34); }
    .ruler-ticks { position: relative; height: 30px; margin-top: 8px; font: 600 11px var(--mono); color: rgba(255,255,255,.76); }
    .tick { position: absolute; transform: translateX(-50%); white-space: nowrap; }

    /* Sections */
    section { padding: 38px 0; border-top: 1px solid var(--line); }
    h2 { margin: 0 0 8px; font: 700 clamp(24px, 3vw, 36px)/1.12 var(--serif); letter-spacing: -.03em; }
    .sec-lead { margin: 0 0 22px; color: var(--muted); max-width: 860px; }

    .two-col { display: grid; grid-template-columns: minmax(0, 1.08fr) minmax(0, .92fr); gap: 18px; }
    .equal-col { display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 18px; }
    @media (max-width: 960px) { .two-col, .equal-col { grid-template-columns: minmax(0, 1fr); } }

    .panel {
      min-width: 0; overflow-wrap: anywhere;
      padding: 22px; border: 1px solid var(--line); border-radius: 18px;
      background: var(--card); box-shadow: 0 8px 26px rgba(16,34,60,.035);
    }
    .panel h3 { margin: 0 0 12px; font: 700 19px/1.25 var(--serif); }

    /* Badges */
    .badge {
      display: inline-block; padding: 3px 8px; border-radius: 999px;
      font: 700 10.5px/1.2 var(--mono); letter-spacing: .05em; text-transform: uppercase;
    }
    .badge.keep, .badge.kept, .badge.pass { color: #0c5c4b; background: rgba(22,115,95,.15); }
    .badge.funded, .badge.live { color: #124e63; background: rgba(21,95,119,.14); }
    .badge.reject, .badge.killed { color: #962f14; background: rgba(182,62,30,.14); }
    .badge.pending { color: #7d5600; background: rgba(201,138,24,.18); }
    .badge.lb { color: #0c5c4b; background: rgba(22,115,95,.13); border: 1px solid rgba(22,115,95,.3); }
    .badge.ub { color: #962f14; background: rgba(182,62,30,.12); border: 1px solid rgba(182,62,30,.3); }

    /* Tables */
    .table-wrap { overflow-x: auto; border: 1px solid var(--line); border-radius: 14px; background: rgba(255,255,255,.68); }
    table { width: 100%; border-collapse: collapse; font-size: 13.5px; font-variant-numeric: tabular-nums; }
    th, td { padding: 10px 12px; border-bottom: 1px solid var(--line); text-align: left; vertical-align: top; }
    th { background: rgba(16,34,60,.045); color: var(--muted); font: 700 10.5px var(--mono); text-transform: uppercase; letter-spacing: .07em; }
    tr:last-child td { border-bottom: 0; }
    td.num, th.num { text-align: right; white-space: nowrap; }
    tr.row-keep td { background: rgba(22,115,95,.065); }
    tr.clickable { cursor: pointer; }
    tr.clickable:hover td { background: rgba(21,95,119,.06); }

    /* Filter Pills */
    .filters { display: flex; flex-wrap: wrap; gap: 8px; margin-bottom: 16px; }
    .pill-btn {
      padding: 6px 13px; border-radius: 999px; border: 1px solid var(--line);
      background: rgba(255,255,255,.7); color: var(--ink-2); font: 700 11.5px var(--mono);
      cursor: pointer;
    }
    .pill-btn.active { background: var(--ink); color: #fffaf1; border-color: var(--ink); }

    /* Bet Cards */
    .bets-grid { display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 14px; }
    @media (max-width: 920px) { .bets-grid { grid-template-columns: 1fr; } }
    .bet-card {
      padding: 18px 20px; border: 1px solid var(--line); border-radius: 16px;
      background: rgba(255,255,255,.82); display: flex; flex-direction: column; gap: 8px;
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
    .chk-box { padding: 14px 16px; border: 1px solid var(--line); border-radius: 14px; background: rgba(255,255,255,.7); }
    .chk-box h4 { margin: 0 0 8px; font: 700 12px var(--mono); text-transform: uppercase; color: var(--orange); }
    .chk-item { font-size: 12.5px; margin: 5px 0; color: var(--ink-2); }
    .chk-item::before { content: "✓ "; color: var(--green); font-weight: 800; }

    /* Tabs */
    .tab-pane { display: none; }
    .tab-pane.active { display: block; }
    pre.code-view {
      margin: 0; padding: 16px; border-radius: 13px; background: #101d2f; color: #e8eef7;
      font: 12.5px/1.55 var(--mono); overflow-x: auto; max-height: 540px;
    }
    .ir-grid { max-height: 480px; overflow-y: auto; }
    .tier-chip {
      display: inline-block; min-width: 24px; text-align: center; padding: 1px 6px;
      border-radius: 5px; font: 700 11px var(--mono);
    }
    .t1 { background: #d4f4e8; color: #09523c; }
    .t2 { background: #dceefb; color: #0f4c75; }
    .t3 { background: #e8e6fb; color: #392f75; }
    .t4 { background: #fef0d5; color: #7a4f08; }
    .t5 { background: #fde2d2; color: #8c310d; }
    .t6 { background: #f9d0d0; color: #821c1c; }
    .t7 { background: #7f1d1d; color: #ffffff; }

    footer { padding: 36px 0 60px; border-top: 1px solid var(--line); color: var(--muted); font-size: 13px; }
    @media (max-width: 600px) {
      .topbar { position: static; }
      .arch-flow, .checklist-grid, .bets-grid { grid-template-columns: minmax(0, 1fr); }
      .bet-card, .arch-node, .chk-box { overflow-wrap: anywhere; min-width: 0; }
      .brand { flex-wrap: wrap; }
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
          <span class="mono" style="font-size:12.5px;color:#ffbd8d" id="ruler-caption"></span>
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
      <p class="sec-lead" id="team-summary"></p>
      <div class="table-wrap" id="team-table"></div>
      <h3>Biggest open questions</h3>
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
      <h2>Worker Attempt Ledger (<code>ATTEMPTS.log</code>) &amp; <code>REPORT.md</code> Inspector</h2>
      <p class="sec-lead">Click any attempt row to expand the worker's structured <code>REPORT.md</code> (<code>RESULT</code>, <code>CHANGE</code>, <code>CHECKS</code>, <code>DID NOT WORK</code>, <code>RISKS</code>, <code>NEXT LEVER</code>) and solver artifacts.</p>
      <div class="filters">
        <button class="pill-btn active" onclick="setAttemptFilter('ALL', this)">All Attempts</button>
        <button class="pill-btn" onclick="setAttemptFilter('KEEP', this)">Kept Only</button>
        <button class="pill-btn" onclick="setAttemptFilter('LB', this)">LB Attempts</button>
        <button class="pill-btn" onclick="setAttemptFilter('UB', this)">UB Attempts</button>
      </div>
      <div class="table-wrap" id="attempts-table"></div>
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
        {v: S.lb, lbl: `LB=${S.lb}`, hi: '#5fe3c3'},
        {v: S.ub, lbl: `UB=${S.ub}`, hi: '#ff9c73'},
        {v: maxScale, lbl: String(maxScale)}
      ];
      document.getElementById('ruler-ticks').innerHTML = marks.map(m => {
        const p = Math.min(98.5, Math.max(1.5, (m.v / maxScale) * 100));
        const st = m.hi ? `color:${m.hi};font-weight:800` : '';
        return `<span class="tick" style="left:${p}%;${st}">▲ ${esc(m.lbl)}</span>`;
      }).join('');

      // Convergence SVG
      renderConvergenceChart(S);
      const roles = S.progress.roles;
      document.getElementById('team-summary').textContent = `${roles.filter(r => r.side === 'lower').length} lower-bound roles · ${roles.filter(r => r.side === 'upper').length} upper-bound roles · ${S.progress.working_lanes} working · ${S.progress.verification_queue} awaiting verification · Parallel worker limit ${S.progress.team_parallelism}`;
      document.getElementById('team-table').innerHTML = `<table><thead><tr><th>Role</th><th>Attempt</th><th>Status</th><th>Latest result or task</th><th>Worker's reported obstacle</th></tr></thead>
        <tbody>${roles.map(r => `<tr><td><strong>${esc(r.role)}</strong></td><td>${r.attempt_id ? '#' + Number(r.attempt_id) : '—'}</td><td>${esc(r.status)}</td>
        <td>${esc(r.activity || r.task)}</td><td>${esc(r.obstacle || '—')}</td></tr>`).join('')}</tbody></table>`;
      document.getElementById('blocker-list').innerHTML = S.progress.blockers.map(b =>
        `<li><strong>${esc(b.topic)}</strong><p>${esc(b.evidence)} ${esc(b.next_probe)}</p></li>`).join('');
      renderAuditBox(S);
      renderGapTables(S);
      renderBets(S);
      renderAttempts(S);
      renderSnapshotsAndDeadEnds(S);
      renderExplorer(S);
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
        grid += `<line x1="${padL}" y1="${yy}" x2="${W-padR}" y2="${yy}" stroke="rgba(16,34,60,0.1)" stroke-dasharray="3,3"/>`;
        grid += `<text x="${padL-8}" y="${Number(yy)+4}" text-anchor="end" font-family="monospace" font-size="10" fill="#58677a">${yv}</text>`;
      });

      const ubDots = ubPts.map(p => `<circle cx="${sx(p.x).toFixed(1)}" cy="${sy(p.y).toFixed(1)}" r="4" fill="#b63e1e"><title>${esc(p.lbl)}</title></circle>`).join('');
      const lbDots = lbPts.map(p => `<circle cx="${sx(p.x).toFixed(1)}" cy="${sy(p.y).toFixed(1)}" r="4.5" fill="#16735f"><title>${esc(p.lbl)}</title></circle>`).join('');

      const lastUb = ubPts[ubPts.length - 1];
      const lastLb = lbPts[lbPts.length - 1];

      document.getElementById('conv-chart').innerHTML = `
        <svg viewBox="0 0 ${W} ${H}" width="100%" height="auto" role="img">
          ${grid}
          <path d="${ubPath}" fill="none" stroke="#b63e1e" stroke-width="2.6"/>
          <path d="${lbPath}" fill="none" stroke="#16735f" stroke-width="2.8"/>
          ${ubDots}${lbDots}
          <text x="${sx(lastUb.x)-6}" y="${sy(lastUb.y)-10}" text-anchor="end" font-family="monospace" font-weight="700" font-size="11" fill="#b63e1e">UB = ${lastUb.y}</text>
          <text x="${sx(lastLb.x)-6}" y="${sy(lastLb.y)+16}" text-anchor="end" font-family="monospace" font-weight="700" font-size="11" fill="#16735f">LB = ${lastLb.y}</text>
          <text x="${(padL+W-padR)/2}" y="${H-6}" text-anchor="middle" font-family="monospace" font-size="10.5" fill="#58677a">Historical Priors (0..${baseIdx}) → Certified Swarm Snapshots</text>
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
            <div style="flex:1;height:12px;background:rgba(16,34,60,.07);border-radius:6px;overflow:hidden">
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
            <line x1="${pL}" y1="${y36}" x2="${W-pR}" y2="${y36}" stroke="#b63e1e" stroke-dasharray="4,3"/>
            <text x="${W-pR-4}" y="${Number(y36)-4}" text-anchor="end" font-family="monospace" font-size="9.5" fill="#b63e1e">Tier 6 Cap (36 addrs)</text>
            <path d="${pts}" fill="none" stroke="#155f77" stroke-width="2"/>
            <text x="${pL-5}" y="${sy(36)+3}" text-anchor="end" font-family="monospace" font-size="9.5" fill="#58677a">36</text>
            <text x="${pL-5}" y="${sy(24)+3}" text-anchor="end" font-family="monospace" font-size="9.5" fill="#58677a">24</text>
            <text x="${(pL+W-pR)/2}" y="${H-4}" text-anchor="middle" font-family="monospace" font-size="9.5" fill="#58677a">Instruction Step (0 → ${lc.length})</text>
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

    function setAttemptFilter(f, btn) {
      attemptFilter = f;
      btn.parentElement.querySelectorAll('.pill-btn').forEach(b => b.classList.remove('active'));
      btn.classList.add('active');
      renderAttempts(STATE);
    }

    function toggleAttempt(aid) {
      if (expandedAttempts.has(aid)) expandedAttempts.delete(aid);
      else expandedAttempts.add(aid);
      renderAttempts(STATE);
    }

    function renderAttempts(S) {
      const list = (S.attempts || []).filter(a => {
        if (attemptFilter === 'ALL') return true;
        if (attemptFilter === 'KEEP') return a.decision === 'KEEP';
        return a.side === attemptFilter;
      });
      let rows = '';
      list.forEach(a => {
        const isKeep = a.decision === 'KEEP';
        const open = expandedAttempts.has(a.attempt_id);
        rows += `
          <tr class="clickable ${isKeep?'row-keep':''}" onclick="toggleAttempt(${a.attempt_id})">
            <td><code>#${String(a.attempt_id).padStart(4,'0')}</code></td>
            <td><span class="badge ${a.side.toLowerCase()}">${esc(a.side)}</span> <code>${esc(a.lane)}</code></td>
            <td><b>${esc(a.slug)}</b></td>
            <td class="num">${esc(a.ctrl)} → <b>${esc(a.cand)}</b></td>
            <td><span class="badge ${badgeClass(a.decision)}">${esc(a.decision)}</span></td>
            <td style="font-size:12.5px;color:var(--ink-2)">${esc(String(a.note).slice(0,115))} ${open?'▴':'▾'}</td>
          </tr>
        `;
        if (open) {
          rows += `
            <tr>
              <td colspan="6" style="background:#101d2f;color:#e8eef7;padding:16px">
                <div style="display:flex;justify-content:space-between;flex-wrap:wrap;gap:8px;margin-bottom:8px;font:600 11.5px var(--mono);color:#9fb3c8">
                  <span>Folder: swarm_4x4/attempts/${esc(a.folder)}</span>
                  <span>Work artifacts: ${esc(a.work_files.join(', ') || 'none')}</span>
                </div>
                <pre style="margin:0;white-space:pre-wrap;font:12px/1.55 var(--mono);background:none;color:#e8eef7;padding:0">${esc(a.report || '(Attempt workspace prepared — worker/evaluator execution in progress)')}</pre>
              </td>
            </tr>
          `;
        }
      });
      document.getElementById('attempts-table').innerHTML = `
        <table>
          <thead><tr><th>ID</th><th>Lane</th><th>Lever Slug</th><th class="num">Ctrl → Cand</th><th>Verdict</th><th>Summary (Click for REPORT.md)</th></tr></thead>
          <tbody>${rows}</tbody>
        </table>
      `;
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
        <div style="padding:12px 14px;border:1px solid var(--line);border-radius:12px;background:rgba(255,255,255,.76)">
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
        const resp = await fetch('/api/state?t=' + Date.now(), {cache: 'no-store'});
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

    renderAll();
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

    def do_GET(self) -> None:
        path = urlsplit(self.path).path
        if path in ("/api/state", "/api/progress"):
            state = gather_state()
            if path == "/api/progress":
                certificate = state["snapshots"][-1]
                state = {**{k: state[k] for k in ("generated_at", "lb", "ub", "gap")},
                         "snapshot": certificate["snapshot_id"], "certified_at": certificate["ts"],
                         "evaluator_version": certificate["evaluator_version"],
                         "git_commit": certificate["git_commit"], **state["progress"]}
            payload = json.dumps(state).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Cache-Control", "no-store")
            self.send_header("Content-Length", str(len(payload)))
            self.end_headers()
            self.wfile.write(payload)
            return

        if path in ("/", "/index.html"):
            payload = render_html(gather_state()).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Cache-Control", "no-store")
            self.send_header("Content-Length", str(len(payload)))
            self.end_headers()
            self.wfile.write(payload)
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
