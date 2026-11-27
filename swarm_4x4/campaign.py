#!/usr/bin/env python3
"""Run Sutro swarm waves in resumable 24-hour windows until the certified bounds meet."""
from __future__ import annotations

import argparse
import datetime as dt
import fcntl
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time

import harness

SWARM = Path(__file__).resolve().parent
STATE = Path(os.environ.get("SUTRO_CAMPAIGN_STATE") or
             Path(os.environ.get("XDG_STATE_HOME") or Path.home() / ".local/state") / "sutro-4x4/campaign.json")
SERVICE = "sutro-4x4-campaign.service"
CLOSED = {"complete", "optimal"}
HEARTBEAT_SECONDS = 15


def now():
    return int(time.time())


def snapshot():
    entry = json.loads(harness.SNAPSHOTS_LOG.read_text().splitlines()[-1])
    if not 0 <= entry["lb_score"] <= entry["ub_score"]:
        raise ValueError("Certified snapshot contains an inconsistent interval")
    return entry


def write_json(path, data):
    with tempfile.NamedTemporaryFile(mode="w", dir=path.parent, delete=False) as out:
        json.dump(data, out, indent=2)
        out.write("\n")
        out.flush()
        os.fsync(out.fileno())
    os.replace(out.name, path)


def save(state):
    state["heartbeat_epoch"] = now()
    write_json(STATE, state)


def event(state, kind, **metadata):
    entry = dict(epoch=now(), event=kind, wave=state["waves_started"], **metadata)
    with (STATE.parent / (state["id"] + ".jsonl")).open("a") as out:
        print(json.dumps(entry), file=out, flush=True)
    print(json.dumps(entry), flush=True)


def start(hours):
    if not 0 < hours <= 24:
        raise ValueError("Choose a duration greater than zero and at most 24 hours")
    STATE.parent.mkdir(parents=True, exist_ok=True)
    with (STATE.parent / "start.lock").open("a+") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        old = json.loads(STATE.read_text()) if STATE.exists() else None
        if not old or old["status"] in CLOSED:
            ts = now()
            base = snapshot()
            if base["lb_score"] == base["ub_score"]:
                return
            if old:
                shutil.copy2(STATE, STATE.parent / (old["id"] + ".json"))
            state = dict(id=dt.datetime.fromtimestamp(ts, dt.timezone.utc).strftime("sutro-%Y%m%dT%H%M%SZ"),
                         start_epoch=ts, deadline_epoch=ts + max(1, round(hours * 3600)), status="waiting",
                         phase="Starting supervisor", waves_started=0, waves_completed=0, waves_failed=0,
                         baseline_lb=base["lb_score"], baseline_ub=base["ub_score"],
                         first_attempt_id=harness.next_attempt_id(), active_first_id=None, active_kind=None,
                         failure_streak=0, last_issue=None, next_retry_epoch=None, probe_after_failure=False)
            save(state)
            event(state, "start", deadline=state["deadline_epoch"], snapshot=base["snapshot_id"])
        subprocess.run(["systemctl", "--user", "start", SERVICE], check=True)
    print(STATE.read_text())


def latest_service_oom(since):
    """Read systemd's confirmed OOM record for the campaign unit."""
    try:
        raw = subprocess.check_output([
            "journalctl", "--user", "-u", SERVICE, "--since", f"@{since}",
            "--grep=process of this unit has been killed by the OOM killer",
            "-n", "1", "--no-pager", "--output=json", "--output-fields=MESSAGE,USER_UNIT",
        ], text=True, stderr=subprocess.DEVNULL, timeout=4)
        row = json.loads(raw)
        if row.get("USER_UNIT") == SERVICE:
            return {"kind": "oom", "epoch": int(row["__REALTIME_TIMESTAMP"]) // 1_000_000,
                    "message": row["MESSAGE"], "source": "systemd user journal", "unit": SERVICE,
                    "journal_cursor": row["__CURSOR"]}
    except (OSError, KeyError, ValueError, subprocess.SubprocessError):
        pass
    return None


def renew():
    """Adopt a live window, recover its service, or open the next window after it drains."""
    STATE.parent.mkdir(parents=True, exist_ok=True)
    manifest = STATE.with_name("series.json")
    with (STATE.parent / "series.lock").open("a+") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        window = json.loads(STATE.read_text()) if STATE.exists() else None
        series = json.loads(manifest.read_text()) if manifest.exists() else {
            "policy": "until_equal", "window_hours": 24, "windows": [],
            "started_epoch": window["start_epoch"] if window else now(),
        }

        def remember_window(current):
            if current is None:
                return
            fields = ("id", "start_epoch", "deadline_epoch", "baseline_lb", "baseline_ub",
                      "finished_epoch", "final")
            row = {key: current[key] for key in fields if key in current}
            if series["windows"] and series["windows"][-1]["id"] == row["id"]:
                series["windows"][-1].update(row)
            else:
                series["windows"].append(row)

        remember_window(window)
        base = snapshot()
        if base["lb_score"] < base["ub_score"]:
            active_state = subprocess.check_output(
                ["systemctl", "--user", "show", SERVICE, "--property=ActiveState", "--value"],
                text=True, timeout=15).strip()
            if active_state in {"failed", "inactive"}:
                # start() reuses unfinished state, including its original deadline.
                # A completed window is archived only after systemd releases its cgroup.
                start(series["window_hours"])
                window = json.loads(STATE.read_text()) if STATE.exists() else None
                remember_window(window)
                base = snapshot()
        closed = base["lb_score"] == base["ub_score"]
        draining = window and now() >= window["deadline_epoch"]
        checked = now()
        incident = latest_service_oom(series.get("incident_checked_epoch", series["started_epoch"]))
        if incident:
            series["last_service_oom"] = incident
        series["incident_checked_epoch"] = checked
        series.update(current_window=len(series["windows"]), latest_lb=base["lb_score"],
                      latest_ub=base["ub_score"], latest_snapshot=base["snapshot_id"],
                      heartbeat_epoch=now(), status="optimal" if closed else
                      ("draining" if draining else "running"))
        write_json(manifest, series)


def belongs_to_dispatch(meta, campaign_id, kind):
    if meta.get("campaign_id") != campaign_id:
        return False
    if kind is None:
        return True
    if kind == "team":
        return bool(meta.get("team_run"))
    if kind == "native":
        return meta.get("lane") == "ub_native_fallback"
    return meta.get("lane") == "lb_minimizers" and meta.get("slug") == "extremal_counts"


def decisions(first, campaign_id, kind=None):
    rows = {}
    for line in harness.ATTEMPTS_LOG.read_text().splitlines():
        m = re.search(r'\battempt=(\d+)\b', line)
        if m and int(m[1]) >= first:
            rows[int(m[1])] = line
    members = {}
    for aid, line in rows.items():
        meta = next(harness.ATTEMPTS_DIR.glob(f"attempt_{aid:04}_*/meta.json"), None)
        if meta and belongs_to_dispatch(attempt_metadata(meta), campaign_id, kind):
            members[aid] = line
    return members


def attempt_metadata(path):
    # A power loss while allocating a folder can leave a partial metadata file.
    try:
        return json.loads(path.read_text())
    except (FileNotFoundError, json.JSONDecodeError):
        return {}


def recover(state):
    """After a process or machine restart, finish reports from this campaign's interrupted dispatch."""
    first = state["active_first_id"]
    known = decisions(first, state["id"], state["active_kind"])
    pending = []
    for folder in sorted(harness.ATTEMPTS_DIR.glob("attempt_*")):
        number = folder.name.split("_")[1]
        if not number.isdecimal() or int(number) < first or int(number) in known:
            continue
        meta = attempt_metadata(folder / "meta.json")
        if not belongs_to_dispatch(meta, state["id"], state["active_kind"]):
            continue
        pending.append((meta, folder))
    prior = state.get("recovery") or {}
    recovery = {"first_attempt_id": first, "wave": state["waves_started"],
                "started_epoch": prior.get("started_epoch", now()),
                "attempt_ids": sorted([*known, *(m["attempt_id"] for m, _ in pending)]),
                "missing_report_ids": [aid for aid, line in known.items() if "Supervisor restarted before the worker saved a report." in line],
                "current_attempt_id": None}
    state.update(recovery=recovery, phase="Recovering previous wave reports")
    save(state)
    for meta, folder in pending:
        aid = meta["attempt_id"]
        report = folder / "REPORT.md"
        working_report = folder / "work/REPORT.md"
        if not report.exists() and working_report.is_file() and not working_report.is_symlink():
            shutil.copyfile(working_report, report)
        if report.is_file():
            recovery["current_attempt_id"] = aid
            save(state)
            finished = threading.Event()
            def heartbeat():
                while not finished.wait(HEARTBEAT_SECONDS):
                    save(state)
            thread = threading.Thread(target=heartbeat, daemon=True)
            thread.start()
            try:
                harness.cmd_evaluate(argparse.Namespace(attempt_dir=folder))
            finally:
                finished.set()
                thread.join()
        else:
            recovery["missing_report_ids"].append(aid)
            detail = "Supervisor restarted before the worker saved a report."
            harness.set_activity(folder, "BLOCKED", detail)
            with harness.LOCK_FILE.open("a+") as lock:
                fcntl.flock(lock, fcntl.LOCK_EX)
                harness.record_attempt(f"{harness.utc_now()} | attempt={aid:04d} | lane={meta['lane']} | "
                                       f"slug={meta['slug']} | decision=WORKER_FAILED | reason={detail}", folder)
    rows = decisions(first, state["id"], state["active_kind"])
    if state["active_kind"] == "team":
        state["waves_completed"] += int(bool(rows))
        state["waves_failed"] += int(len(rows) != 8 or any("decision=WORKER_FAILED" in r for r in rows.values()))
    recovery.update(finished_epoch=now(), current_attempt_id=None, decisions=len(rows))
    event(state, "dispatch_recovered", kind_recovered=state["active_kind"], decisions=len(rows),
          missing_report_ids=recovery["missing_report_ids"])
    state.update(active_first_id=None, active_kind=None, last_recovery=state.pop("recovery"))
    save(state)


def run_command(state, cmd):
    env = dict(os.environ, SUTRO_CAMPAIGN_STATE=str(STATE), PYTHONUNBUFFERED="1")
    with subprocess.Popen(cmd, cwd=SWARM.parent, env=env) as process:
        while True:
            try:
                return process.wait(timeout=HEARTBEAT_SECONDS)
            except subprocess.TimeoutExpired:
                if now() >= state["deadline_epoch"]:
                    state.update(status="draining", phase="Search deadline reached. Finishing submitted checks.")
                save(state)


def dispatch(state, kind, cmd):
    first = harness.next_attempt_id()
    if kind == "team":
        state["waves_started"] += 1
    phase = {"team": "Eight research roles searching and verifying proposals",
             "probe": "One agent testing service availability",
             "native": "Native search running during agent retry interval"}[kind]
    state.update(active_first_id=first, active_kind=kind, phase=phase,
                 status="retrying" if kind != "team" else "running")
    save(state)
    event(state, "dispatch", kind_started=kind, first_attempt=first)
    rc = run_command(state, cmd)
    rows = decisions(first, state["id"], kind)
    submitted = [line for line in rows.values() if "decision=WORKER_FAILED" not in line]
    # A worker process may exit cleanly after an API refusal, without producing a report.
    failed = rc != 0 or not submitted
    blocked = next((key for key in ("auth", "capacity") if any(
        f"blocker_kind={key}" in line for line in rows.values())), None)
    if kind == "team":
        state["waves_completed"] += int(bool(rows))
        state["waves_failed"] += int(failed)
    state.update(active_first_id=None, active_kind=None)
    if kind != "native":
        if failed:
            state["failure_streak"] += 1
            all_failed = not submitted
            delay = 300 if blocked else min(300, 30 * 2 ** min(4, state["failure_streak"] - 1))
            state.update(last_issue=f"{kind} returned {rc} with {len(submitted)} submitted reports, "
                         f"{len(rows) - len(submitted)} worker failures" + (f" ({blocked})" if blocked else ""),
                         probe_after_failure=all_failed, next_retry_epoch=now() + delay)
        else:
            state.update(failure_streak=0, probe_after_failure=False, next_retry_epoch=None, last_issue=None)
    latest = snapshot()
    event(state, "dispatch_finished", kind_finished=kind, exit_code=rc, decisions=len(rows),
          submitted=len(submitted), lb=latest["lb_score"], ub=latest["ub_score"])
    save(state)
    return rc


def run():
    with (STATE.parent / "supervisor.lock").open("a+") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        state = json.loads(STATE.read_text())
        if state["status"] in CLOSED:
            return
        if state["active_first_id"] is not None:
            state.update(phase="Recovering previous wave reports")
            save(state)
            recover(state)
        while now() < state["deadline_epoch"]:
            base = snapshot()
            if base["lb_score"] == base["ub_score"]:
                break
            left = state["deadline_epoch"] - now()
            retry = (state["next_retry_epoch"] or 0) - now()
            if retry > 0:
                pause = min(left, retry)
                if pause >= 30 and state["probe_after_failure"] and (SWARM / "native_campaign_probe.py").is_file():
                    # Keep the independent native search productive while model service is unavailable.
                    if dispatch(state, "native", [sys.executable, str(SWARM / "native_campaign_probe.py"),
                                                  "--seconds", str(min(pause, 300))]) == 0:
                        continue
                state.update(status="retrying", phase="Waiting for the next worker retry")
                save(state)
                time.sleep(max(0, min(15, pause)))
                continue
            cmd = [sys.executable, "-u", str(SWARM / "harness.py")]
            if state["probe_after_failure"]:
                audit = next(role for role in json.loads((SWARM / "team.json").read_text())
                             if role["lane"] == "lb_minimizers")
                dispatch(state, "probe", cmd + ["run-lane", audit["lane"], audit["slug"],
                         "--minutes", "10", "--task", audit["task"]])
            else:
                dispatch(state, "team", cmd + ["run-team", "--workers", "8", "--minutes", "10"])
        final = snapshot()
        reason = "optimal" if final["lb_score"] == final["ub_score"] else "complete"
        state.update(status=reason, phase="Optimum certified" if reason == "optimal" else "Search and verification finished",
                     finished_epoch=now(), next_retry_epoch=None,
                     final={"lb": final["lb_score"], "ub": final["ub_score"], "snapshot": final["snapshot_id"]})
        save(state)
        event(state, reason, **state["final"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    sub.add_parser("start").add_argument("--hours", type=float, default=24)
    sub.add_parser("run")
    sub.add_parser("renew", help="Maintain a series of consecutive 24-hour research windows")
    args = parser.parse_args()
    if args.command == "start":
        start(args.hours)
    elif args.command == "renew":
        renew()
    else:
        run()
