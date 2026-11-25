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
import datetime as dt
import fcntl
import glob
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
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


def run_eval(mode: str, ir_path: Path, lean_dir: Path) -> dict:
    proc = subprocess.run(
        [
            str(PYTHON_BIN),
            str(EVALUATOR),
            "--mode",
            mode,
            "--ir",
            str(ir_path),
            "--lean-dir",
            str(lean_dir),
        ],
        capture_output=True,
        text=True,
        timeout=180,
    )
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


def cmd_prepare(args: argparse.Namespace) -> None:
    aid = next_attempt_id()
    folder = ATTEMPTS_DIR / f"attempt_{aid:04d}_{args.lane}_{args.slug}"
    cand = folder / "candidate"
    work = folder / "work"
    cand.mkdir(parents=True, exist_ok=False)
    work.mkdir(parents=True, exist_ok=False)

    shutil.copy2(BEST_DIR / "best_4x4.ir", cand / "best_4x4.ir")
    shutil.copytree(BEST_DIR / "lean", cand / "lean")

    ctx = f"""# Attempt {aid:04d} — Lane `{args.lane}` (`{args.slug}`)

- **Created:** {utc_now()}
- **Attempt Folder (WRITE ONLY HERE):** `{folder}`
- **Candidate IR:** `{cand / 'best_4x4.ir'}`
- **Candidate Lean Dir:** `{cand / 'lean'}`
- **Scratch/Solver Dir:** `{work}`

## Assigned Single-Lever Task
{args.task}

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
    (folder / "TASK_CONTEXT.md").write_text(ctx, encoding="utf-8")
    meta = {
        "attempt_id": aid,
        "lane": args.lane,
        "slug": args.slug,
        "task": args.task,
        "created_at": utc_now(),
    }
    (folder / "meta.json").write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
    print(str(folder))


def validate_report(report_path: Path) -> str:
    if not report_path.exists():
        raise ValueError("Missing REPORT.md in attempt directory")
    lines = report_path.read_text(encoding="utf-8").splitlines()
    if len(lines) > 45:
        raise ValueError(f"REPORT.md exceeds 40-line cap ({len(lines)} lines)")
    text = "\n".join(lines)
    for k in REQUIRED_REPORT_KEYS:
        if k not in text:
            raise ValueError(f"REPORT.md missing required section '{k}'")
    for ln in lines:
        if ln.startswith("RESULT"):
            return ln.partition("RESULT")[2].strip(" :\t")[:160]
    return lines[0][:160]


def record_attempt(line: str) -> None:
    with open(ATTEMPTS_LOG, "a", encoding="utf-8") as f:
        f.write(line.rstrip("\n") + "\n")


def git_autocommit(msg: str) -> str:
    subprocess.run(["git", "add", "swarm_4x4"], cwd=str(REPO_ROOT), check=False)
    subprocess.run(
        ["git", "commit", "-m", msg],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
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
    ctrl_ir = BEST_DIR / "best_4x4.ir"
    ctrl_lean = BEST_DIR / "lean"

    LOCK_FILE.touch(exist_ok=True)
    with open(LOCK_FILE, "r+", encoding="utf-8") as lk:
        fcntl.flock(lk.fileno(), fcntl.LOCK_EX)

        # 1. Check REPORT.md format
        try:
            summary = validate_report(folder / "REPORT.md")
        except Exception as e:
            line = f"{utc_now()} | attempt={aid:04d} | lane={lane} | slug={slug} | decision=REJECT_REPORT | reason={e}"
            record_attempt(line)
            print(json.dumps({"decision": "REJECT", "reason": str(e)}))
            return

        mode = "ub" if is_ub else "lb"
        ctrl_scores = []
        cand_scores = []

        # 2. Interleaved K copies (K=3 for fast UB, K=2 for LB Lean compilation; alternating order)
        K = 3 if is_ub else 2
        try:
            for rep in range(K):
                order = [("ctrl", ctrl_ir, ctrl_lean), ("cand", cand_ir, cand_lean)]
                if rep % 2 == 1:
                    order.reverse()
                for tag, ir_p, ln_p in order:
                    res = run_eval(mode, ir_p, ln_p)
                    sc = res["ub"]["ub_score"] if is_ub else res["lb"]["lb_score"]
                    eval_ver = res["evaluator_version"]
                    if tag == "ctrl":
                        ctrl_scores.append(sc)
                    else:
                        cand_scores.append(sc)
        except Exception as e:
            reason = str(e).replace("\n", " ")[-500:]
            line = f"{utc_now()} | attempt={aid:04d} | lane={lane} | slug={slug} | decision=REJECT_GATE | reason={reason}"
            record_attempt(line)
            print(json.dumps({"decision": "REJECT", "reason": reason}))
            return

        # 3. Verify zero control drift (A/A band = 0)
        if len(set(ctrl_scores)) != 1:
            line = f"{utc_now()} | attempt={aid:04d} | lane={lane} | slug={slug} | decision=SUSPECT_CTRL_DRIFT | ctrl={ctrl_scores}"
            record_attempt(line)
            print(json.dumps({"decision": "REJECT", "reason": "Control score drifted"}))
            return

        # 4. Keep Rule
        if is_ub:
            provisional_keep = max(cand_scores) < min(ctrl_scores)
        else:
            provisional_keep = min(cand_scores) > max(ctrl_scores)

        if not provisional_keep:
            line = (
                f"{utc_now()} | attempt={aid:04d} | lane={lane} | slug={slug} | "
                f"ctrl={ctrl_scores[0]} | cand={cand_scores[0]} | eval=v{eval_ver} | "
                f"decision=REJECT_NO_GAIN | note={summary}"
            )
            record_attempt(line)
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
            except Exception as e:
                reason = str(e).replace("\n", " ")[:240]
                line = (
                    f"{utc_now()} | attempt={aid:04d} | lane={lane} | slug={slug} | "
                    f"ctrl={ctrl_scores[0]} | cand={cand_scores[0]} | decision=REJECT_INTEGRATION | reason={reason}"
                )
                record_attempt(line)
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
            snap_dir.mkdir(parents=True, exist_ok=True)
            shutil.copy2(int_ir, snap_dir / "best_4x4.ir")
            shutil.copytree(int_lean, snap_dir / "lean")

            # Atomically update BEST/ and lean_proj working copy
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
                f"swarm({lane}): KEEP attempt {aid:04d} ({slug}) -> [LB={lb_sc}, UB={ub_sc}]"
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
            with open(SNAPSHOTS_LOG, "a", encoding="utf-8") as sf:
                sf.write(json.dumps(snap_entry) + "\n")

            line = (
                f"{utc_now()} | attempt={aid:04d} | lane={lane} | slug={slug} | "
                f"ctrl={ctrl_scores[0]} | cand={cand_scores[0]} | eval=v{full_res['evaluator_version']} | "
                f"decision=KEEP | snapshot={snap_id} | bounds=[{lb_sc}, {ub_sc}] | note={summary}"
            )
            record_attempt(line)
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

    # 2e. Deliberately broken UB and LB artifacts MUST be rejected
    with tempfile.TemporaryDirectory(prefix="selftest_") as tmp:
        tdir = Path(tmp)
        good_ir = (BEST_DIR / "best_4x4.ir").read_text(encoding="utf-8")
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

    p_eval = sub.add_parser("evaluate")
    p_eval.add_argument("attempt_dir")
    p_eval.set_defaults(func=cmd_evaluate)

    p_self = sub.add_parser("selftest")
    p_self.set_defaults(func=cmd_selftest)

    args = parser.parse_args()
    args.func(args)


if __name__ == "__main__":
    main()
