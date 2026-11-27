"""Independently score the three native trajectories and retain only a strict improvement."""

import hashlib
import importlib.util
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

work = Path(__file__).resolve().parent
attempt = work.parent
swarm = attempt.parents[1]
spec = importlib.util.spec_from_file_location(
    "evaluator", swarm / ".locked_eval/evaluator.py"
)
evaluator = importlib.util.module_from_spec(spec)
spec.loader.exec_module(evaluator)
evaluator.verify_golden_hashes()


def score(path):
    ir = path.read_text()
    entry = evaluator.independent_verify_ir(ir)
    canonical = evaluator.matmul.score_4x4(ir)
    if not entry["ok"] or entry["ub_score"] != canonical:
        raise ValueError(entry)
    return canonical


seeds = {
    name: score(work / name)
    for name in ("seed.ir", "seed-alternate.ir", "seed-dual.ir")
}
assert set(seeds.values()) == {666}
sys.path.insert(0, str(next((swarm / "attempts").glob("attempt_0009*/work"))))
import exact_alloc


def arithmetic(path):
    program, _ = exact_alloc.parse_ir_to_ssa(path.read_text())
    tags = exact_alloc.decompile_semantics(program)
    return [
        (op.code, tags[op.dest], tuple(sorted(tags[s] for s in op.srcs)))
        for op in program.ops
        if op.code != "copy"
    ]


anchor = arithmetic(work / "seed.ir")
summary = {}
local = []
for run in ("cool", "hot", "pt"):
    log = (work / (run + ".log")).read_text().splitlines()
    if not log or not log[-1].startswith("DONE "):
        raise ValueError(f"{run} did not finish")
    values = dict(re.findall(r"(\w+)=(\S+)", log[-1]))
    file = work / (run + ".ir")
    cost = score(file) if file.exists() else seeds["seed.ir"]
    if cost != int(values.get("distinct", values.get("best"))):
        raise ValueError((run, cost, values))
    ref = file if file.exists() else work / "seed.ir"
    order = arithmetic(ref)
    changed = sum(a != b for a, b in zip(anchor, order, strict=True))
    summary[run] = {
        **values,
        "locked_score": cost,
        "different_arithmetic_positions": changed,
    }
    if file.exists():
        local.append((cost, file))
result = {"seeds": seeds, "runs": summary}
strict = [x for x in local if x[0] < 666]
if strict:
    cost, file = min(strict)
    with (work / "winner.log").open("w") as out:
        subprocess.run(
            ["bash", str(work / "check_witness.sh"), str(file)],
            cwd=attempt,
            check=True,
            stdout=out,
            stderr=subprocess.STDOUT,
        )
    subprocess.run(
        [
            sys.executable,
            str(swarm / "scripts/ir_to_lean.py"),
            str(file),
            str(attempt / "candidate/lean/Matmul4x4/UpperBound.lean"),
        ],
        check=True,
    )
    shutil.copyfile(file, attempt / "candidate/best_4x4.ir")
    result["winner"] = {
        "name": file.name,
        "score": cost,
        "sha256": hashlib.sha256(file.read_bytes()).hexdigest(),
    }
(work / "results.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result))
