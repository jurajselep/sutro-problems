"""Summarize native run counters and exact concrete read costs."""
import csv
from pathlib import Path

from read_costs import read_costs

WORK = Path(__file__).resolve().parent


def metrics_for(run):
    seed = run["seed"]
    prefix = "probe65" if seed == "65" else f"seed{seed}"
    lines = (WORK / f"{prefix}.log").read_text().splitlines()
    done = next((line for line in reversed(lines) if line.startswith("DONE ")), "")
    fields = dict(item.split("=", 1) for item in done.split()[1:])
    paths = [WORK / f"{prefix}{suffix}.ir" for suffix in (".best", "")]
    costs = [read_costs(path)[0] for path in paths if path.exists()]
    best = min(costs, key=lambda cost: sum(cost.values())) if costs else read_costs(WORK / "frozen.ir")[0]
    return {
        **run,
        "wall_seconds": fields.get("seconds", ""),
        "valid": fields.get("valid", ""),
        "valid_coupled": fields.get("valid_coupled", ""),
        "neutral_coupled": fields.get("neutral_coupled", ""),
        "uphill": fields.get("uphill", ""),
        "swaps": fields.get("swaps", ""),
        "score": sum(best.values()),
        **{op: best[op] for op in ("mul", "add", "copy", "exit")},
    }


with (WORK / "run_config.tsv").open() as config:
    runs = list(csv.DictReader(config, delimiter="\t"))
rows = [metrics_for(run) for run in runs]
with (WORK / "run_metrics.tsv").open("w") as output:
    writer = csv.DictWriter(output, delimiter="\t", fieldnames=rows[0].keys())
    writer.writeheader()
    writer.writerows(rows)
