"""Combine native search counters with concrete read costs."""
from pathlib import Path
from read_costs import read_costs

runs = (
    (62, "probe"),
    (6201, "cooler"),
    (6202, "warmer"),
    (6203, "bundle_probe"),
    (6204, "bundle_cooler"),
    (6205, "bundle_warmer"),
    (6206, "frontier_cooler"),
    (6207, "frontier_warmer"),
)
print("seed\trun\twall_seconds\tvalid\tuphill\tneutral_compounds\tvalid_coupled\tneutral_coupled\ttotal\tmul\tadd\tcopy\texit")
for seed, run in runs:
    prefix = Path("work", run)
    log = prefix.with_suffix(".log")
    if not log.exists():
        continue
    done = next((line for line in log.read_text().splitlines() if line.startswith("DONE ")), None)
    if done is None:
        continue
    stats = dict(field.split("=", 1) for field in done.split()[1:])
    paths = [p for p in (prefix.with_suffix(".ir"), prefix.with_suffix(".best.ir")) if p.exists()]
    costs = min((read_costs(p)[0] for p in paths), key=lambda c: sum(c.values()))
    print(seed, run, *(stats.get(field, "-") for field in (
        "seconds", "valid", "uphill", "neutral_compounds", "valid_coupled", "neutral_coupled"
    )), sum(costs.values()), *(costs[op] for op in ("mul", "add", "copy", "exit")), sep="\t")
