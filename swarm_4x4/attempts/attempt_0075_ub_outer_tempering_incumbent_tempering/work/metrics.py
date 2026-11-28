"""Record native seed metrics and exact concrete read costs."""
import csv
import re
from collections import Counter
from pathlib import Path

from read_costs import read_costs

work = Path(__file__).parent
keys = ("seconds", "valid", "valid_coupled", "neutral_coupled", "uphill", "swaps", "best")
operations = ("mul", "add", "copy", "exit")
frozen = work / "frozen.ir"
frozen_costs = read_costs(frozen)[0]
with (work / "run_config.tsv").open() as config, (work / "run_metrics.tsv").open("w") as output:
    entries = csv.DictReader(config, delimiter="\t")
    writer = csv.writer(output, delimiter="\t", lineterminator="\n")
    writer.writerow(("seed", "profile", "status", *keys, *operations, "witness"))
    for entry in entries:
        seed = entry["seed"]
        log = work / f"s{seed}.log"
        records = [line for line in log.read_text().splitlines()
                   if line.startswith(("DONE ", "progress "))]
        if not records:
            continue
        last = records[-1]
        fields = dict(re.findall(r"(\w+)=([\d.]+)", last))
        candidates = []
        for path in sorted(work.glob(f"s{seed}_*.ir")):
            costs, _ = read_costs(path)
            if sum(costs.values()) == int(fields["best"]):
                candidates.append((path, costs))
        latest = work / f"s{seed}.ir"
        if latest.is_file() and sum(read_costs(latest)[0].values()) == int(fields["best"]):
            witness, costs = latest, read_costs(latest)[0]
        elif candidates:
            witness, costs = next((entry for entry in candidates if entry[1] != frozen_costs), candidates[0])
        else:
            witness, costs = frozen, frozen_costs
        writer.writerow((seed, entry["profile"], last.split()[0],
                         *(fields.get(k, "") for k in keys),
                         *(costs[k] for k in operations), witness.name))

for log in sorted(work.glob("alloc*.log")):
    counts = Counter((int(fields[2]), fields[3]) for line in log.read_text().splitlines()
                     if len(fields := line.split()) == 4 and fields[3] in {"optimal", "unproved"})
    if counts:
        print(log.name, "solved", sum(counts.values()), "minimum", min(s for s, _ in counts),
              "certified", sum(n for (_, status), n in counts.items() if status == "optimal"))
