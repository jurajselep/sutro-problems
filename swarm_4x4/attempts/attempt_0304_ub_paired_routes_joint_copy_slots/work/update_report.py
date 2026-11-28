"""Refresh the report's sweep counts from finished or gracefully stopped logs."""
from pathlib import Path

work = Path(__file__).resolve().parent
path = work/"REPORT.md"
rows = path.read_text().splitlines()
rows = [line for line in rows if not line.startswith("             Follow-up")]
sweeps = []
for name, label in (("expanded", "expanded support"), ("prefix", "early prefix"),
                    ("donor", "donor-read anchor"), ("align", "product alignment")):
    table = (work/f"{name}.tsv").read_text().splitlines()
    bounds = [int(row.split("\t")[-1 if name == "align" else 5]) for row in table]
    assert min(bounds) == 672
    complete = any(line.startswith("summary") for line in (work/f"{name}.log").read_text().splitlines())
    sweeps.append(f"{label} {len(table):,}" + ("" if complete else " so far"))
position = next(i for i, line in enumerate(rows) if line.startswith("RISKS"))
rows.insert(position, "             Follow-up sweeps all have minimum 672 among priced traces. "
            + "Counts by sweep are " + ", ".join(sweeps) + ".")
path.write_text("\n".join(rows) + "\n")
