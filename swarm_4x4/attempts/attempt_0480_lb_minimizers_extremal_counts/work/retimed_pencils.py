"""Screen the two block-move witnesses retained in attempt 0466."""
import json

from joint_pencils import ARCHIVE, HERE, PEERS, solve, trace_info
from separating_projection import first_half

WITNESSES, = PEERS.glob("attempt_0466_*/work/block-witnesses.json")
rows = json.loads(ARCHIVE.read_text())["paths"]
results = []
for case in json.loads(WITNESSES.read_text()):
    row = rows[case["row"]]
    start, width, dest = (case[key] for key in ("start", "width", "dest"))
    events = row["events"]
    rest = events[:start] + events[start + width:]
    moved = rest[:dest] + events[start:start + width] + rest[dest:]
    modes = {}
    for ancestry in (False, True):
        products, projections = trace_info(dict(row, events=moved), ancestry)
        projections += [first_half]
        modes[str(ancestry)] = {mode: solve(products, projections, mode)
                                for mode in ("base", "scalar", "unrestricted", "joint")}
    results.append(dict(row=case["row"], modes=modes))
    print(results[-1], flush=True)
(HERE / "retimed-pencils.json").write_text(json.dumps(results, indent=2) + "\n")
