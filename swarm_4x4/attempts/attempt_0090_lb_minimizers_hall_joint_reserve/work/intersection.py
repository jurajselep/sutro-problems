"""Intersect the integrated integer projection with each wave 4 scalar cut."""
from collections import Counter
from pathlib import Path
import subprocess
import sys
from ortools.sat.python import cp_model

swarm = Path(__file__).resolve().parents[3]
launch = swarm/"scripts/extremal-scan"
# Reuse 81's common-cut model including every address-band constraint.
# Request just existence, so each row requires a single solve.
source = next((swarm/"attempts").glob("attempt_0081_*/work/nested_probe.py")).read_text()
body = source.split("def cut_extensions(row, require_quadratic_read=False):", 1)[1].split("    witness = [",1)[0]
scope = {"cp_model":cp_model}
exec("def occupancy(row,require_quadratic_read=False):"+body+"""
    solver=cp_model.CpSolver()
    solver.parameters.num_workers=1
    return solver.solve(model)==cp_model.OPTIMAL
""", scope)
for cap in (439,440):
    raw = subprocess.check_output([launch,"joint-reserve","cases",str(cap)],text=True)
    rows = [tuple(map(int,line.split())) for line in raw.splitlines()]
    counts = Counter()
    survivors = []
    for row in rows:
        c,n0,n1,n4,m4,q4,t0,p,q1,e4,r9,r16,r25,d=row
        hall = 264 <= 2*(m4+n0+d)+4*p
        terminal = e4+q4>=14 or m4>=3
        rounded = 393 <= c+n0+q4+t0+2*p+e4+2*r9
        hall9 = 316 <= 2*(r9+c+n0+d)+4*p
        hall16 = 274 <= 2*(r16+c+n0+d)+4*p
        hall25 = 236 <= 2*(r25+c+n0+d)+4*p
        for title, ok in (("hall4",hall),("rounded",rounded),("terminal",terminal),("hall9",hall9)):
            counts[title] += ok
        if not hall:
            continue
        occupied = scope["occupancy"](row)
        if occupied and rounded and terminal:
            counts["published"] += 1
            if hall9 and hall16 and hall25:
                survivors.append(row)
        counts["hall4+hall9"] += hall9
    print(cap, len(rows), counts, "generalized Hall survives",len(survivors),flush=True)
    if cap == 440:
        for row in survivors: print(*row)
