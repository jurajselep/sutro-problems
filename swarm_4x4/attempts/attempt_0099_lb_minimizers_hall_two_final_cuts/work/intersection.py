"""Replay both Hall constraints and the third-to-eighth/ninth/tenth final-write bounds."""
from pathlib import Path
from collections import Counter
from subprocess import check_output

swarm=Path(__file__).resolve().parents[3]
for cap in (439,440,441,442,443):
    raw=check_output([swarm/"scripts/extremal-scan","joint-reserve","cases",str(cap),"--hall-cover"],text=True)
    rows=[tuple(map(int, r.split())) for r in raw.splitlines()]
    def hall9(r): return 316 <= 2*(r[10]+r[0]+r[1]+r[13])+4*r[7]
    def interval(r): return r[5]>2 or r[3]+r[4]>=(43,42,39)[r[5]]
    intervals=[r for r in rows if interval(r)]
    kept=[r for r in intervals if hall9(r)]
    print("cap",cap,"Hall4",len(rows),"Hall4+9",sum(map(hall9,rows)),"Hall4+interval",len(intervals),"all",len(kept))
    print("R25",sorted(Counter(r[12] for r in kept).items()),"P",sorted(Counter(r[7] for r in kept).items()))
    for floor in (9,10): print("conditional R25 floor",floor,sum(r[12]>=floor for r in kept))
    if cap==440:
        for r in intervals: print("rejected440",r,"Hall9 deficit",316-2*(r[10]+r[0]+r[1]+r[13])-4*r[7])
    if cap==441:
        for r in kept: print("survives441",*r)
