import subprocess, os
from pathlib import Path
root = Path(__file__).resolve().parent
env = {**os.environ, "XDG_CACHE_HOME": str(root / "cache")}
for cap in range(430, 441):
    rows = subprocess.check_output(
        [root / "../../../scripts/extremal-scan", "cases", str(cap),
         "--exact-tier-one", "--arrival", "--operand-charge"], env=env, text=True
    ).splitlines()
    surviving = []
    for row in rows:
        c,p,n4,m4,q4,t0,dmax = map(int,row.split())
        if 196 <= t0 + m4:
            surviving.append(row)
    print(cap, len(rows),len(surviving),surviving[:2])
