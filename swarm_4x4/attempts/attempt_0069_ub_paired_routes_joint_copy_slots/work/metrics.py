"""Report completed interval allocations separately from compiled/LP screens."""
from pathlib import Path
from collections import Counter
import re
W=Path(__file__).resolve().parent
masters=Counter()
allocs=Counter()
for path in sorted(W.glob("*.log")):
    ms=[(float(lb),float(ub)) for lb,ub in re.findall(
        r"^master \d+ iterations \d+ lower ([\d.]+) restricted ([\d.]+)",path.read_text(),re.M)]
    if ms:
        masters[path.stem]=len(ms)
        print(path.stem,"masters",len(ms),"LB > 664",sum(lb>664 for lb,_ in ms),
              "min LB",min(x for x,_ in ms),"min restricted",min(x for _,x in ms))
    vals=[]
    for line in path.read_text().splitlines():
        if re.match(r"^(allocation|move allocation|composition allocation|insertion allocation) ",line):
            tokens=line.split()
            if len(tokens)>4:
                vals.append((int(tokens[-3]),tokens[-2]=="True",tokens[-1]=="True"))
    if vals:
        allocs[path.stem]=sum(assign and proven for _,proven,assign in vals)
        print(path.stem,"allocation calls",len(vals),"witnesses",sum(z for _,_,z in vals),
              "optimal",allocs[path.stem],"best",min((c for c,_,z in vals if z),default=None))
print("total master calls",sum(masters.values()))
print("total complete optimal changed allocations",sum(allocs.values()))
