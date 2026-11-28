"""Summarize completed master and replay rows without counting pending jobs."""
from pathlib import Path
import sys

for filename in sys.argv[1:]:
    rows=Path(filename).read_text().splitlines()
    masters=[x.split() for x in rows if x.startswith("master ")]
    screens=[x.split() for x in rows if x.startswith("screen ")]
    replay=[x.split() for x in rows if x.startswith("replay ")]
    selected=[x.split()[-1] for x in rows if x.startswith("emitted ")]
    print(Path(filename).name, "masters",len(masters),"screens",len(screens),
          "exclude_664",sum(int(x[2])>664*int(x[3]) for x in replay+screens),
          "minimum priced bound",min((float(x[4]) for x in masters),default=None),
          "minimum master LP",min((float(x[5]) for x in masters),default=None),
          "emitted",selected)
