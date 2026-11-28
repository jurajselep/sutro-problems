"""Apply the proved component and mixed-arrival cuts to distinct native cap-450 rows."""
from collections import Counter
from pathlib import Path
from time import monotonic
import runpy

w = Path(__file__).resolve().parent
archive = next(w.parents[1].glob('attempt_0617*/work/frontier_hall.py'))
cuts = runpy.run_path(str(archive))
start = monotonic()
rows = {tuple(map(int, line.split())) for line in (w/'cap450-native.txt').read_text().splitlines()}
counts = Counter()
for row in sorted(rows):
    _, products, lower, upper = cuts['direction_groups'](row)
    supply = 4 + row[1] + row[4] + row[-1]
    compatible = []
    for distinct in range(lower, upper+1):
        counts['direction assignments'] += 1
        slack = 30*supply + 26*products - 1920 - 22*distinct
        if slack >= (10 if products <= 38 else 0):
            counts['component-passing assignments'] += 1
            if cuts['test'](row,distinct) == 0:
                compatible.append(distinct)
    counts['joined surviving assignments'] += len(compatible)
    counts['joined surviving rows'] += bool(compatible)
    if compatible and not counts['first survivor recorded']:
        print('first survivor', row, compatible)
        counts['first survivor recorded'] = 1
print('rows',len(rows),dict(counts),'seconds',monotonic()-start)
