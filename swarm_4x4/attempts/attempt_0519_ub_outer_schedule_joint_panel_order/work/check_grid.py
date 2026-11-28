"""Cross-check scalar and vector enumerators by timed merges and interval multisets."""
from pathlib import Path

from grid import Grid


def records(grid,c):
    rows, intervals, areas, _ = grid.plans[c]
    return {tuple(row): (tuple(grid.keys[k] for k in iv),int(area))
            for row,iv,area in zip(rows,intervals,areas)}


raw = Path('work/control.ir').read_text()
for radii in ((0,0,0),(1,2,1),(3,3,3)):
    scalar = Grid(raw,tuple(range(16)),radii,1)
    vector = Grid(raw,tuple(range(16)),radii,1,True)
    for c in scalar.outputs:
        assert records(scalar,c)==records(vector,c),(radii,c)
    print(radii, 'identical column sets', sum(len(row[0]) for row in scalar.plans.values()))
