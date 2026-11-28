import itertools as it
import sys
from pathlib import Path
sys.path.insert(0, str(next(Path('../').glob('attempt_0075*/work')).resolve()))
from exact_alloc import *
base, phys = parse_ir_to_ssa(Path('work/incumbent.ir').read_text())
sem = decompile_semantics(base)
bytag = {tag:v for v,tag in sem.items()}
pairs = list(it.combinations(range(4), 2))
tiles = []
for rows, inner, cols in it.product(pairs, repeat=3):
    vals = [bytag.get(('C',4*i+j,sum(1<<k for k in inner))) for i,j in it.product(rows,cols)]
    if None not in vals:
        tiles.append((rows,inner,cols,vals))
if __name__ == '__main__':
    print(len(tiles))
    for tile in sorted(tiles,key=lambda x:max(x[3])-min(x[3])):
        print(tile)
