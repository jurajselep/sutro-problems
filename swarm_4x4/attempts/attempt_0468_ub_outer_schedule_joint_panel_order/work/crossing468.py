"""Cross exactly one final-column product into the preceding column panel."""
from types import SimpleNamespace

from panel468 import product
from zipper468 import solve

for first in (128,129,131,132):
    target_row = product[first][0]
    rest = [i for i in (128,129,131,132) if i != first]
    pairs = [(121,first),(first,125),(125,rest[0]),*zip(rest,rest[1:])]
    print('CASE',first,'PRECEDENCE',pairs,flush=True)
    solve(SimpleNamespace(name=f'crossing-{first}',lo=119,hi=137,panel=14,
                          target=[f'A{target_row}3'],before=pairs,cap=665,seconds=7,
                          workers=1,nodes=22000,no_mix=False,price_passes=3))
