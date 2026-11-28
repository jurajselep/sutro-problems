"""Partition the late B[3,2] release by its first panel multiplication."""
from types import SimpleNamespace

from zipper468 import solve

right = (98,102,106,108)
for first in right:
    print('CASE',first,flush=True)
    solve(SimpleNamespace(name=f'B32-first-{first}',lo=91,hi=109,panel=12,
                          target=['B32'],before=[(first,r) for r in right if r != first],
                          cap=665,seconds=4,workers=1,nodes=16000,no_mix=False,price_passes=3))
