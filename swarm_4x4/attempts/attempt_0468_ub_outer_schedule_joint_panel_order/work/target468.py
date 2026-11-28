"""Split late, strictly interleaved timeouts by the input they release."""
from types import SimpleNamespace

from zipper468 import solve

for lo,hi,panel,targets in [(121,137,14,['A03','A13','A23','A33','B31','B30']),
                            (91,109,12,['B33','B32'])]:
    for target in targets:
        name = f'late-target-{target}'
        print('CASE',name,(lo,hi),flush=True)
        solve(SimpleNamespace(name=name,lo=lo,hi=hi,panel=panel,target=[target],before=[],
                              cap=665,seconds=6,workers=1,nodes=16000,
                              no_mix=False,price_passes=3))
