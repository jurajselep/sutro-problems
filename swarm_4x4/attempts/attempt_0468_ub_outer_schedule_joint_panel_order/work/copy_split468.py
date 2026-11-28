"""Close the remaining fixed row carry by the next panel copy's position."""
from types import SimpleNamespace

from zipper468 import solve

fixed = [(113,125),(117,125),(121,125),(125,131),(131,128),(131,129),(131,132)]
for index, split in enumerate(((127,125),(125,127))):
    print('CASE',split,flush=True)
    solve(SimpleNamespace(name=f'copy-split-{index}',lo=113,hi=134,panel=14,target=['A33'],
                          before=fixed+[split],cap=664,seconds=17,workers=1,nodes=40000,
                          no_mix=True,price_passes=3))
