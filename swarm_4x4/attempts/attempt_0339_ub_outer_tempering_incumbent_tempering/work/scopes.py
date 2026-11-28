"""Generate distinct CP-SAT neighborhoods by selecting whole local lifetimes."""
from pathlib import Path
import random
import subprocess
import os
import sys

seed = random.Random(339)
scopes = [
    (list(range(a,a+12)), [r for r in (84,89,93,97,101,105,107,112,116,120,124,126,130,134,135,136)
                            if a<=r<a+12], 9)
    for a in range(80,126,4)
]
clusters = [
    [80,81,82,83,84], [85,86,87,88,89], [90,91,92,93], [94,95,96,97],
    [98,99,100,101], [102,103,104,105], [106,107], [108,109,110,111,112],
    [113,114,115,116], [117,118,119,120], [121,122,123,124], [125,126,127],
    [128,129,130,131,132,133,134,135,136],
]
for _ in range(14):
    i = seed.randrange(len(clusters)-2)
    nearby = list(range(i+1,min(i+5,len(clusters))))
    chosen = [i]+seed.sample(nearby,2)
    scope = sorted(v for j in chosen for v in clusters[j])
    roots = [clusters[j][-1] for j in chosen]
    scopes.append((scope,roots,24))
for index,(scope,roots,band) in enumerate(scopes):
    tag = f'local-{index:02}'
    common = [sys.executable,'-B','work/frontier.py','--workers','1','--seconds','3','--output',f'work/{tag}.ir',
              '--tree','--tree-roots',*map(str,roots),'--moves',*map(str,scope),
              '--recolor-exit','--compress-exit','--direct-live','--band',str(band)]
    with Path(f'work/{tag}.log').open('w') as log:
        log.write(' '.join(common)+'\n')
        log.flush()
        subprocess.run(common,stdout=log,stderr=subprocess.STDOUT,check=True,
                       env={**os.environ,'PYTHONPATH':'../../..'})
    if Path(f'work/{tag}.ir').exists():
        break
