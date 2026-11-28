"""Restrict each branch to a two-tier exchange with the exterior order fixed."""
import subprocess
import sys
from pathlib import Path

from window import read_ir, tier

addr, _, _ = read_ir('work/control.ir')
flex = [x for v in (101, 105, 112, 116, 120, 124, 135) for x in ('--flex', str(v))]
mode = sys.argv[1]
v, target = {'a03': (-29, 3), 'a13': (86, 2), 'c12': (105, 3), 'c22': (112, 3)}[mode]
budget = sys.argv[2]
pool = {tier(addr[v]), target}
thaw = [x for u, a in addr.items() if tier(a) in pool for x in ('--thaw',str(u))]
label = f'exchange-{mode}-{budget}'
args = ['96', '137', '--seam', 'tier', '--band', '8', '--radius', '1',
        '--changes', budget, '--cliques', '--threshold', '--balance',
        '--force-tier='+f'{v},{target}', '--seconds', '55', '--workers','1',
        '--output', f'work/{label}.ir', *flex, *thaw]
with Path('work/commands.log').open('a') as f:
    print(label, ' '.join(args), file=f)
with Path(f'work/{label}.log').open('w') as f:
    subprocess.run([sys.executable, '-B', 'work/window.py', *args],
                   stdout=f, stderr=subprocess.STDOUT, check=True)
