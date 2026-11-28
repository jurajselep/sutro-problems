"""Release the nearest input copies and arithmetic tiers around each migration."""
import json
from pathlib import Path
import subprocess
import sys

from replica_intervals import parse

base, _, copies, _, _ = parse('work/control.ir')
gaps = json.loads(Path('work/tight_gaps.json').read_text())
for key, stages in gaps.items():
    root = int(key)
    if root < 32:
        continue
    lo, hi = min(map(int, stages)), max(map(int, stages))
    seeds = {base[i].root for t, i, _ in copies if lo - 6 <= t // 16 <= hi + 6}
    local_tiers = [
        p.root for p in base
        if p.root >= 32 and p.root != root and lo - 5 <= p.birth // 16 <= hi + 3
    ]
    log = Path(f'work/local_partial_{root}.log')
    run = [
        sys.executable, 'work/replica_intervals.py', '--roots', str(root), *map(str, sorted(seeds)),
        '--free-tiers', *map(str, local_tiers), '--require-partial-copy', '--width', '4',
        '--cap', '665', '--seconds', '5', '--window', str(max(0, lo - 5)), str(hi + 5),
        '--output', f'work/local_partial_{root}.ir',
    ]
    with log.open('w') as fp:
        subprocess.run(run, stdout=fp, stderr=subprocess.STDOUT, check=True)
    print(root, sorted(seeds), log.read_text().strip().replace('\n', ' | '), flush=True)
