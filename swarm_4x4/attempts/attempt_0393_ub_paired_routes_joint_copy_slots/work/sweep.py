"""Probe fixed-cut input forks with progressively released tier constraints."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys

from pinned_fork import parse

base, arithmetic, _, _, _ = parse('work/control.ir')
late_tiers = sorted({r.root for r in base if r.root >= 32
                     and r.birth <= 16 * 91 and max(r.reads) >= 16 * 74})
for root in [3, 11, 15]:
    late_tiers.append(root)

base_case = ('--roots 7 29 30 --forks 7 30 --coincident-forks --pin-cut 75 '
             '--window 70 92 --width 4')
wide_case = ('--roots 7 28 29 30 31 --forks 7 30 --coincident-forks --pin-cut 75 '
             '--window 66 105 --width 4')
shift30 = '--move-read 30 79'
shift29 = '--move-read 29 89'
free = '--free-tiers ' + ' '.join(map(str, late_tiers))
cases = {
    'only30': f'{base_case} {shift30}',
    'only29': f'{base_case} {shift29}',
    'free': f'{base_case} {free}',
    'free_only30': f'{base_case} {free} {shift30}',
    'free_only29': f'{base_case} {free} {shift29}',
    'free_both': f'{base_case} {free} {shift30} {shift29}',
    'wide': f'{wide_case} {free}',
    'wide_both': f'{wide_case} {free} {shift30} {shift29}',
}

def probe(case):
    name, flags = case
    with Path(f'work/sweep_{name}.log').open('w') as log:
        subprocess.run([sys.executable, 'work/pinned_fork.py', '--cap', '680',
                        '--seconds', '20', '--output', f'work/sweep_{name}.ir',
                        *flags.split()], stdout=log, check=True)
    print(name, Path(f'work/sweep_{name}.log').read_text().replace('\n', ' | '), flush=True)

if __name__ == '__main__':
    with ThreadPoolExecutor(3) as pool:
        list(pool.map(probe, cases.items()))
