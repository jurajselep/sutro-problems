"""Screen wider neighborhoods at one below the 668 fixed-cut witness."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys

from sweep import free, shift30, shift29, wide_case

all_late = ('--roots 3 7 11 15 28 29 30 31 --forks 7 30 --coincident-forks '
            '--pin-cut 75 --window 62 106 --width 4')
cases = {
    'wide_667': f'{wide_case} {free}',
    'wide_shift_667': f'{wide_case} {free} {shift30} {shift29} --extra 2',
    'all_late_667': f'{all_late} {free}',
    'all_late_written_667': f'{all_late} {free} --two-written 7 30',
}

def probe(case):
    name, flags = case
    with Path(f'work/{name}.log').open('w') as log:
        subprocess.run([sys.executable, 'work/pinned_fork.py', '--cap', '667',
                        '--prices', 'work/prices.json', '--workers', '2',
                        '--seconds', '45', '--output', f'work/{name}.ir',
                        *flags.split()], stdout=log, check=True)
    print(name, Path(f'work/{name}.log').read_text().replace('\n', ' | '), flush=True)

if __name__ == '__main__':
    with ThreadPoolExecutor(2) as pool:
        list(pool.map(probe, cases.items()))
