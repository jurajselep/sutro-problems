"""Run independent bounded models on the common frozen arithmetic trace."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys


def trial(name, opts):
    command = [
        sys.executable, 'work/interval_routes.py', '--prices', 'work/prices.json',
        '--out', f'work/{name}.ir', *map(str, opts),
    ]
    path = Path(f'work/{name}.log')
    with path.open('w') as log:
        subprocess.run(command, stdout=log, stderr=subprocess.STDOUT,
                       env=dict(os.environ, PYTHONDONTWRITEBYTECODE='1'), check=True)
    print(name, path.read_text().splitlines()[:2], flush=True)


def main():
    configs = {}
    for forced, later in [(104, 105), (104, 107), (104, 108), (105, 107), (105, 108), (107, 108)]:
        for wide in (False, True):
            release = [135, 136, 138] if not wide else [
                32, 73, 75, 77, 80, 85, 128, 132, 134, *range(135, 144)
            ]
            configs[f'b28_{forced}_{later}_{int(wide)}'] = [
                '--roots', 3, 7, 11, 15, 28, 29, '--window', 86, 108,
                '--overlap', 28, forced, later, '--read-tier', 28, forced, 1,
                '--release', *release, '--seconds', 35,
            ]
    configs['suffix_unforced'] = [
        '--roots', 3, 7, 11, 15, 28, 29, 30, 31, '--window', 63, 109,
        '--release', *range(95, 144), '--hint', '--seconds', 55,
    ]
    configs['suffix_cutoff'] = [
        '--roots', 3, 7, 11, 15, 28, 29, 30, 31, '--window', 63, 109,
        '--release', *range(95, 144), '--cap', 664, '--seconds', 55,
    ]
    with ThreadPoolExecutor(max_workers=2) as pool:
        jobs = [pool.submit(trial, name, opts) for name, opts in configs.items()]
        for job in jobs:
            job.result()


if __name__ == '__main__':
    main()
