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
    for forced, later in [(76, 80), (76, 84), (76, 86), (80, 84), (80, 86), (84, 86)]:
        for release in [[107, 111, 115], [107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117]]:
            configs[f'b30_{forced}_{later}_{len(release)}'] = [
                '--roots', 3, 7, 11, 15, 29, 30, 31, '--window', 71, 94,
                '--overlap', 30, forced, later, '--read-tier', 30, forced, 1,
                '--release', *release, '--seconds', 25,
            ]
    for n, (first, last) in enumerate([(0, 18), (17, 35), (34, 54), (53, 75), (70, 92), (86, 112)]):
        from ir_tools import parse
        events, labels, _, _ = parse('work/control.ir')
        touched = {labels[src] for tick, (_, _, operands) in events.items()
                   if first <= tick//16 <= last for src in operands}
        roots = sorted(touched.intersection(range(32)))
        released = [labels[i] for tick, (op, i, _) in events.items()
                    if first <= tick//16 <= last and op in ('mul', 'add')]
        configs[f'panel_{n}'] = [
            '--roots', *roots, '--window', first, last, '--release', *released,
            '--hint', '--seconds', 40,
        ]
    with ThreadPoolExecutor(max_workers=2) as pool:
        jobs = [pool.submit(trial, name, opts) for name, opts in configs.items()]
        for job in jobs:
            job.result()


if __name__ == '__main__':
    main()
