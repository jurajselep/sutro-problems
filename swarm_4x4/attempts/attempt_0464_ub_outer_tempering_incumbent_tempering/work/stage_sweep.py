"""Exact coloring for a finite set of insertion positions and A03 reader groups."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess


def run(spec):
    label, anchor, users = spec
    cmd = ['../../.venv/bin/python', '-B', 'work/joint.py',
           '--left', str(anchor), '--band', '1', '--workers', '1',
           '--stage', str(anchor), '-29', *map(str, users),
           '--force', '137', str(anchor),
           '--seconds', '5', '--color', 'global', '--cap', '679', '--optimize',
           '--output', f'work/{label}.ir']
    for v in range(anchor, 137):
        cmd += ['--force', str(v), str(v + 1)]
    output = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=True,
                            text=True).stdout
    Path(f'work/{label}.log').write_text(output)
    print(label, output.splitlines()[-1], flush=True)


cases = []
for readers, anchors in [
    ((82, 98, 117, 132), (80, 81, 82)),
    ((98, 117, 132), (94, 96, 98)),
    ((82, 98, 117), (80, 82)),
    ((117, 132), (109, 116, 117)),
]:
    cases.extend((f'stagesweep-{readers[0]}-{readers[-1]}-{a}', a, readers) for a in anchors)
with ThreadPoolExecutor(max_workers=2) as executor:
    list(executor.map(run, cases))
