"""Run the same two-packet seam model on a distinct, canonically tied trace."""
import subprocess
import sys
from pathlib import Path

from score import score_4x4
from window import read_ir

source = Path(sys.argv[1])
address, code, outs = read_ir(source)
score = score_4x4(source.read_text())
assert score == 665
roots = dict(zip(range(-32, 0), range(-32, 0)))
captured = []
readers = []
for v, (op, src) in enumerate(code):
    roots[v] = roots[src[0]] if op == 'copy' else v
    if op == 'copy' and roots[v] in (-2, -3):
        captured.append(v)
    if op == 'mul' and any(roots[s] in (-2, -3) for s in src):
        readers.append(v)
assert len(readers) == 8
output = [v for i, v in enumerate(outs) if i % 4 in (1, 2)]
left, right = min(captured + readers), max(readers + output)+1
flex = []
for v in output:
    if code[v][0] != 'add':
        continue
    prev = [s for s in code[v][1] if s >= left and code[s][0] == 'add']
    if len(prev) == 1:
        flex.extend(['--flex', str(v)])
label = sys.argv[2]
args = [str(left), str(right), '--cap', '664', '--balance', '--seam', 'tier', '--band', '9',
        '--cliques', '--seconds', '42', '--workers', '1', '--input', str(source),
        '--output', f'work/replay-{label}.ir', *flex]
with Path('work/commands.log').open('a') as f:
    print('replay-'+label, ' '.join(args), file=f)
with Path(f'work/replay-{label}.log').open('w') as f:
    subprocess.run([sys.executable, '-B', 'work/window.py', *args],
                   stdout=f, stderr=subprocess.STDOUT, check=True)
