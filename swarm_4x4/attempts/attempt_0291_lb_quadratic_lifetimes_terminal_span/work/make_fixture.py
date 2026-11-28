"""Generate the Lean fixture and its source-read witnesses from the square trace."""
from pathlib import Path

from quotient_probe import combine, multiply

lines = Path('work/square_4_1.ir').read_text().splitlines()
memory = {int(a): {(u,): 1} for u, a in enumerate(lines[0].split(','))}
ops, witnesses = [], {}
for i, line in enumerate(lines[1:-1]):
    code, args = line.split()
    d, *src = map(int, args.split(','))
    args = [memory[a] for a in src]
    if i >= 5:
        for a, v in zip(src, args):
            if len(v) == 1:
                (key, c), = v.items()
                if len(key) == 1 and c == 1:
                    witnesses.setdefault(key[0], (i-5, a))
    memory[d] = (multiply(*args) if code == 'mul' else args[0] if code == 'copy'
                 else combine(*args, 1 if code == 'add' else -1))
    ops.append(f'.{code} ' + ' '.join(map(str, (d, *src))))

program = ',\n  '.join(ops)
locations = [
    f'({witnesses[u][0]}, {witnesses[u][1]})' for u in range(32)
]
template = Path('work/Fixture.template').read_text()
for label, data in {
    'INPUT': lines[0], 'OUTPUT': lines[-1], 'OPS': program,
    'LOCATIONS': ', '.join(locations)
}.items():
    template = template.replace(f'@{label}@', data)
Path('work/Fixture.lean').write_text(template)
