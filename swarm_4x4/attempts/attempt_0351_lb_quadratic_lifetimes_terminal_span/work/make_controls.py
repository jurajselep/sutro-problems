"""Introduce suffix products with cancelling or coupled output coefficients."""
from pathlib import Path


def controls(source, cut, prefix_mul, exit_index, name):
    lines = source.read_text().splitlines()
    fresh = max(int(a) for line in lines for a in line.split()[-1].split(',')) + 1
    _, x, y = map(int, lines[prefix_mul].split()[-1].split(','))
    out = lines[-1].split(',')[exit_index]
    # cut counts completed instructions; its next instruction must still follow the graft.
    for variant in ('dead', 'cancelled', 'coupled'):
        head, tail = [], []
        if variant == 'dead':
            body = [f'mul {fresh},{x},{y}']
        elif variant == 'cancelled':
            body = [f'mul {fresh},{x},{y}', f'mul {fresh+1},{x},{y}']
            tail = [f'add {out},{out},{fresh}', f'sub {out},{out},{fresh+1}']
        else:
            head = [f'mul {fresh+2},{x},{x}']
            body = [f'add {fresh+1},{x},{y}', f'mul {fresh},{x},{fresh+1}',
                    f'mul {fresh+1},{x},{y}']
            tail = [f'add {out},{out},{fresh}', f'sub {out},{out},{fresh+1}',
                    f'sub {out},{out},{fresh+2}']
        new = lines[:1] + head + lines[1:cut+1] + body + lines[cut+1:-1] + tail + lines[-1:]
        Path(f'work/{name}_{variant}.ir').write_text('\n'.join(new) + '\n')


controls(Path('candidate/best_4x4.ir'), 3, 1, 1, 'incumbent')
controls(next(Path('..').glob('attempt_0125*/work/best_r25.ir')), 28, 3, 1, 'low')
