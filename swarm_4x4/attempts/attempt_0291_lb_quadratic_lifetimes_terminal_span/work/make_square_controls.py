from pathlib import Path


def graft_square(path, label, positions):
    base = path.read_text().splitlines()
    addresses = {int(a) for line in base for a in line.split()[-1].split(',')}
    square_dst, mix_dst = (60, 61) if not addresses & {60, 61} else (max(addresses)+1, max(addresses)+2)
    for position in positions:
        op, args = base[position].split()
        assert op == 'mul'
        dest, x, y = map(int, args.split(','))
        for square in (x, y):
            case = base.copy()
            case[position:position+1] = [
                f'mul {square_dst},{square},{square}',
                f'add {mix_dst},{x},{y}',
                f'mul {dest},{square},{mix_dst}',
                f'sub {dest},{dest},{square_dst}',
            ]
            Path(f'work/{label}_{position}_{square}.ir').write_text('\n'.join(case)+'\n')


graft_square(Path('candidate/best_4x4.ir'), 'square', range(1, 5))
graft_square(next(Path('..').glob('attempt_0125*/work/best_r25.ir')), 'low_square', [29])
