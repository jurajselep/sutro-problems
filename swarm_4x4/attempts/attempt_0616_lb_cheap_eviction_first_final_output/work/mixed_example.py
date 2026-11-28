"""A valid 4x4 trace with a retained mixed product and a late correction."""
from itertools import product
from pathlib import Path

next_temp = 33
ops = []


def op(kind, *args):
    global next_temp
    dest = next_temp
    next_temp += 1
    ops.append(f'{kind} ' + ','.join(map(str, (dest, *args))))
    return dest


def a(row, inner):
    return 1 + 4*row + inner


def b(inner, col):
    return 17 + 4*inner + col


retained = op('mul', op('add', a(3, 0), a(3, 1)), op('add', b(0, 0), b(1, 0)))
order = [(0, 0), (3, 0)]
order += [ij for ij in product(range(4), repeat=2) if ij not in order]
outputs = [None]*16
for i,j in order:
    if (i,j) == (3,0):
        acc = op('sub', retained, op('mul', a(3, 1), b(0, 0)))
        acc = op('sub', acc, op('mul', a(3, 0), b(1, 0)))
    else:
        acc = op('mul', a(i, 0), b(0, j))
    for k in range(2 if (i,j) == (3,0) else 1,4):
        acc = op('add', acc, op('mul', a(i, k), b(k, j)))
    outputs[4*i+j] = acc

ir = [','.join(map(str, range(1, 33))), *ops, ','.join(map(str, outputs))]
Path(__file__).with_name('mixed_example.ir').write_text('\n'.join(ir) + '\n')
