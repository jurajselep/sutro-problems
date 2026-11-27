from pathlib import Path
import sys

lines = Path(sys.argv[1]).read_text().strip().splitlines()
inputs, outputs = (list(map(int, s.split(','))) for s in (lines[0], lines[-1]))
instructions = []
for row in lines[1:-1]:
    op, args = row.split()
    dst, *srcs = map(int, args.split(','))
    instructions.append((op, dst, srcs))
last_write = {dst: t for t, (_, dst, _) in enumerate(instructions, 1)}
cheap = sorted((last_write[a], a) for a in outputs if a <= 4)
cut, address = cheap[0]
memory = {a: (1 << i, 0) for i, a in enumerate(inputs)}
charges = [[0, 0, 0], [0, 0, 0]]
for t, (op, dst, srcs) in enumerate(instructions, 1):
    values = [memory[a] for a in srcs]
    for a, (_, q) in zip(srcs, values):
        if a > 4:
            charges[t > cut][2 if q else int(op == 'mul')] += 1
    if op == 'copy':
        out = values[0]
    elif op == 'mul':
        (u, _), (v, _) = values
        q = 0
        for i in range(32):
            for j in range(i+1, 32):
                if (((u >> i) & (v >> j)) ^ ((u >> j) & (v >> i))) & 1:
                    q ^= 1 << (32*i+j)
        out = (0, q)
    else:
        (u, q), (v, r) = values
        out = (u ^ v, q ^ r)
    memory[dst] = out
print('cheap permanent writes (op, address):', cheap)
print('first cheap permanent write:', cut, 'address', address)
print('prefix/suffix N4 M4 Q4:', charges)
