"""Create independent controls using the first B[0,0] panel of the incumbent."""
from pathlib import Path

root = Path(__file__).resolve().parents[1]
inputs, *body, outputs = (root / 'candidate/best_4x4.ir').read_text().splitlines()
assert body[:5] == ['mul 40,1,3', 'mul 25,1,2', 'mul 15,1,7', 'mul 16,1,4', 'copy 1,5']


def write(name, inputs, body, outputs):
    path = root / 'work' / name
    path.write_text('\n'.join([inputs, *body, outputs]) + '\n')


# Free address 4 and evaluate the panel's two high-input products first.
# Save x+y in address 4 and reconstruct x after the in-place product.
def move(line):
    if ' ' in line:
        op, line = line.split(' ', 1)
        return op + ' ' + move(line)
    return ','.join('43' if a == '4' else a for a in line.split(','))


encode = ['add 4,1,3', 'mul 1,1,3', 'copy 40,1', 'sub 1,4,3']
last_initial = body.index('mul 4,1,8')
write('cap4_encoded.ir', move(inputs),
      [body[2], move(body[3]), *encode, body[1],
       *map(move, body[4:last_initial]), *body[last_initial:]], outputs)

# Two simultaneously displaced input directions, each with a distinct high
# backup. Both in-place products supply the final outputs.
assert body[5:7] == ['mul 41,1,3', 'mul 5,1,7']
spill = ['copy 44,1', 'copy 45,3', 'mul 1,1,3', 'mul 3,3,5',
         'copy 40,1', 'copy 41,3', 'copy 1,44', 'copy 3,45']
write('two_spills.ir', inputs, [*spill, *body[1:5], *body[6:]], outputs)
