"""56-product exact schedules using the signed Strassen accumulator relation."""
from pathlib import Path

from matmul import score_4x4

FORMS = (
    ((1, 4), (1, 4)), ((3, 4), (1,)), ((1,), (2, -4)),
    ((4,), (3, -1)), ((1, 2), (4,)), ((3, -1), (1, 2)),
    ((2, -4), (3, 4)),
)

def build(four_cheap, early_carry=False):
    inputs = list(range(5, 37))
    outputs = list(range(41, 57))
    outputs[0], outputs[4], outputs[5] = (4, 3, 1) if four_cheap and not early_carry else (1, 3, 4)
    if early_carry:
        outputs[2] = 2
    elif four_cheap:
        outputs[1] = 2
    lines = [','.join(map(str, inputs))]

    def emit(op, d, *sources):
        lines.append(f"{op} " + ','.join(map(str, (d, *sources))))

    def product(i, j, k, p, d):
        a = [inputs[4*(i+r)+2*k+s] for r in range(2) for s in range(2)]
        b = [inputs[16+4*(2*k+r)+j+s] for r in range(2) for s in range(2)]
        def operand(tags, sources, scratch):
            if len(tags) == 1:
                return sources[tags[0]-1]
            x, y = tags
            emit('add' if y > 0 else 'sub', scratch, sources[x-1], sources[abs(y)-1])
            return scratch
        left, right = FORMS[p]
        emit('mul', d, operand(left, a, 58), operand(right, b, 59))

    def tile(i, j, terminal):
        out = [outputs[4*(i+r)+j+s] for r in range(2) for s in range(2)]
        product(i, j, 0, 0, 1)
        product(i, j, 0, 1, 3)
        product(i, j, 0, 2, 2)
        for half in range(2):
            if half == 1:
                for p, acc in ((0, 1), (1, 3), (2, 2)):
                    product(i, j, half, p, 4)
                    emit('add', acc, acc, 4)
            product(i, j, half, 3, 4)
            emit('add', 1, 1, 4)
            emit('add', 3, 3, 4)
            product(i, j, half, 4, 4)
            emit('sub', 1, 1, 4)
            emit('add', 2, 2, 4)

        # At this point D = A + B - C, before the two singleton
        # contributions to each of A and D.
        parked_tile = early_carry and (i, j) == (0, 2)
        if terminal and four_cheap and not early_carry:
            product(i, j, 0, 6, 4)
            emit('add', 57, 1, 4)
            emit('add', 1, 1, 2)
            emit('sub', 1, 1, 3)
            for half in range(2):
                product(i, j, half, 5, 4)
                emit('add', 1, 1, 4)
            product(i, j, 1, 6, 4)
            emit('add', 4, 4, 57)
        else:
            emit('add', 4, 1, 2)
            emit('sub', 4, 4, 3)
            emit('copy', out[1], 2)
            for half in range(2):
                product(i, j, half, 5, 2)
                emit('add', 4, 4, 2)
                if not (parked_tile and half == 1):
                    product(i, j, half, 6, 2)
                    emit('add', 1, 1, 2)
            if not terminal:
                first = 57 if parked_tile else out[0]
                for target, register in ((first, 1), (out[2], 3), (out[3], 4)):
                    emit('copy', target, register)

    for i, j in ((0, 2), (2, 0), (2, 2), (0, 0)):
        tile(i, j, (i, j) == (0, 0))
    if early_carry:
        product(0, 2, 1, 6, 2)
        emit('add', 2, 2, 57)
    lines.append(','.join(map(str, outputs)))
    return '\n'.join(lines) + '\n'

if __name__ == '__main__':
    for exits in (3, 4):
        ir = build(exits == 4)
        print(exits, score_4x4(ir))
        Path(__file__).with_name(f'terminal_{exits}.ir').write_text(ir)
    ir = build(True, early_carry=True)
    print('early', score_4x4(ir))
    Path(__file__).with_name('terminal_early.ir').write_text(ir)
